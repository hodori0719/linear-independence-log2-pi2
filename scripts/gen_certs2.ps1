param([string]$json, [string]$outdir, [string]$scratch, [string]$proj)
$ErrorActionPreference = "Stop"
$j = Get-Content -Raw $json | ConvertFrom-Json
function Q($p) { if ([int64]$p[1] -eq 1) { "$($p[0])" } else { "$($p[0])/$($p[1])" } }
function L($arr) { ($arr | ForEach-Object { Q $_ }) -join ", " }
$enc = New-Object Text.UTF8Encoding $false

$specs = @(
  @{ key = "E_B_a2"; name = "certB"; file = "FrostCertB"; kind = "B"; target = "-9117/10000"; vf = "VBF" },
  @{ key = "E_W_7_6"; name = "certW76"; file = "FrostCertW76"; kind = "W"; kappa = "7/6"; target = "-12865/10000"; vf = "(VWF (7/6))" },
  @{ key = "E_W_8_7"; name = "certW87"; file = "FrostCertW87"; kind = "W"; kappa = "8/7"; target = "-12557/10000"; vf = "(VWF (8/7))" }
)
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:LOCALAPPDATA\msys64\usr\bin;" + $env:PATH
foreach ($sp in $specs) {
  $c = $j.($sp.key)
  $n = $sp.name
  $NB = $c.masses.Count
  $data = @"
def $n : CertData where
  n := $($c.n_sub)
  pts := [$(L $c.pts)]
  masses := [$(L $c.masses)]
  mu := $(Q $c.mu)
"@
  # 1. compute claims with compiled evaluation
  $ev = @"
import HexagonProofs.FourNum.FrostCert
namespace FourNum.Frost.Certs
open FourNum.Frost CertData LForm
$data
#eval (List.range ($n.N + 1)).map fun k => ((smul (1 / 2) ($n.erow k)).ub * 10 ^ 12).ceil
#eval (List.range $n.N).map fun i => (($n.binVal $($sp.vf) i) * 10 ^ 12).ceil
end FourNum.Frost.Certs
"@
  $evf = Join-Path $scratch "Eval_$n.lean"
  [IO.File]::WriteAllText($evf, $ev.Replace("`r`n", "`n"), $enc)
  Push-Location $proj
  $out = (& lake env lean $evf 2>&1 | Out-String)
  Pop-Location
  $lists = [regex]::Matches($out, "\[([-0-9,\s]+)\]") | ForEach-Object { ($_.Groups[1].Value -replace "\s+", " ").Trim() }
  if ($lists.Count -ne 2) { throw "eval failed for ${n}: $out" }
  $ecl = ($lists[0] -split ",\s*" | ForEach-Object { "$_/1000000000000" }) -join ", "
  $bcl = ($lists[1] -split ",\s*" | ForEach-Object { "$_/1000000000000" }) -join ", "
  $nE = ($lists[0] -split ",\s*").Count
  $cntB = ($lists[1] -split ",\s*").Count
  if ($nE -ne $NB + 1 -or $cntB -ne $NB) { throw "claim count mismatch for $n" }

  $sb = New-Object Text.StringBuilder
  [void]$sb.Append(@"
import HexagonProofs.FourNum.FrostCert

/-!
# Frostman certificate ``$($sp.key)`` (data from the Phase-1 handoff, ``frostman_a2_compact.json``)

$NB bins, ``n_sub = $($c.n_sub)``, ``R_tail = $(Q $c.R_tail)``. The bound is checked by the kernel
(``decide +kernel``, no ``native_decide``) in $($NB + 1) + $NB small pieces: each energy row and each bin
against a claimed rational value (``$($n)_ecl``, ``$($n)_bcl``; the claims are part of the
certificate and are themselves verified here), followed by the final rational sum.
-/

namespace FourNum.Frost.Certs

open FourNum.Frost CertData LForm

$data
theorem $($n)_prob : $n.toSD.IsProb :=
  $n.isProb_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Claimed upper bounds for the energy rows. -/
def $($n)_ecl : List ℚ := [$ecl]

/-- Claimed upper bounds for the bins. -/
def $($n)_bcl : List ℚ := [$bcl]


"@)
  for ($k = 0; $k -le $NB; $k++) {
    [void]$sb.Append("theorem $($n)_e$k : (smul (1 / 2) ($n.erow $k)).ub ≤ $($n)_ecl.getD $k 0 := by decide +kernel`n")
  }
  [void]$sb.Append("`n")
  for ($i = 0; $i -lt $NB; $i++) {
    [void]$sb.Append("theorem $($n)_b$i : $n.binVal $($sp.vf) $i ≤ $($n)_bcl.getD $i 0 := by decide +kernel`n")
  }
  $eNames = (0..$NB | ForEach-Object { "$($n)_e$_" }) -join ", "
  $bNames = (0..($NB - 1) | ForEach-Object { "$($n)_b$_" }) -join ", "
  [void]$sb.Append(@"

theorem $($n)_E : ∀ k < $n.N + 1, (smul (1 / 2) ($n.erow k)).ub ≤ $($n)_ecl.getD k 0 := by
  intro k hk
  have hN : $n.N = $NB := rfl
  rw [hN] at hk
  interval_cases k
  exacts [$eNames]

theorem $($n)_B : ∀ i < $n.N, $n.binVal $($sp.vf) i ≤ $($n)_bcl.getD i 0 := by
  intro i hi
  have hN : $n.N = $NB := rfl
  rw [hN] at hi
  interval_cases i
  exacts [$bNames]


"@)
  if ($sp.kind -eq "B") {
    [void]$sb.Append(@"
theorem $($n)_sum : ((List.range ($n.N + 1)).map fun k => $($n)_ecl.getD k 0).sum + $n.mu +
    ((List.range $n.N).map fun i => $($n)_bcl.getD i 0).sum ≤ $($sp.target) := by decide +kernel

/-- ``𝒟₂(V_B; ρ_B, μ_B) ≤ $($sp.target)``, and the penalty is integrable. -/
theorem $($n)_D2 : MeasureTheory.IntegrableOn ($n.toSD.penFn VB $n.mu) (Set.Ioi 0) ∧
    $n.toSD.D2 VB $n.mu ≤ (($($sp.target) : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := $n.D2_le_claims $($n)_prob continuous_VB concave_VB VBF_eval (by decide +kernel)
    (VB_tail_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide)
    (fun k => $($n)_ecl.getD k 0) (fun i => $($n)_bcl.getD i 0) $($n)_E $($n)_B
  exact ⟨h1, h2.trans (by exact_mod_cast $($n)_sum)⟩

end FourNum.Frost.Certs
"@)
  } else {
    $k = $sp.kappa
    [void]$sb.Append(@"
theorem $($n)_sum : (sNF ($k)).ub + (((List.range ($n.N + 1)).map fun k => $($n)_ecl.getD k 0).sum +
    $n.mu + ((List.range $n.N).map fun i => $($n)_bcl.getD i 0).sum) ≤ $($sp.target) := by
  decide +kernel

/-- ``s_N(κ) + 𝒟₂(V_W; ρ_W, μ_W) ≤ $($sp.target)`` for ``κ = $k``, and the penalty is integrable. -/
theorem $($n)_D2 : MeasureTheory.IntegrableOn ($n.toSD.penFn (VW (($k : ℚ) : ℝ)) $n.mu) (Set.Ioi 0) ∧
    Gq (($k : ℚ) : ℝ) - Gq ((($k : ℚ) : ℝ) - 1) + $n.toSD.D2 (VW (($k : ℚ) : ℝ)) $n.mu ≤
      (($($sp.target) : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := $n.D2_le_claims $($n)_prob (continuous_VW _) (concave_VW (by norm_num))
    (VWF_eval ($k)) (by decide +kernel)
    (VW_tail_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide)
    (fun k => $($n)_ecl.getD k 0) (fun i => $($n)_bcl.getD i 0) $($n)_E $($n)_B
  have hs := LForm.eval_le_ub (sNF ($k))
  rw [sNF_eval] at hs
  have ht : (((sNF ($k)).ub + (((List.range ($n.N + 1)).map fun k => $($n)_ecl.getD k 0).sum +
      $n.mu + ((List.range $n.N).map fun i => $($n)_bcl.getD i 0).sum) : ℚ) : ℝ) ≤
      (($($sp.target) : ℚ) : ℝ) := by
    exact_mod_cast $($n)_sum
  refine ⟨h1, ?_⟩
  push_cast at ht hs h2 ⊢
  linarith

end FourNum.Frost.Certs
"@)
  }
  [IO.File]::WriteAllText((Join-Path $outdir "$($sp.file).lean"), $sb.ToString().Replace("`r`n", "`n"), $enc)
  "$n : N=$NB claims ok"
}
