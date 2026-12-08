module

public import HexagonProofs.FourNum.FrostCert

@[expose] public section

/-!
# Frostman certificate `E_B_a2` (data from the Phase-1 handoff, `frostman_a2_compact.json`)

42 bins, `n_sub = 4`, `R_tail = 15`. The bound is checked by the kernel
(`decide +kernel`, no `native_decide`) in 43 + 42 small pieces: each energy row and each bin
against a claimed rational value (`certB_ecl`, `certB_bcl`; the claims are part of the
certificate and are themselves verified here), followed by the final rational sum.
-/

namespace FourNum.Frost.Certs

open FourNum.Frost CertData LForm

def certB : CertData where
  n := 4
  pts := [0, 1/20, 1/10, 3/20, 1/5, 1/4, 3/10, 7/20, 2/5, 9/20, 1/2, 5/8, 3/4, 7/8, 1, 9/8, 5/4, 11/8, 3/2, 13/8, 7/4, 15/8, 2, 7/3, 8/3, 3, 10/3, 11/3, 4, 13/3, 14/3, 5, 16/3, 17/3, 6, 57/8, 33/4, 75/8, 21/2, 93/8, 51/4, 111/8, 15]
  masses := [601/6250, 1923/20000, 3179/50000, 4831/100000, 519/12500, 3637/100000, 1651/50000, 3019/100000, 349/12500, 2607/100000, 729/12500, 5063/100000, 449/10000, 4079/100000, 1837/50000, 673/20000, 1/32, 88/3125, 131/5000, 149/6250, 2163/100000, 503/25000, 2209/50000, 3063/100000, 967/100000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mu := -1338411/1000000
theorem certB_prob : certB.toSD.IsProb :=
  certB.isProb_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Claimed upper bounds for the energy rows. -/
def certB_ecl : List ℚ := [602240429218/1000000000000, -56957010/1000000000000, -164868735968/1000000000000, -67674131447/1000000000000, -25931075373/1000000000000, -16599726230/1000000000000, -8860008267/1000000000000, -5896101541/1000000000000, -3494430299/1000000000000, -1873711737/1000000000000, -1381702230/1000000000000, 2129905317/1000000000000, 4079780220/1000000000000, 4535734457/1000000000000, 5881155184/1000000000000, 5430386048/1000000000000, 4847296160/1000000000000, 6919002308/1000000000000, 4733700001/1000000000000, 6013343644/1000000000000, 5828731467/1000000000000, 4051812929/1000000000000, 9541256835/1000000000000, 12607755986/1000000000000, 15467275157/1000000000000, 4159574737/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

/-- Claimed upper bounds for the bins. -/
def certB_bcl : List ℚ := [20233638716/1000000000000, 3511514126/1000000000000, 310523411/1000000000000, 43523082/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 393165773/1000000000000, 169998971/1000000000000, 63799779/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 56894792/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

theorem certB_e0 : (smul (1 / 2) (certB.erow 0)).ub ≤ certB_ecl.getD 0 0 := by decide +kernel
theorem certB_e1 : (smul (1 / 2) (certB.erow 1)).ub ≤ certB_ecl.getD 1 0 := by decide +kernel
theorem certB_e2 : (smul (1 / 2) (certB.erow 2)).ub ≤ certB_ecl.getD 2 0 := by decide +kernel
theorem certB_e3 : (smul (1 / 2) (certB.erow 3)).ub ≤ certB_ecl.getD 3 0 := by decide +kernel
theorem certB_e4 : (smul (1 / 2) (certB.erow 4)).ub ≤ certB_ecl.getD 4 0 := by decide +kernel
theorem certB_e5 : (smul (1 / 2) (certB.erow 5)).ub ≤ certB_ecl.getD 5 0 := by decide +kernel
theorem certB_e6 : (smul (1 / 2) (certB.erow 6)).ub ≤ certB_ecl.getD 6 0 := by decide +kernel
theorem certB_e7 : (smul (1 / 2) (certB.erow 7)).ub ≤ certB_ecl.getD 7 0 := by decide +kernel
theorem certB_e8 : (smul (1 / 2) (certB.erow 8)).ub ≤ certB_ecl.getD 8 0 := by decide +kernel
theorem certB_e9 : (smul (1 / 2) (certB.erow 9)).ub ≤ certB_ecl.getD 9 0 := by decide +kernel
theorem certB_e10 : (smul (1 / 2) (certB.erow 10)).ub ≤ certB_ecl.getD 10 0 := by decide +kernel
theorem certB_e11 : (smul (1 / 2) (certB.erow 11)).ub ≤ certB_ecl.getD 11 0 := by decide +kernel
theorem certB_e12 : (smul (1 / 2) (certB.erow 12)).ub ≤ certB_ecl.getD 12 0 := by decide +kernel
theorem certB_e13 : (smul (1 / 2) (certB.erow 13)).ub ≤ certB_ecl.getD 13 0 := by decide +kernel
theorem certB_e14 : (smul (1 / 2) (certB.erow 14)).ub ≤ certB_ecl.getD 14 0 := by decide +kernel
theorem certB_e15 : (smul (1 / 2) (certB.erow 15)).ub ≤ certB_ecl.getD 15 0 := by decide +kernel
theorem certB_e16 : (smul (1 / 2) (certB.erow 16)).ub ≤ certB_ecl.getD 16 0 := by decide +kernel
theorem certB_e17 : (smul (1 / 2) (certB.erow 17)).ub ≤ certB_ecl.getD 17 0 := by decide +kernel
theorem certB_e18 : (smul (1 / 2) (certB.erow 18)).ub ≤ certB_ecl.getD 18 0 := by decide +kernel
theorem certB_e19 : (smul (1 / 2) (certB.erow 19)).ub ≤ certB_ecl.getD 19 0 := by decide +kernel
theorem certB_e20 : (smul (1 / 2) (certB.erow 20)).ub ≤ certB_ecl.getD 20 0 := by decide +kernel
theorem certB_e21 : (smul (1 / 2) (certB.erow 21)).ub ≤ certB_ecl.getD 21 0 := by decide +kernel
theorem certB_e22 : (smul (1 / 2) (certB.erow 22)).ub ≤ certB_ecl.getD 22 0 := by decide +kernel
theorem certB_e23 : (smul (1 / 2) (certB.erow 23)).ub ≤ certB_ecl.getD 23 0 := by decide +kernel
theorem certB_e24 : (smul (1 / 2) (certB.erow 24)).ub ≤ certB_ecl.getD 24 0 := by decide +kernel
theorem certB_e25 : (smul (1 / 2) (certB.erow 25)).ub ≤ certB_ecl.getD 25 0 := by decide +kernel
theorem certB_e26 : (smul (1 / 2) (certB.erow 26)).ub ≤ certB_ecl.getD 26 0 := by decide +kernel
theorem certB_e27 : (smul (1 / 2) (certB.erow 27)).ub ≤ certB_ecl.getD 27 0 := by decide +kernel
theorem certB_e28 : (smul (1 / 2) (certB.erow 28)).ub ≤ certB_ecl.getD 28 0 := by decide +kernel
theorem certB_e29 : (smul (1 / 2) (certB.erow 29)).ub ≤ certB_ecl.getD 29 0 := by decide +kernel
theorem certB_e30 : (smul (1 / 2) (certB.erow 30)).ub ≤ certB_ecl.getD 30 0 := by decide +kernel
theorem certB_e31 : (smul (1 / 2) (certB.erow 31)).ub ≤ certB_ecl.getD 31 0 := by decide +kernel
theorem certB_e32 : (smul (1 / 2) (certB.erow 32)).ub ≤ certB_ecl.getD 32 0 := by decide +kernel
theorem certB_e33 : (smul (1 / 2) (certB.erow 33)).ub ≤ certB_ecl.getD 33 0 := by decide +kernel
theorem certB_e34 : (smul (1 / 2) (certB.erow 34)).ub ≤ certB_ecl.getD 34 0 := by decide +kernel
theorem certB_e35 : (smul (1 / 2) (certB.erow 35)).ub ≤ certB_ecl.getD 35 0 := by decide +kernel
theorem certB_e36 : (smul (1 / 2) (certB.erow 36)).ub ≤ certB_ecl.getD 36 0 := by decide +kernel
theorem certB_e37 : (smul (1 / 2) (certB.erow 37)).ub ≤ certB_ecl.getD 37 0 := by decide +kernel
theorem certB_e38 : (smul (1 / 2) (certB.erow 38)).ub ≤ certB_ecl.getD 38 0 := by decide +kernel
theorem certB_e39 : (smul (1 / 2) (certB.erow 39)).ub ≤ certB_ecl.getD 39 0 := by decide +kernel
theorem certB_e40 : (smul (1 / 2) (certB.erow 40)).ub ≤ certB_ecl.getD 40 0 := by decide +kernel
theorem certB_e41 : (smul (1 / 2) (certB.erow 41)).ub ≤ certB_ecl.getD 41 0 := by decide +kernel
theorem certB_e42 : (smul (1 / 2) (certB.erow 42)).ub ≤ certB_ecl.getD 42 0 := by decide +kernel

theorem certB_b0 : certB.binVal VBF 0 ≤ certB_bcl.getD 0 0 := by decide +kernel
theorem certB_b1 : certB.binVal VBF 1 ≤ certB_bcl.getD 1 0 := by decide +kernel
theorem certB_b2 : certB.binVal VBF 2 ≤ certB_bcl.getD 2 0 := by decide +kernel
theorem certB_b3 : certB.binVal VBF 3 ≤ certB_bcl.getD 3 0 := by decide +kernel
theorem certB_b4 : certB.binVal VBF 4 ≤ certB_bcl.getD 4 0 := by decide +kernel
theorem certB_b5 : certB.binVal VBF 5 ≤ certB_bcl.getD 5 0 := by decide +kernel
theorem certB_b6 : certB.binVal VBF 6 ≤ certB_bcl.getD 6 0 := by decide +kernel
theorem certB_b7 : certB.binVal VBF 7 ≤ certB_bcl.getD 7 0 := by decide +kernel
theorem certB_b8 : certB.binVal VBF 8 ≤ certB_bcl.getD 8 0 := by decide +kernel
theorem certB_b9 : certB.binVal VBF 9 ≤ certB_bcl.getD 9 0 := by decide +kernel
theorem certB_b10 : certB.binVal VBF 10 ≤ certB_bcl.getD 10 0 := by decide +kernel
theorem certB_b11 : certB.binVal VBF 11 ≤ certB_bcl.getD 11 0 := by decide +kernel
theorem certB_b12 : certB.binVal VBF 12 ≤ certB_bcl.getD 12 0 := by decide +kernel
theorem certB_b13 : certB.binVal VBF 13 ≤ certB_bcl.getD 13 0 := by decide +kernel
theorem certB_b14 : certB.binVal VBF 14 ≤ certB_bcl.getD 14 0 := by decide +kernel
theorem certB_b15 : certB.binVal VBF 15 ≤ certB_bcl.getD 15 0 := by decide +kernel
theorem certB_b16 : certB.binVal VBF 16 ≤ certB_bcl.getD 16 0 := by decide +kernel
theorem certB_b17 : certB.binVal VBF 17 ≤ certB_bcl.getD 17 0 := by decide +kernel
theorem certB_b18 : certB.binVal VBF 18 ≤ certB_bcl.getD 18 0 := by decide +kernel
theorem certB_b19 : certB.binVal VBF 19 ≤ certB_bcl.getD 19 0 := by decide +kernel
theorem certB_b20 : certB.binVal VBF 20 ≤ certB_bcl.getD 20 0 := by decide +kernel
theorem certB_b21 : certB.binVal VBF 21 ≤ certB_bcl.getD 21 0 := by decide +kernel
theorem certB_b22 : certB.binVal VBF 22 ≤ certB_bcl.getD 22 0 := by decide +kernel
theorem certB_b23 : certB.binVal VBF 23 ≤ certB_bcl.getD 23 0 := by decide +kernel
theorem certB_b24 : certB.binVal VBF 24 ≤ certB_bcl.getD 24 0 := by decide +kernel
theorem certB_b25 : certB.binVal VBF 25 ≤ certB_bcl.getD 25 0 := by decide +kernel
theorem certB_b26 : certB.binVal VBF 26 ≤ certB_bcl.getD 26 0 := by decide +kernel
theorem certB_b27 : certB.binVal VBF 27 ≤ certB_bcl.getD 27 0 := by decide +kernel
theorem certB_b28 : certB.binVal VBF 28 ≤ certB_bcl.getD 28 0 := by decide +kernel
theorem certB_b29 : certB.binVal VBF 29 ≤ certB_bcl.getD 29 0 := by decide +kernel
theorem certB_b30 : certB.binVal VBF 30 ≤ certB_bcl.getD 30 0 := by decide +kernel
theorem certB_b31 : certB.binVal VBF 31 ≤ certB_bcl.getD 31 0 := by decide +kernel
theorem certB_b32 : certB.binVal VBF 32 ≤ certB_bcl.getD 32 0 := by decide +kernel
theorem certB_b33 : certB.binVal VBF 33 ≤ certB_bcl.getD 33 0 := by decide +kernel
theorem certB_b34 : certB.binVal VBF 34 ≤ certB_bcl.getD 34 0 := by decide +kernel
theorem certB_b35 : certB.binVal VBF 35 ≤ certB_bcl.getD 35 0 := by decide +kernel
theorem certB_b36 : certB.binVal VBF 36 ≤ certB_bcl.getD 36 0 := by decide +kernel
theorem certB_b37 : certB.binVal VBF 37 ≤ certB_bcl.getD 37 0 := by decide +kernel
theorem certB_b38 : certB.binVal VBF 38 ≤ certB_bcl.getD 38 0 := by decide +kernel
theorem certB_b39 : certB.binVal VBF 39 ≤ certB_bcl.getD 39 0 := by decide +kernel
theorem certB_b40 : certB.binVal VBF 40 ≤ certB_bcl.getD 40 0 := by decide +kernel
theorem certB_b41 : certB.binVal VBF 41 ≤ certB_bcl.getD 41 0 := by decide +kernel

theorem certB_E : ∀ k < certB.N + 1, (smul (1 / 2) (certB.erow k)).ub ≤ certB_ecl.getD k 0 := by
  intro k hk
  have hN : certB.N = 42 := rfl
  rw [hN] at hk
  interval_cases k
  exacts [certB_e0, certB_e1, certB_e2, certB_e3, certB_e4, certB_e5, certB_e6, certB_e7, certB_e8, certB_e9, certB_e10, certB_e11, certB_e12, certB_e13, certB_e14, certB_e15, certB_e16, certB_e17, certB_e18, certB_e19, certB_e20, certB_e21, certB_e22, certB_e23, certB_e24, certB_e25, certB_e26, certB_e27, certB_e28, certB_e29, certB_e30, certB_e31, certB_e32, certB_e33, certB_e34, certB_e35, certB_e36, certB_e37, certB_e38, certB_e39, certB_e40, certB_e41, certB_e42]

theorem certB_B : ∀ i < certB.N, certB.binVal VBF i ≤ certB_bcl.getD i 0 := by
  intro i hi
  have hN : certB.N = 42 := rfl
  rw [hN] at hi
  interval_cases i
  exacts [certB_b0, certB_b1, certB_b2, certB_b3, certB_b4, certB_b5, certB_b6, certB_b7, certB_b8, certB_b9, certB_b10, certB_b11, certB_b12, certB_b13, certB_b14, certB_b15, certB_b16, certB_b17, certB_b18, certB_b19, certB_b20, certB_b21, certB_b22, certB_b23, certB_b24, certB_b25, certB_b26, certB_b27, certB_b28, certB_b29, certB_b30, certB_b31, certB_b32, certB_b33, certB_b34, certB_b35, certB_b36, certB_b37, certB_b38, certB_b39, certB_b40, certB_b41]

theorem certB_sum : ((List.range (certB.N + 1)).map fun k => certB_ecl.getD k 0).sum + certB.mu +
    ((List.range certB.N).map fun i => certB_bcl.getD i 0).sum ≤ -9117/10000 := by decide +kernel

/-- `𝒟₂(V_B; ρ_B, μ_B) ≤ -9117/10000`, and the penalty is integrable. -/
theorem certB_D2 : MeasureTheory.IntegrableOn (certB.toSD.penFn VB certB.mu) (Set.Ioi 0) ∧
    certB.toSD.D2 VB certB.mu ≤ ((-9117/10000 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := certB.D2_le_claims certB_prob continuous_VB concave_VB VBF_eval (by decide +kernel)
    (VB_tail_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide)
    (fun k => certB_ecl.getD k 0) (fun i => certB_bcl.getD i 0) certB_E certB_B
  exact ⟨h1, h2.trans (by exact_mod_cast certB_sum)⟩

end FourNum.Frost.Certs
