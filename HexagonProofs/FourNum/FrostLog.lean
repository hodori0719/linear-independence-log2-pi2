module

public import Mathlib

@[expose] public section

/-!
# Frostman verifier, part 1: certified rational bounds for `log`

`logLo x ≤ Real.log x ≤ logHi x` for every rational `x` (with Mathlib's convention
`log x = log |x|`, `log 0 = 0`). The bounds are computed by argument reduction `|x| = 2^k r` and
the series `log r = 2 ∑ z^{2j+1}/(2j+1)`, `z = (r-1)/(r+1)`, with an explicit geometric tail.
-/

namespace FourNum.Frost

open Finset

/-! ## Computation -/

/-- Rounding to the grid `2^{-64}ℤ`. -/
def rdn (q : ℚ) : ℚ := ((⌊q * 2 ^ 64⌋ : ℤ) : ℚ) / 2 ^ 64
def rup (q : ℚ) : ℚ := ((⌈q * 2 ^ 64⌉ : ℤ) : ℚ) / 2 ^ 64

theorem rdn_le (q : ℚ) : rdn q ≤ q := by
  unfold rdn
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- Partial sum `2 ∑_{j<n} z^{2j+1}/(2j+1)`. -/
def atS (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atS z n + 2 * z ^ (2 * n + 1) / (2 * n + 1)

/-- Tail bound `2 |z|^{2n+1} / ((2n+1)(1 - z²))`. -/
def atT (z : ℚ) (n : ℕ) : ℚ := 2 * |z| ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2))

/-- Number of series terms. -/
def nTerms : ℕ := 12

/-- Bit length (structural, for kernel evaluation). -/
def blen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else blen f (n / 2) + 1

/-- Exponent `k` with `x / 2^k ∈ (1/2, 2)` (soundness does not depend on the choice). -/
def redExp (x : ℚ) : ℤ := (blen 200 x.num.natAbs : ℤ) - (blen 200 x.den : ℤ)

/-- Refined exponent with `x / 2^k ∈ [2/3, 4/3]` when possible. -/
def redExp2 (x : ℚ) : ℤ :=
  let k := redExp x
  let r := x / 2 ^ k
  if r > 4 / 3 then k + 1 else if r < 2 / 3 then k - 1 else k

/-- `log 2 ∈ [L2lo, L2hi]`. -/
def L2lo : ℚ := 12786308645202655659 / 18446744073709551616
def L2hi : ℚ := 3196577161300663915 / 4611686018427387904

/-- Lower bound for `log x`, `x > 0`. -/
def logLoPos (x : ℚ) : ℚ :=
  let k := redExp2 x
  let r := x / 2 ^ k
  let z := (r - 1) / (r + 1)
  rdn ((if 0 ≤ k then (k : ℚ) * L2lo else (k : ℚ) * L2hi) + (atS z nTerms - atT z nTerms))

/-- Upper bound for `log x`, `x > 0`. -/
def logHiPos (x : ℚ) : ℚ :=
  let k := redExp2 x
  let r := x / 2 ^ k
  let z := (r - 1) / (r + 1)
  rup ((if 0 ≤ k then (k : ℚ) * L2hi else (k : ℚ) * L2lo) + (atS z nTerms + atT z nTerms))

def logLo (x : ℚ) : ℚ := if x = 0 then 0 else logLoPos |x|
def logHi (x : ℚ) : ℚ := if x = 0 then 0 else logHiPos |x|

/-! ## Soundness -/

theorem atS_cast (z : ℚ) (n : ℕ) :
    ((atS z n : ℚ) : ℝ) = ∑ k ∈ range n, (2 : ℝ) * (1 / (2 * k + 1)) * (z : ℝ) ^ (2 * k + 1) := by
  induction n with
  | zero => simp [atS]
  | succ n ih =>
    rw [atS, sum_range_succ, ← ih]
    push_cast
    ring

/-- The tail estimate for `log((1+z)/(1-z))`. -/
theorem abs_log_sub_atS {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    |Real.log (1 + z) - Real.log (1 - z) -
        ∑ k ∈ range n, (2 : ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1)| ≤
      2 * |z| ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2)) := by
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1) with hf
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz
  have hz2 : z ^ 2 < 1 := by
    have := sq_abs z
    nlinarith [abs_nonneg z]
  have hz20 : 0 ≤ z ^ 2 := sq_nonneg z
  set C : ℝ := 2 * |z| ^ (2 * n + 1) / (2 * n + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  have hg : HasSum (fun k : ℕ => C * (z ^ 2) ^ k) (C * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one hz20 hz2).mul_left C
  have hbound : ∀ k : ℕ, ‖f (k + n)‖ ≤ C * (z ^ 2) ^ k := by
    intro k
    simp only [hf, hC, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_pow]
    have e : 2 * (k + n) + 1 = (2 * n + 1) + 2 * k := by ring
    have e' : ((k + n : ℕ) : ℝ) = (k : ℝ) + n := by push_cast; ring
    rw [e', e, pow_add, pow_mul, sq_abs]
    have h1 : |(1 : ℝ) / (2 * ((k : ℝ) + n) + 1)| ≤ 1 / (2 * n + 1) := by
      rw [abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h2 : |(2 : ℝ)| = 2 := abs_two
    rw [h2]
    calc 2 * |1 / (2 * ((k : ℝ) + n) + 1)| * (|z| ^ (2 * n + 1) * (z ^ 2) ^ k)
        ≤ 2 * (1 / (2 * n + 1)) * (|z| ^ (2 * n + 1) * (z ^ 2) ^ k) := by
          gcongr
      _ = 2 * |z| ^ (2 * n + 1) / (2 * n + 1) * (z ^ 2) ^ k := by ring
  have hsumm : Summable fun k => ‖f (k + n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hg.summable
  have h1 : ‖∑' k, f (k + n)‖ ≤ ∑' k, ‖f (k + n)‖ := norm_tsum_le_tsum_norm hsumm
  have h2 : ∑' k, ‖f (k + n)‖ ≤ ∑' k, C * (z ^ 2) ^ k :=
    Summable.tsum_le_tsum hbound hsumm hg.summable
  rw [hg.tsum_eq] at h2
  have heq : Real.log (1 + z) - Real.log (1 - z) - ∑ k ∈ range n, f k = ∑' k, f (k + n) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add n]
    ring
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∑' k, f (k + n)‖ ≤ C * (1 - z ^ 2)⁻¹ := h1.trans h2
    _ = 2 * |z| ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2)) := by
      rw [hC]; field_simp

/-- `log r = log(1+z) - log(1-z)` for `z = (r-1)/(r+1)`, `r > 0`. -/
theorem log_eq_atanh {r : ℝ} (hr : 0 < r) :
    Real.log r = Real.log (1 + (r - 1) / (r + 1)) - Real.log (1 - (r - 1) / (r + 1)) := by
  have h1 : 1 + (r - 1) / (r + 1) = 2 * r / (r + 1) := by field_simp; ring
  have h2 : 1 - (r - 1) / (r + 1) = 2 / (r + 1) := by field_simp; ring
  rw [h1, h2, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem abs_z_lt_one {r : ℝ} (hr : 0 < r) : |(r - 1) / (r + 1)| < 1 := by
  rw [abs_div, abs_of_pos (by linarith : 0 < r + 1), div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

/-- Two-sided series bound for `log r`, `r > 0` rational. -/
theorem log_mem_series {r : ℚ} (hr : 0 < r) (n : ℕ) :
    ((atS ((r - 1) / (r + 1)) n - atT ((r - 1) / (r + 1)) n : ℚ) : ℝ) ≤ Real.log (r : ℝ) ∧
      Real.log (r : ℝ) ≤ ((atS ((r - 1) / (r + 1)) n + atT ((r - 1) / (r + 1)) n : ℚ) : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hz := abs_z_lt_one hr'
  have hb := abs_log_sub_atS hz n
  rw [← log_eq_atanh hr'] at hb
  have hS := atS_cast ((r - 1) / (r + 1)) n
  push_cast at hS ⊢
  rw [← hS] at hb
  have hT : ((atT ((r - 1) / (r + 1)) n : ℚ) : ℝ) =
      2 * |((r : ℝ) - 1) / ((r : ℝ) + 1)| ^ (2 * n + 1) /
        ((2 * n + 1) * (1 - (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ 2)) := by
    unfold atT; push_cast; ring
  rw [← hT] at hb
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

theorem log_two_mem : (L2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (L2hi : ℝ) := by
  have h := log_mem_series (r := 2) (by norm_num) 40
  have e : ((2 : ℚ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [e] at h
  have hlo : L2lo ≤ atS (1 / 3) 40 - atT (1 / 3) 40 := by
    unfold L2lo; decide +kernel
  have hhi : atS (1 / 3) 40 + atT (1 / 3) 40 ≤ L2hi := by
    unfold L2hi; decide +kernel
  push_cast at h
  constructor
  · exact le_trans (by exact_mod_cast hlo) h.1
  · exact le_trans h.2 (by exact_mod_cast hhi)

theorem logPos_mem {x : ℚ} (hx : 0 < x) :
    (logLoPos x : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (logHiPos x : ℝ) := by
  set k := redExp2 x
  set r : ℚ := x / 2 ^ k with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hxr : (x : ℝ) = (2 : ℝ) ^ k * (r : ℝ) := by
    rw [hrdef]; push_cast; field_simp
  have hlog : Real.log (x : ℝ) = k * Real.log 2 + Real.log (r : ℝ) := by
    rw [hxr, Real.log_mul (by positivity) (by exact_mod_cast hr.ne'), Real.log_zpow]
  have hs := log_mem_series hr nTerms
  obtain ⟨h2lo, h2hi⟩ := log_two_mem
  have hk2lo : ((if 0 ≤ k then (k : ℚ) * L2lo else (k : ℚ) * L2hi : ℚ) : ℝ) ≤ k * Real.log 2 := by
    split_ifs with hk
    · push_cast
      exact mul_le_mul_of_nonneg_left h2lo (by exact_mod_cast hk)
    · push_cast
      exact mul_le_mul_of_nonpos_left h2hi (by push Not at hk; exact_mod_cast hk.le)
  have hk2hi : k * Real.log 2 ≤ ((if 0 ≤ k then (k : ℚ) * L2hi else (k : ℚ) * L2lo : ℚ) : ℝ) := by
    split_ifs with hk
    · push_cast
      exact mul_le_mul_of_nonneg_left h2hi (by exact_mod_cast hk)
    · push_cast
      exact mul_le_mul_of_nonpos_left h2lo (by push Not at hk; exact_mod_cast hk.le)
  constructor
  · unfold logLoPos
    simp only []
    refine le_trans (Rat.cast_le.mpr (rdn_le _)) ?_
    push_cast
    rw [hlog]
    have := hs.1
    push_cast at hk2lo this
    linarith
  · unfold logHiPos
    simp only []
    refine le_trans ?_ (Rat.cast_le.mpr (le_rup _))
    push_cast
    rw [hlog]
    have := hs.2
    push_cast at hk2hi this
    linarith

/-- **Soundness of the log bounds.** -/
theorem log_mem (x : ℚ) :
    (logLo x : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (logHi x : ℝ) := by
  unfold logLo logHi
  split_ifs with h
  · subst h; simp
  · have hx : 0 < |x| := abs_pos.mpr h
    have := logPos_mem hx
    rw [show ((|x| : ℚ) : ℝ) = |(x : ℝ)| by push_cast; rfl, Real.log_abs] at this
    exact this

end FourNum.Frost
