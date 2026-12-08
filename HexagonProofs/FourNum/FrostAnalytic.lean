module

public import Mathlib

@[expose] public section

/-!
# Frostman verifier, part 2: the logarithmic potential of a step density

Closed forms and elementary inequalities for
`P(y; c, e) = ∫_c^e log|y - t| dt = F(e-y) - F(c-y)`, `F(t) = t log t - t`, and
`∫_a^b F(c - y) dy = G(c-a) - G(c-b)`, `G(t) = t²/2 log t - 3t²/4`
(with Mathlib's `log t = log |t|`).
-/

namespace FourNum.Frost

open Real Set intervalIntegral MeasureTheory Finset

/-- `F(t) = t log|t| - t`, an antiderivative of `log|t|`. -/
noncomputable def Fq (t : ℝ) : ℝ := t * log t - t

/-- `G(t) = t²/2 log|t| - 3t²/4`, an antiderivative of `F`. -/
noncomputable def Gq (t : ℝ) : ℝ := t ^ 2 / 2 * log t - 3 / 4 * t ^ 2

theorem Fq_neg (t : ℝ) : Fq (-t) = -Fq t := by
  unfold Fq; rw [log_neg_eq_log]; ring

theorem Gq_neg (t : ℝ) : Gq (-t) = Gq t := by
  unfold Gq; rw [log_neg_eq_log]; ring

theorem continuous_Fq : Continuous Fq := by
  unfold Fq
  exact continuous_mul_log.sub continuous_id

theorem continuous_Gq : Continuous Gq := by
  have h : Gq = fun t => t / 2 * (t * log t) - 3 / 4 * t ^ 2 := by
    funext t; unfold Gq; ring
  rw [h]
  exact ((continuous_id.div_const 2).mul continuous_mul_log).sub (continuous_const.mul (continuous_pow 2))

theorem hasDerivAt_Gq {t : ℝ} (ht : t ≠ 0) : HasDerivAt Gq (Fq t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    convert this using 1; ring
  have h2 := h1.mul (hasDerivAt_log ht)
  have h3 : HasDerivAt (fun t : ℝ => 3 / 4 * t ^ 2) (3 / 2 * t) t := by
    have := (hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)
    convert this using 1; ring
  have h4 : HasDerivAt (fun t => t ^ 2 / 2 * log t - 3 / 4 * t ^ 2)
      (t * log t + t ^ 2 / 2 * t⁻¹ - 3 / 2 * t) t := h2.sub h3
  have e : Gq = fun t => t ^ 2 / 2 * log t - 3 / 4 * t ^ 2 := rfl
  rw [e]
  convert h4 using 1
  unfold Fq
  rw [show t ^ 2 / 2 * t⁻¹ = t / 2 by field_simp]
  ring

/-- `∫_0^v F = G(v) - G(0)`. -/
theorem integral_Fq_zero (v : ℝ) : ∫ t in (0 : ℝ)..v, Fq t = Gq v - Gq 0 := by
  rcases le_total 0 v with hv | hv
  · exact integral_eq_sub_of_hasDerivAt_of_le hv continuous_Gq.continuousOn
      (fun x hx => hasDerivAt_Gq hx.1.ne') (continuous_Fq.intervalIntegrable _ _)
  · rw [integral_symm, integral_eq_sub_of_hasDerivAt_of_le hv continuous_Gq.continuousOn
      (fun x hx => hasDerivAt_Gq hx.2.ne) (continuous_Fq.intervalIntegrable _ _)]
    ring

theorem integral_Fq (u v : ℝ) : ∫ t in u..v, Fq t = Gq v - Gq u := by
  rw [← integral_add_adjacent_intervals (b := 0) (continuous_Fq.intervalIntegrable _ _)
    (continuous_Fq.intervalIntegrable _ _), integral_symm, integral_Fq_zero, integral_Fq_zero]
  ring

/-- `∫_c^e log|y - t| dt = F(e - y) - F(c - y)`. -/
theorem integral_log_abs_sub (y c e : ℝ) :
    ∫ t in c..e, log |y - t| = Fq (e - y) - Fq (c - y) := by
  have h : (fun t => log |y - t|) = fun t => log (t - y) := by
    funext t; rw [log_abs, ← log_neg_eq_log]; ring_nf
  rw [h, integral_comp_sub_right (fun t => log t) y, integral_log]
  unfold Fq
  ring

/-- `∫_a^b F(c - y) dy = G(c - a) - G(c - b)`. -/
theorem integral_Fq_sub (c a b : ℝ) : ∫ y in a..b, Fq (c - y) = Gq (c - a) - Gq (c - b) := by
  rw [integral_comp_sub_left Fq c, integral_Fq]

theorem intervalIntegrable_log_abs_sub (y c e : ℝ) :
    IntervalIntegrable (fun t => log |y - t|) volume c e := by
  have h : (fun t => log |y - t|) = fun t => log (y - t) := by
    funext t; rw [log_abs]
  rw [h]
  have := (intervalIntegrable_log' (a := y - c) (b := y - e)).comp_sub_left y
  simpa using this

/-- `∫_c^e (m - t)⁻¹ dt = log|m - c| - log|m - e|` for `m ∉ [c, e]`. -/
theorem integral_inv_sub {m c e : ℝ} (h : m ∉ uIcc c e) :
    ∫ t in c..e, (m - t)⁻¹ = log |m - c| - log |m - e| := by
  rw [integral_comp_sub_left (fun t => t⁻¹) m]
  have h0 : (0 : ℝ) ∉ uIcc (m - e) (m - c) := by
    intro h0
    apply h
    rw [Set.mem_uIcc] at h0 ⊢
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hne : m - c ≠ 0 := fun h' => h (by rw [show m = c by linarith]; exact Set.left_mem_uIcc)
  have hne' : m - e ≠ 0 := fun h' => h (by rw [show m = e by linarith]; exact Set.right_mem_uIcc)
  rw [integral_inv h0, log_div hne hne', log_abs, log_abs]

/-! ## Elementary inequalities -/

/-- The local part: `F(b - y) - F(a - y) ≤ F(b - a)` for `y ∈ [a, b]`. -/
theorem P_loc_le {a b y : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    Fq (b - y) - Fq (a - y) ≤ Fq (b - a) := by
  have e : a - y = -(y - a) := by ring
  rw [e, Fq_neg]
  unfold Fq
  set s := y - a
  set t := b - y
  have hs : 0 ≤ s := by simp only [s]; linarith
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hst : b - a = s + t := by simp only [s, t]; ring
  rw [hst]
  have h1 : s * log s ≤ s * log (s + t) := by
    rcases hs.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (log_le_log h (by linarith)) hs
  have h2 : t * log t ≤ t * log (s + t) := by
    rcases ht.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (log_le_log h (by linarith)) ht
  nlinarith

/-- The tangent bound for a piece `[c, e]` outside `(a, b)`:
`P(y; c, e) ≤ P(m; c, e) + (y - m) (log|m - c| - log|m - e|)`. -/
theorem P_tangent {a b c e y m : ℝ} (hce : c ≤ e) (hout : e ≤ a ∨ b ≤ c) (hay : a ≤ y)
    (hyb : y ≤ b) (ham : a < m) (hmb : m < b) :
    Fq (e - y) - Fq (c - y) ≤
      Fq (e - m) - Fq (c - m) + (y - m) * (log |m - c| - log |m - e|) := by
  have hm : m ∉ uIcc c e := by
    rw [Set.uIcc_of_le hce, Set.mem_Icc]
    rintro ⟨h1, h2⟩
    rcases hout with h | h <;> linarith
  rw [← integral_log_abs_sub, ← integral_log_abs_sub, ← integral_inv_sub hm, ← intervalIntegral.integral_const_mul,
    ← integral_add (intervalIntegrable_log_abs_sub m c e)]
  · refine integral_mono_on_of_le_Ioo hce (intervalIntegrable_log_abs_sub y c e) ?_ ?_
    · exact (intervalIntegrable_log_abs_sub m c e).add
        ((ContinuousOn.intervalIntegrable (continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht h0 =>
            hm (by have h0' : m - t = 0 := h0; rw [show m = t by linarith]; exact ht)))))
    · intro t ht
      have hw : 0 < (y - t) / (m - t) := by
        rcases hout with h | h
        · exact div_pos (by linarith [ht.2]) (by linarith [ht.2])
        · exact div_pos_of_neg_of_neg (by linarith [ht.1]) (by linarith [ht.1])
      have hmt : m - t ≠ 0 := by
        rcases hout with h | h
        · linarith [ht.2]
        · linarith [ht.1]
      have hyt : y - t ≠ 0 := fun h0 => by rw [h0, zero_div] at hw; exact lt_irrefl _ hw
      have hl := log_le_sub_one_of_pos hw
      rw [log_div hyt hmt] at hl
      rw [log_abs, log_abs]
      have : (y - t) / (m - t) - 1 = (y - m) * (m - t)⁻¹ := by field_simp; ring
      linarith
  · exact ContinuousOn.intervalIntegrable (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht h0 =>
        hm (by have h0' : m - t = 0 := h0; rw [show m = t by linarith]; exact ht)))

end FourNum.Frost
