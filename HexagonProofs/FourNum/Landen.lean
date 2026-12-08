module

public import Mathlib

@[expose] public section

/-!
# The dilogarithm on `[0,1]` and Landen's identity `Li₂(1/2) = π²/12 - (log 2)²/2`

`Li2 x = ∑_{n ≥ 1} xⁿ / n²`.  We prove Euler's reflection formula at `x = 1/2` by showing
that `f(x) = Li₂(x) + Li₂(1-x) + log x · log(1-x)` has zero derivative on `(0,1)` and tends
to `Li₂(1) = π²/6` as `x → 0⁺`.
-/

open Filter Topology Set

namespace FourNum

/-- The dilogarithm series `Li₂(x) = ∑_{n ≥ 1} xⁿ/n²`. -/
noncomputable def Li2 (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

lemma summable_inv_sq_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
  have h := (summable_nat_add_iff 1).mpr this
  simpa using h

lemma Li2_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ‖x ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hx.1 _),
    abs_of_nonneg (by positivity)]
  gcongr
  exact pow_le_one₀ hx.1 hx.2

lemma Li2_zero : Li2 0 = 0 := by simp [Li2]

lemma Li2_one : Li2 1 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  unfold Li2
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma continuousOn_Li2 : ContinuousOn Li2 (Icc 0 1) :=
  continuousOn_tsum (fun n => by fun_prop) summable_inv_sq_succ
    (fun n x hx => Li2_bound hx n)

/-- Derivative of `Li₂` on `(0,1)`. -/
lemma hasDerivAt_Li2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Li2 (-Real.log (1 - x) / x) x := by
  set r : ℝ := (1 + x) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith [hx.2]
  have hxr : x < r := by rw [hr]; linarith [hx.2]
  have hr0 : 0 < r := by rw [hr]; linarith [hx.1]
  have hderiv : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (y ^ n / ((n : ℝ) + 1)) y := by
    intro n y _
    have := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
    convert this using 1
    push_cast
    field_simp
  have hbd : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r → ‖y ^ n / ((n : ℝ) + 1)‖ ≤ r ^ n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    have h1 : |y| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n
    have h2 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc |y| ^ n / ((n : ℝ) + 1) ≤ |y| ^ n := div_le_self (by positivity) h2
      _ ≤ r ^ n := h1
  have hsum : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0.le hr1
  have hmain := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hderiv hbd
    (y₀ := 0) (by constructor <;> linarith) (by simp) (y := x)
    (by constructor <;> linarith [hx.1])
  have hval : ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -Real.log (1 - x) / x := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).div_const x
    have hx0 : x ≠ 0 := hx.1.ne'
    have hfun : (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) / x) = fun n : ℕ => x ^ n / ((n : ℝ) + 1) := by
      funext n
      rw [pow_succ]
      field_simp
    rw [hfun] at h
    exact h.tsum_eq
  rw [← hval]
  exact hmain

/-- Euler's reflection at `1/2`: `Li₂(1/2) = π²/12 - (log 2)²/2` (Landen). -/
theorem Li2_half : Li2 (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  set f : ℝ → ℝ := fun x => Li2 x + Li2 (1 - x) + Real.log x * Real.log (1 - x) with hf
  -- derivative zero on (0,1)
  have hfd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 x := by
    intro x hx
    have h1 := hasDerivAt_Li2 hx
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
    have h2 : HasDerivAt (fun y => Li2 (1 - y)) (-Real.log (1 - (1 - x)) / (1 - x) * (-1)) x := by
      have := (hasDerivAt_Li2 hx').comp x ((hasDerivAt_id x).const_sub 1)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.1.ne'
    have h4 : HasDerivAt (fun y => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x := by
      have := (Real.hasDerivAt_log (by linarith [hx.2] : (1 - x) ≠ 0)).comp x
        ((hasDerivAt_id x).const_sub 1)
      simpa [Function.comp_def] using this
    have h5 := (h1.add h2).add (h3.mul h4)
    convert h5 using 1
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    simp only [sub_sub_cancel]
    field_simp
    ring
  have hconst : ∀ x ∈ Ioo (0 : ℝ) 1, f x = f (1 / 2) := by
    intro x hx
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hfd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hfd y hy).deriv) hx (by norm_num)
  -- limit at 0⁺
  set l : Filter ℝ := 𝓝[Ioo 0 1] 0 with hl
  have : l.NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
  have hA : Tendsto Li2 l (𝓝 (Li2 0)) :=
    (continuousOn_Li2.continuousWithinAt (by simp)).mono Ioo_subset_Icc_self
  have hB : Tendsto (fun x => Li2 (1 - x)) l (𝓝 (Li2 1)) := by
    have hc : ContinuousWithinAt Li2 (Icc 0 1) 1 := continuousOn_Li2.continuousWithinAt (by simp)
    refine hc.tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 1) := by
        have h1 : Continuous fun x : ℝ => (1 : ℝ) - x := by fun_prop
        have := h1.tendsto (0 : ℝ)
        rwa [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      constructor <;> linarith [hx.1, hx.2]
  have hC : Tendsto (fun x => Real.log x * Real.log (1 - x)) l (𝓝 0) := by
    have hml : Tendsto (fun x : ℝ => x * Real.log x) l (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simp only [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hbound : ∀ᶠ x in l, ‖Real.log x * Real.log (1 - x)‖ ≤ 2 * ‖x * Real.log x‖ := by
      have hlt : ∀ᶠ x in l, x < 1 / 2 :=
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hlt, self_mem_nhdsWithin] with x hx hx01
      have h0 : 0 < x := hx01.1
      have h1 : 0 < 1 - x := by linarith
      have hup : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith)
      have hlo : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos h1
      have hlo' : -(2 * x) ≤ Real.log (1 - x) := by
        refine le_trans ?_ hlo
        rw [show 1 - (1 - x)⁻¹ = -(x / (1 - x)) by field_simp; ring]
        apply neg_le_neg
        rw [div_le_iff₀ h1]
        nlinarith
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos hup, abs_of_pos h0]
      have : -Real.log (1 - x) ≤ 2 * x := by linarith
      calc |Real.log x| * -Real.log (1 - x) ≤ |Real.log x| * (2 * x) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = 2 * (x * |Real.log x|) := by ring
    have h2 : Tendsto (fun x : ℝ => 2 * ‖x * Real.log x‖) l (𝓝 0) := by
      have := (hml.norm).const_mul 2
      simpa using this
    exact squeeze_zero_norm' hbound h2
  have hlim : Tendsto f l (𝓝 (Real.pi ^ 2 / 6)) := by
    have := (hA.add hB).add hC
    rw [Li2_zero, Li2_one] at this
    simpa [hf] using this
  have hlim2 : Tendsto f l (𝓝 (f (1 / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hconst x hx).symm
  have heq := tendsto_nhds_unique hlim2 hlim
  simp only [hf] at heq
  have hlog : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog] at heq
  linarith

end FourNum
