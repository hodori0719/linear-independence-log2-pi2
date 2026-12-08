module

public import Mathlib

@[expose] public section

/-!
# Irrationality of `log 2`

A self-contained Hermite-style proof that `Real.log 2` is irrational.  This closes the
degenerate subcase `c₂ = c₃ = 0` of the four-number theorem (the linear form reduces to
`q₀ + q₁ log 2`).

If `log 2 = a / b` with `a, b ≥ 1`, then `exp a = 2 ^ b` is an integer.  With
`p_n(x) = xⁿ (1 - x)ⁿ` and `G = ∑_{k ≤ 2n} (-1)ᵏ a^{2n-k} p_n^{(k)}` one has
`a G + G' = a^{2n+1} p_n`, hence

  `∫₀¹ e^{a x} a^{2n+1} p_n(x) dx = e^a G(1) - G(0)`,

an integer divisible by `n!`, positive, and at most `e^a a^{2n+1} 4^{-n}`; impossible for
large `n`.
-/

open Polynomial Filter Topology

namespace FourNum

/-- `p_n = Xⁿ (1 - X)ⁿ` over `ℤ`. -/
noncomputable def hp (n : ℕ) : ℤ[X] := X ^ n * (1 - X) ^ n

lemma hp_comp (n : ℕ) : (hp n).comp (1 - X) = hp n := by
  simp [hp, mul_comm]

lemma hp_natDegree (n : ℕ) : (hp n).natDegree ≤ 2 * n := by
  unfold hp
  have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    rw [show (1 - X : ℤ[X]) = -X + 1 by ring]
    exact (natDegree_add_le _ _).trans (by simp)
  calc (X ^ n * (1 - X) ^ n : ℤ[X]).natDegree
      ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X) ^ n : ℤ[X]).natDegree := natDegree_mul_le
    _ ≤ n + n * 1 := add_le_add (natDegree_X_pow_le n) (natDegree_pow_le_of_le n h1)
    _ = 2 * n := by ring

lemma dvd_eval_zero (n k : ℕ) :
    ((n.factorial : ℤ)) ∣ (derivative^[k] (hp n)).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]
  rcases lt_or_ge k n with h | h
  · have : (hp n).coeff k = 0 := by
      unfold hp
      rw [coeff_X_pow_mul']
      simp [not_le.mpr h]
    simp [this]
  · exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial h)) _

lemma eval_one_eq (n k : ℕ) :
    (derivative^[k] (hp n)).eval 1 = (-1) ^ k * (derivative^[k] (hp n)).eval 0 := by
  have := iterate_derivative_comp_one_sub_X (hp n) k
  rw [hp_comp] at this
  conv_lhs => rw [this]
  simp [eval_comp]

lemma dvd_eval_one (n k : ℕ) :
    ((n.factorial : ℤ)) ∣ (derivative^[k] (hp n)).eval 1 := by
  rw [eval_one_eq]
  exact Dvd.dvd.mul_left (dvd_eval_zero n k) _

/-- The auxiliary polynomial `G`. -/
noncomputable def hG (a n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (2 * n + 1), C ((-1) ^ k * (a : ℤ) ^ (2 * n - k)) * derivative^[k] (hp n)

lemma hG_ode (a n : ℕ) :
    C (a : ℤ) * hG a n + derivative (hG a n) = C ((a : ℤ) ^ (2 * n + 1)) * hp n := by
  set t : ℕ → ℤ[X] := fun k =>
    C ((-1) ^ k * (a : ℤ) ^ (2 * n + 1 - k)) * derivative^[k] (hp n) with ht
  have h1 : C (a : ℤ) * hG a n = ∑ k ∈ Finset.range (2 * n + 1), t k := by
    unfold hG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ht]
    rw [← mul_assoc, ← C_mul, show 2 * n + 1 - k = (2 * n - k) + 1 by omega, pow_succ]
    congr 2
    ring
  have h2 : derivative (hG a n) = -∑ k ∈ Finset.range (2 * n + 1), t (k + 1) := by
    unfold hG
    rw [derivative_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ht, derivative_C_mul, Function.iterate_succ_apply']
    rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega, pow_succ, ← neg_mul, ← C_neg]
    congr 2
    ring
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
  have h3 : t (2 * n + 1) = 0 := by
    simp only [ht]
    rw [iterate_derivative_eq_zero (by have := hp_natDegree n; omega)]
    simp
  rw [h3, sub_zero]
  simp [ht]

lemma hG_eval_zero_dvd (a n : ℕ) : ((n.factorial : ℤ)) ∣ (hG a n).eval 0 := by
  unfold hG
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun k _ => by
    rw [eval_mul, eval_C]
    exact Dvd.dvd.mul_left (dvd_eval_zero n k) _

lemma hG_eval_one_dvd (a n : ℕ) : ((n.factorial : ℤ)) ∣ (hG a n).eval 1 := by
  unfold hG
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun k _ => by
    rw [eval_mul, eval_C]
    exact Dvd.dvd.mul_left (dvd_eval_one n k) _

/-- Real version of `p_n`. -/
lemma hp_eval_real (n : ℕ) (x : ℝ) :
    ((hp n).map (Int.castRingHom ℝ)).eval x = x ^ n * (1 - x) ^ n := by
  simp [hp]

theorem irrational_log_two : Irrational (Real.log 2) := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < q := by rw [hq]; exact Real.log_pos (by norm_num)
  have hqpos : 0 < q := by exact_mod_cast hpos
  set a : ℕ := q.num.toNat with ha_def
  set b : ℕ := q.den with hb_def
  have hnum : (q.num : ℤ) = (a : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hqpos.le)).symm
  have hapos : 0 < a := by
    have : 0 < q.num := Rat.num_pos.mpr hqpos
    omega
  have hab : (a : ℝ) = b * Real.log 2 := by
    have h1 : (q : ℝ) * b = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    rw [hq] at h1
    rw [mul_comm, h1, hnum]
    push_cast
    rfl
  have hexp : Real.exp a = 2 ^ b := by
    rw [hab, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  -- the integral identity
  have key : ∀ n : ℕ, ∃ z : ℤ,
      ∫ x in (0 : ℝ)..1, Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))
        = (n.factorial : ℝ) * z := by
    intro n
    set G : ℝ[X] := (hG a n).map (Int.castRingHom ℝ) with hGdef
    have hode : ∀ x : ℝ, (a : ℝ) * G.eval x + (derivative G).eval x
        = (a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n) := by
      intro x
      have := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval x) (hG_ode a n)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
        eval_C] at this
      rw [← hp_eval_real, hGdef, derivative_map]
      simpa using this
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => Real.exp (a * y) * G.eval y)
          (Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (a * y)) (Real.exp (a * x) * a) x := by
        have := ((hasDerivAt_id x).const_mul (a : ℝ)).exp
        simpa [mul_comm] using this
      have h2 := h1.mul (Polynomial.hasDerivAt G x)
      convert h2 using 1
      rw [← hode x]
      ring
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, Real.exp_zero, one_mul]
    rw [hexp]
    obtain ⟨u, hu⟩ := hG_eval_one_dvd a n
    obtain ⟨v, hv⟩ := hG_eval_zero_dvd a n
    refine ⟨2 ^ b * u - v, ?_⟩
    have e1 : G.eval 1 = (((hG a n).eval 1 : ℤ) : ℝ) := by
      rw [hGdef, eval_one_map]; rfl
    have e0 : G.eval 0 = (((hG a n).eval 0 : ℤ) : ℝ) := by
      rw [hGdef, eval_zero_map]; rfl
    rw [e1, e0, hu, hv]
    push_cast
    ring
  -- positivity and upper bound
  have hlow : ∀ n : ℕ, 0 < ∫ x in (0 : ℝ)..1,
      Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
    intro n
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun x hx => ?_) (by norm_num)
    have h0 : 0 < x := hx.1
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have ha' : (0 : ℝ) < a := by exact_mod_cast hapos
    positivity
  have hup : ∀ n : ℕ, ∫ x in (0 : ℝ)..1,
      Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))
        ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
    intro n
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    have hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))‖
          ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have h0 : 0 < x := hx.1
      have h1 : 0 ≤ 1 - x := by linarith [hx.2]
      have ha' : (0 : ℝ) ≤ a := by positivity
      have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hxx : x ^ n * (1 - x) ^ n ≤ (1 / 4) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hx4 n
      have he : Real.exp (a * x) ≤ Real.exp a := by
        apply Real.exp_le_exp.mpr
        nlinarith [hx.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_one, mul_one] at this
    exact (Real.le_norm_self _).trans this
  -- contradiction for large n
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop ((a : ℝ) ^ 2 / 4)
  have hc : 0 < Real.exp a * a := by
    have : (0 : ℝ) < a := by exact_mod_cast hapos
    positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (Real.exp a * a) by
    positivity))).exists
  obtain ⟨z, hz⟩ := key n
  have hpos' := hlow n
  rw [hz] at hpos'
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hz1 : (1 : ℝ) ≤ z := by
    have : (0 : ℝ) < z := by
      by_contra h
      push Not at h
      nlinarith
    have : (0 : ℤ) < z := by exact_mod_cast this
    exact_mod_cast this
  have h3 := hup n
  rw [hz] at h3
  have h4 : (n.factorial : ℝ) ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
    nlinarith
  have h5 : Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n)
      = (Real.exp a * a) * (((a : ℝ) ^ 2 / 4) ^ n) := by
    rw [div_pow, div_pow, pow_succ, pow_mul, one_pow]
    ring
  rw [h5] at h4
  rw [lt_div_iff₀ hc] at hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hfac] at hn
  linarith

end FourNum
