module

public import Mathlib

@[expose] public section

/-!
# `π²` is irrational

Adapted from Mathlib's `Mathlib/Analysis/Real/Pi/Irrational.lean`
(Copyright (c) 2022 Bhavik Mehta, Apache 2.0), whose auxiliary lemmas are private.
Cartwright's argument shows more than `π ∉ ℚ`: `sinPoly n` only involves even powers of `θ`,
so the same proof gives `(π/2)² ∉ ℚ`.
-/

noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat

namespace Zeta3.PiSq
/-- The sequence of integrals used for Cartwright's proof of irrationality of `π`. -/
private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

/--
Auxiliary for the proof that `π` is irrational.
While it is most natural to give the recursive formula for `I (n + 2) θ`, as well as give the second
base case of `I 1 θ`, it is in fact more convenient to give the recursive formula for `I (n + 1) θ`
in terms of `I n θ` and `I (n - 1) θ` (note the natural subtraction!).
Despite the usually inconvenient subtraction, this in fact allows deducing both of the above facts
with significantly fewer analysis computations.
In addition, note the `0 ^ n` on the right-hand side - this is intentional, and again allows
combining the proof of the "usual" recursion formula and the base case `I 1 θ`.
-/
private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/--
Auxiliary for the proof that `π` is irrational.
The recursive formula for `I (n + 2) θ * θ ^ 2` in terms of `I n θ` and `I (n + 1) θ`.
-/
private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

/--
Auxiliary for the proof that `π` is irrational.
The second base case for the induction on `n`, giving an explicit formula for `I 1 θ`.
-/
private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

/--
Auxiliary for the proof that `π` is irrational.
The first of the two integer-coefficient polynomials that describe the behaviour of the
sequence of integrals `I`.
While not given in the informal proof, these are easy to deduce from the recursion formulae.
-/
private def sinPoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sinPoly (n + 1) + monomial 2 (-4) * sinPoly n

/--
Auxiliary for the proof that `π` is irrational.
The second of the two integer-coefficient polynomials that describe the behaviour of the
sequence of integrals `I`.
While not given in the informal proof, these are easy to deduce from the recursion formulae.
-/
private def cosPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => monomial 1 (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cosPoly (n + 1) + monomial 2 (-4) * cosPoly n

/--
Auxiliary for the proof that `π` is irrational.
Prove a degree bound for `sinPoly n` by induction. Note this is where we find the value in an
explicit description of `sinPoly`.
-/
private lemma sinPoly_natDegree_le : ∀ n : ℕ, (sinPoly n).natDegree ≤ n
  | 0
  | 1 => by simp [sinPoly]
  | n + 2 => by
    rw [sinPoly]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (sinPoly_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    simpa [add_comm 2] using sinPoly_natDegree_le n

/--
Auxiliary for the proof that `π` is irrational.
Prove a degree bound for `cosPoly n` by induction. Note this is where we find the value in an
explicit description of `cosPoly`.
-/
private lemma cosPoly_natDegree_le : ∀ n : ℕ, (cosPoly n).natDegree ≤ n
  | 0 => by simp [cosPoly]
  | 1 => (natDegree_monomial_le _).trans (by simp)
  | n + 2 => by
      rw [cosPoly]
      refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
      · exact (cosPoly_natDegree_le (n + 1)).trans (by simp)
      exact natDegree_mul_le.trans (by simp [add_comm 2, cosPoly_natDegree_le n])

/--
Auxiliary for the proof that `π` is irrational.
The key lemma: the sequence of integrals `I` can be written as a linear combination of `sin` and
`cos`, with coefficients given by the polynomials `sinPoly` and `cosPoly`.
-/
private lemma sinPoly_add_cosPoly_eval (θ : ℝ) :
    ∀ n : ℕ,
      I n θ * θ ^ (2 * n + 1) = n ! * ((sinPoly n).eval₂ (Int.castRingHom _) θ * sin θ +
        (cosPoly n).eval₂ (Int.castRingHom _) θ * cos θ)
  | 0 => by simp [sinPoly, cosPoly, I_zero]
  | 1 => by simp [I_one, sinPoly, cosPoly, sub_eq_add_neg]
  | n + 2 => by
      calc I (n + 2) θ * θ ^ (2 * (n + 2) + 1) = I (n + 2) θ * θ ^ 2 * θ ^ (2 * n + 3) := by ring
        _ = 2 * (n + 2) * (2 * n + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1)) -
            4 * (n + 2) * (n + 1) * θ ^ 2 * (I n θ * θ ^ (2 * n + 1)) := by rw [recursion]; ring
        _ = _ := by simp [sinPoly_add_cosPoly_eval, sinPoly, cosPoly, Nat.factorial_succ]; ring

/--
Auxiliary for the proof that `π` is irrational.
For a polynomial `p` with natural degree `≤ k` and integer coefficients, evaluating `p` at a
rational `a / b` gives a rational of the form `z / b ^ k`.
TODO: should this be moved elsewhere? It uses none of the pi-specific definitions.
-/
private lemma is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

/--
Auxiliary for the proof that `π` is irrational.
The integrand in the definition of `I` is nonnegative and takes a positive value at least one point,
so the integral is positive.
-/
private lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

/--
Auxiliary for the proof that `π` is irrational.
The integrand in the definition of `I` is bounded by 1 and the interval has length 2, so the
integral is bounded above by `2`.
-/
private lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  have : |1 - x ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  bound [abs_cos_le_one]

/-- `sinPoly` written as a polynomial in `t = θ²`. -/
private def sinPolySq : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sinPolySq (n + 1) + monomial 1 (-4) * sinPolySq n

private lemma sinPolySq_natDegree_le : ∀ n : ℕ, (sinPolySq n).natDegree ≤ n
  | 0
  | 1 => by simp [sinPolySq]
  | n + 2 => by
    rw [sinPolySq]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (sinPolySq_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    have := sinPolySq_natDegree_le n
    have h1 : (monomial 1 (-4 : ℤ)).natDegree ≤ 1 := natDegree_monomial_le _
    omega

private lemma sinPoly_eq_sinPolySq (θ : ℝ) : ∀ n : ℕ,
    (sinPoly n).eval₂ (Int.castRingHom ℝ) θ = (sinPolySq n).eval₂ (Int.castRingHom ℝ) (θ ^ 2)
  | 0 => by simp [sinPoly, sinPolySq]
  | 1 => by simp [sinPoly, sinPolySq]
  | n + 2 => by
    rw [sinPoly, sinPolySq, eval₂_add, eval₂_add, eval₂_smul, eval₂_smul, eval₂_mul, eval₂_mul,
      sinPoly_eq_sinPolySq θ (n + 1), sinPoly_eq_sinPolySq θ n, eval₂_monomial, eval₂_monomial]
    ring

end Zeta3.PiSq

open Zeta3.PiSq in
/-- **`π²` is irrational.** -/
theorem Zeta3.irrational_pi_sq : Irrational (π ^ 2) := by
  have hdiv : Irrational ((π / 2) ^ 2) → Irrational (π ^ 2) := by
    intro h hq
    apply h
    obtain ⟨q, hq⟩ := hq
    exact ⟨q / 4, by push_cast; rw [hq]; ring⟩
  apply hdiv
  rintro ⟨q, hq⟩
  -- write `(π/2)² = a / b` with `a b : ℕ`, `b > 0`
  have hqpos : (0 : ℝ) < q := by rw [hq]; positivity
  have hq0 : 0 < q := by exact_mod_cast hqpos
  set a : ℕ := q.num.toNat with ha
  set b : ℕ := q.den with hb
  have hnum : (q.num : ℝ) = (a : ℝ) := by
    have : 0 ≤ q.num := (Rat.num_pos.mpr hq0).le
    rw [ha]; exact_mod_cast (Int.toNat_of_nonneg this).symm
  have hab : ((π / 2) ^ 2 : ℝ) = (a : ℝ) / b := by
    rw [← hq, ← hnum]; exact_mod_cast (Rat.num_div_den q).symm
  have hapos : (0 : ℝ) < a := by
    have : (0 : ℝ) < (a : ℝ) / b := hab ▸ (by positivity)
    have hbpos : (0 : ℝ) < b := by exact_mod_cast q.pos
    exact (div_pos_iff_of_pos_right hbpos).mp this
  have hbpos : (0 : ℝ) < b := by exact_mod_cast q.pos
  set θ : ℝ := π / 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hθle : θ ≤ 2 := by have := pi_le_four; rw [hθ]; linarith
  -- `a^n / n! → 0`
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (a : ℝ) ^ n / n ! < 1 / 4 :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨n, hn⟩ := hev.exists
  -- the integer `z`
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (sinPolySq n).eval₂ (Int.castRingHom ℝ) ((a : ℤ) / (b : ℤ)) *
      ((b : ℤ) : ℝ) ^ n = z := is_integer a b (sinPolySq_natDegree_le n)
  have e := sinPoly_add_cosPoly_eval θ n
  rw [hθ, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, add_zero, ← hθ,
    sinPoly_eq_sinPolySq, hab] at e
  push_cast at hz
  -- `z = I n θ * θ * a^n / n!`
  have hθpow : θ ^ (2 * n + 1) = θ * ((a : ℝ) / b) ^ n := by
    rw [pow_succ, pow_mul, hab]; ring
  have hzval : (z : ℝ) = I n θ * θ * (a : ℝ) ^ n / n ! := by
    rw [← hz]
    have hfact : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    field_simp
    rw [hθpow] at e
    rw [div_pow] at e
    field_simp at e
    linear_combination -e
  have hIpos : 0 < I n θ := I_pos
  have hIle : I n θ ≤ 2 := I_le n
  have hzpos : (0 : ℝ) < z := by rw [hzval]; positivity
  have hzlt : (z : ℝ) < 1 := by
    rw [hzval]
    have h1 : I n θ * θ ≤ 4 := by nlinarith
    have hfp : (0 : ℝ) ≤ (a : ℝ) ^ n / n ! := by positivity
    calc I n θ * θ * (a : ℝ) ^ n / n ! = I n θ * θ * ((a : ℝ) ^ n / n !) := by ring
      _ ≤ 4 * ((a : ℝ) ^ n / n !) := mul_le_mul_of_nonneg_right h1 hfp
      _ < 4 * (1 / 4) := by linarith
      _ = 1 := by norm_num
  have : (0 : ℤ) < z ∧ z < 1 := ⟨by exact_mod_cast hzpos, by exact_mod_cast hzlt⟩
  omega
