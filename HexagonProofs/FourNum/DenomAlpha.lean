module

public import Mathlib
public import HexagonProofs.FourNum.Defs
public import HexagonProofs.FourNum.NVClosed
public import HexagonProofs.DBval

@[expose] public section

/-!
# Denominator bound, part 1: 2-adic vanishing (`V₂(m) = ∑_{k < m} ⌊(k+1)/3⌋`, Lemma 3.1)

We prove the formal `α = 0` vanishing order of `det 𝒩_m^{(K)}(α; u)` purely algebraically inside
`PowerSeries ℚ`, using the monic cap-3 zero basis `P_k(t) = ∏_{j < k} (t + ⌊(j+1)/3⌋)` and the
exact power-series expansions of `M₀(x; q)` and `M₁(x; q)` at `x = (α - 1)⁻¹ = -∑_{s ≥ 0} αˢ`.

Clearing denominators in `α` by scaling column `k` by `(α - 1)^k` produces a polynomial matrix
`PmatPoly` over `ℚ[X]` whose determinant `F(X)` satisfies:
1. `F.coeff s = 0` for all `s < V2 m`;
2. `F.eval 2 = (Nmat (2 : ℚ) c₁ c₂ c₃ m K u).det`;
3. every coefficient of `2^{2 m ⌊log₂ K⌋} F(X)` lies in `Zeta3.pIntRing 2`.

Dividing `F` by `X ^ (V2 m)` preserves `2`-integrality of every coefficient directly, yielding
`val_two_Nmat_det`: `2^{2 m ⌊log₂ K⌋ - V2 m} * det 𝒩(2; u) ∈ ℤ_{(2)}`.
-/

open Polynomial Finset Matrix

namespace FourNum.Denom

/-- `V₂(m) = ∑_{k < m} ⌊(k + 1) / 3⌋ = m² / 6 - O(m)`. -/
def V2 (m : ℕ) : ℕ := ∑ k ∈ range m, (k + 1) / 3

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (i : ℕ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i :=
  map_sum (Polynomial.lcoeff ℚ i) f s

/-- The canonical embedding `ℚ[X] →+* PowerSeries ℚ`. -/
noncomputable abbrev toPS : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom

private lemma toPS_C (a : ℚ) : toPS (C a) = PowerSeries.C a := by
  simp [toPS]

private lemma toPS_X_pow (n : ℕ) : toPS ((X : ℚ[X]) ^ n) = PowerSeries.X ^ n := by
  simp [toPS]

private lemma coeff_toPS (p : ℚ[X]) (s : ℕ) : PowerSeries.coeff s (toPS p) = p.coeff s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, coeff_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, toPS_C, toPS_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_C_mul, coeff_X_pow]

/-! ## Binomial-basis expansion and identities -/

theorem descPochhammer_monic_rat (k : ℕ) : (descPochhammer ℚ k).Monic := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (monic_X_sub_C _)

theorem binomP_natDegree (k : ℕ) : (binomP k : ℚ[X]).natDegree = k := by
  rw [binomP, natDegree_C_mul (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)),
    descPochhammer_natDegree ℚ k]

theorem binomP_leadingCoeff (k : ℕ) :
    (binomP k : ℚ[X]).coeff k = ((k.factorial : ℚ))⁻¹ := by
  have hdeg : (descPochhammer ℚ k).natDegree = k := descPochhammer_natDegree ℚ k
  have hmon : (descPochhammer ℚ k).Monic := descPochhammer_monic_rat k
  have hc : (descPochhammer ℚ k).coeff k = 1 := by
    have := hmon.leadingCoeff
    rwa [leadingCoeff, hdeg] at this
  rw [binomP, coeff_C_mul, hc, mul_one]

theorem eq_sum_newton_binomP_of_le : ∀ (n : ℕ) (Q : ℚ[X]), Q.natDegree ≤ n →
    Q = ∑ r ∈ range (n + 1), C (newton Q r) * binomP r := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [range_one, sum_singleton, binomP, descPochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, C_1, mul_one, newton_eq_sum, range_one, sum_singleton]
    simp only [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero]
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ), eval_C, mul_one]
  | succ n ih =>
    intro Q hQ
    set a : ℚ := ((n + 1).factorial : ℚ) * Q.coeff (n + 1)
    set R : ℚ[X] := Q - C a * binomP (n + 1)
    have hRdeg : R.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
      rw [show R = Q - C a * binomP (n + 1) from rfl, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hlt
      · rw [binomP_leadingCoeff]
        have hf : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
        dsimp only [a]; field_simp [hf]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          coeff_eq_zero_of_natDegree_lt (by rw [binomP_natDegree]; exact hlt), mul_zero, sub_zero]
    have hR := ih R hRdeg
    have hQeq : Q = ∑ r ∈ range (n + 1), C (newton R r) * binomP r + C a * binomP (n + 1) := by
      rw [← hR]; dsimp only [R]; ring
    have hQsum : Q = ∑ i ∈ range (n + 2), C (if i ≤ n then newton R i else a) * binomP i := by
      rw [hQeq]
      conv_rhs => rw [sum_range_succ, ite_eq_right (by omega)]
      congr 1
      exact sum_congr rfl fun i hi => by rw [ite_eq_left (by have := mem_range.mp hi; omega)]
    have hcoeff_lt : ∀ r ∈ range (n + 1), newton Q r = newton R r := by
      intro r hr
      conv_lhs => rw [hQsum]
      rw [newton_sum]
      simp_rw [newton_C_mul, newton_binomP]
      rw [sum_eq_single r]
      · simp [show r ≤ n by have := mem_range.mp hr; omega]
      · intro i _ hir; simp [hir.symm]
      · intro hr'; exact absurd (mem_range.mpr (by have := mem_range.mp hr; omega)) hr'
    have hcoeff_top : newton Q (n + 1) = a := by
      conv_lhs => rw [hQsum]
      rw [newton_sum]
      simp_rw [newton_C_mul, newton_binomP]
      rw [sum_eq_single (n + 1)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
    rw [sum_range_succ, hcoeff_top]
    conv_rhs => rw [sum_congr rfl fun r hr => by rw [hcoeff_lt r hr]]
    exact hQeq

theorem eq_sum_newton_binomP (Q : ℚ[X]) :
    Q = ∑ r ∈ range (Q.natDegree + 1), C (newton Q r) * binomP r :=
  eq_sum_newton_binomP_of_le Q.natDegree Q le_rfl

theorem binomP_eval_neg_nat (k s : ℕ) :
    (binomP k : ℚ[X]).eval (-(s : ℚ)) =
      if k = 0 then 1 else if s = 0 then 0 else (-1 : ℚ) ^ k * ((s + k - 1).choose k : ℚ) := by
  induction k with
  | zero =>
    simp [binomP]
  | succ k ih =>
    rw [binomP_succ, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_C, ih]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [show k ≠ 0 by omega]
    · simp only [show s ≠ 0 by omega, ↓reduceIte]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [↓reduceIte, Nat.cast_zero, zero_add, inv_one, one_mul, sub_zero, pow_one,
          Nat.add_sub_cancel, Nat.choose_one_right]; ring
      · simp only [show k ≠ 0 by omega, ↓reduceIte]
        have hch := Nat.add_one_mul_choose_eq (s + k - 1) k
        have heq : s + k - 1 + 1 = s + k := by omega
        rw [heq] at hch
        have hchQ : ((s + k : ℕ) : ℚ) * ((s + k - 1).choose k : ℚ) =
            ((s + k).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hch
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        rw [show s + (k + 1) - 1 = s + k by omega]
        push_cast at hchQ ⊢
        calc ((k : ℚ) + 1)⁻¹ * (((-1 : ℚ) ^ k * ((s + k - 1).choose k : ℚ)) * (-(s : ℚ) - (k : ℚ)))
            = ((k : ℚ) + 1)⁻¹ * (-((-1 : ℚ) ^ k) * (((s : ℚ) + (k : ℚ)) * ((s + k - 1).choose k : ℚ))) := by ring
          _ = ((k : ℚ) + 1)⁻¹ * (-((-1 : ℚ) ^ k) * (((s + k).choose (k + 1) : ℚ) * ((k : ℚ) + 1))) := by rw [hchQ]
          _ = (-1 : ℚ) ^ (k + 1) * ((s + k).choose (k + 1) : ℚ) := by
              rw [pow_succ]; field_simp [hk1]

theorem binomP_comp_add_one (k : ℕ) :
    (binomP (k + 1) : ℚ[X]).comp (X + 1) = binomP (k + 1) + binomP k := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ)))
  rintro _ ⟨n, rfl⟩
  have h1 : (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
  simp only [Set.mem_ofPred_eq, eval_comp, eval_add, eval_X, eval_one, h1, binomP_eval_nat]
  rw [Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem derivative_binomP_comp_add_one (k : ℕ) :
    (derivative (binomP (k + 1) : ℚ[X])).comp (X + 1) =
      derivative (binomP (k + 1)) + derivative (binomP k) := by
  have h := congrArg derivative (binomP_comp_add_one k)
  rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    derivative_add] at h
  exact h

theorem derivative_binomP_eval_zero (k : ℕ) (hk : 1 ≤ k) :
    (derivative (binomP k : ℚ[X])).eval 0 = (-1 : ℚ) ^ (k - 1) / (k : ℚ) := by
  rw [derivative_binomP, eval_finsetSum]
  rw [sum_eq_single 0]
  · simp [binomP, dcoef]
  · intro j _ hj0
    rw [eval_mul, eval_C]
    have h0 : (binomP j : ℚ[X]).eval 0 = 0 := by
      have := binomP_eval_neg_nat j 0
      simpa [hj0] using this
    rw [h0, mul_zero]
  · intro h0; exact absurd (mem_range.mpr (by omega)) h0

/-! ## Formal power series at `α = 0` (`x = (α - 1)⁻¹ = -∑ αˢ`) -/

/-- `x = (α - 1)⁻¹ = -∑_{s ≥ 0} αˢ` in `ℚ[[α]]`. -/
noncomputable def xPS : PowerSeries ℚ := PowerSeries.mk fun _ => (-1 : ℚ)

theorem coeff_xPS (s : ℕ) : PowerSeries.coeff s xPS = -1 := PowerSeries.coeff_mk s _

theorem one_sub_X_mul_xPS : (1 - PowerSeries.X) * xPS = (-1 : PowerSeries ℚ) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_xPS]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, map_neg, PowerSeries.coeff_zero_one]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_xPS, sub_self, map_neg,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), neg_zero]

theorem X_sub_one_mul_xPS : (PowerSeries.X - 1) * xPS = (1 : PowerSeries ℚ) := by
  calc (PowerSeries.X - 1) * xPS = -((1 - PowerSeries.X) * xPS) := by ring
    _ = -(-1) := by rw [one_sub_X_mul_xPS]
    _ = 1 := neg_neg 1

theorem coeff_xPS_pow (k : ℕ) (hk : 1 ≤ k) (s : ℕ) :
    PowerSeries.coeff s (xPS ^ k) = (-1 : ℚ) ^ k * ((s + k - 1).choose (k - 1) : ℚ) := by
  induction k, hk using Nat.le_induction generalizing s with
  | base =>
    simp [coeff_xPS]
  | succ k hk ih =>
    have hrec : (1 - PowerSeries.X) * xPS ^ (k + 1) = -xPS ^ k := by
      rw [pow_succ', ← mul_assoc, one_sub_X_mul_xPS, neg_one_mul]
    induction s with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_xPS]
      simp
    | succ s ihs =>
      have h1 := congrArg (PowerSeries.coeff (s + 1)) hrec
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, map_neg] at h1
      have h2 : PowerSeries.coeff (s + 1) (xPS ^ (k + 1)) =
          PowerSeries.coeff s (xPS ^ (k + 1)) - PowerSeries.coeff (s + 1) (xPS ^ k) := by
        linarith
      rw [h2, ihs, ih (s + 1)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have heq1 : s + 1 + (k' + 1 + 1) - 1 = s + k' + 2 := by omega
      have heq2 : s + (k' + 1 + 1) - 1 = s + k' + 1 := by omega
      have heq3 : s + 1 + (k' + 1) - 1 = s + k' + 1 := by omega
      have heq4 : k' + 1 + 1 - 1 = k' + 1 := by omega
      have heq5 : k' + 1 - 1 = k' := by omega
      rw [heq1, heq2, heq3, heq4, heq5, show s + k' + 2 = (s + k' + 1) + 1 by omega,
        Nat.choose_succ_succ (s + k' + 1) k']
      push_cast
      rw [pow_succ]
      ring

/-- `m0val xPS r` in `PowerSeries ℚ`. -/
noncomputable def m0valPS : ℕ → PowerSeries ℚ
  | 0 => xPS
  | r + 1 => xPS ^ (r + 1) + xPS ^ (r + 2)

/-- `m1val xPS r` in `PowerSeries ℚ`. -/
noncomputable def m1valPS : ℕ → PowerSeries ℚ
  | 0 => 0
  | r + 1 =>
    PowerSeries.C (harmonic r : ℚ) * xPS ^ (r + 1) +
      PowerSeries.C (harmonic (r + 1) : ℚ) * xPS ^ (r + 2)

/-- `M₀(xPS; Q)` in `PowerSeries ℚ`. -/
noncomputable def M0PS (Q : ℚ[X]) : PowerSeries ℚ :=
  ∑ r ∈ range (Q.natDegree + 1), PowerSeries.C (newton Q r) * m0valPS r

/-- `M₁(xPS; Q)` in `PowerSeries ℚ`. -/
noncomputable def M1PS (Q : ℚ[X]) : PowerSeries ℚ :=
  ∑ r ∈ range (Q.natDegree + 1), PowerSeries.C (newton Q r) * m1valPS r

/-- Exact `s`-th coefficient of `M₁(xPS; Q)`. -/
noncomputable def m1Coeff (Q : ℚ[X]) (s : ℕ) : ℚ :=
  (derivative Q).eval (-(s : ℚ)) - (harmonic s : ℚ) * Q.eval (-(s : ℚ)) +
    ∑ j ∈ Ico 1 (s + 1), Q.eval (-((s - j : ℕ) : ℚ)) / (j : ℚ)

theorem coeff_m0valPS (k s : ℕ) :
    PowerSeries.coeff s (m0valPS k) = -(binomP k : ℚ[X]).eval (-(s : ℚ)) := by
  rw [binomP_eval_neg_nat]
  cases k with
  | zero =>
    simp [m0valPS, coeff_xPS]
  | succ k =>
    simp only [m0valPS, map_add, coeff_xPS_pow (k + 1) (by omega), coeff_xPS_pow (k + 2) (by omega),
      Nat.add_one_ne_zero, ↓reduceIte]
    cases s with
    | zero =>
      simp [pow_succ]
    | succ s =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have h1 : s + 1 + (k + 1) - 1 = s + k + 1 := by omega
      have h2 : s + 1 + (k + 2) - 1 = s + k + 2 := by omega
      have h3 : k + 1 - 1 = k := by omega
      have h4 : k + 2 - 1 = k + 1 := by omega
      rw [h1, h2, h3, h4, show s + k + 2 = (s + k + 1) + 1 by omega,
        Nat.choose_succ_succ (s + k + 1) k]
      push_cast
      rw [pow_succ]
      ring

theorem one_sub_X_mul_m1valPS_add (k : ℕ) :
    (1 - PowerSeries.X) * m1valPS (k + 2) + m1valPS (k + 1) =
      -PowerSeries.C (((k + 1 : ℕ) : ℚ)⁻¹) * xPS ^ (k + 1) -
        PowerSeries.C (((k + 2 : ℕ) : ℚ)⁻¹) * xPS ^ (k + 2) := by
  simp only [m1valPS]
  have hmul : ∀ n : ℕ, (1 - PowerSeries.X) * xPS ^ (n + 1) = -xPS ^ n := fun n => by
    rw [pow_succ', ← mul_assoc, one_sub_X_mul_xPS, neg_one_mul]
  have hcomm : ∀ (a : ℚ) (n : ℕ),
      (1 - PowerSeries.X) * (PowerSeries.C a * xPS ^ (n + 1)) =
        -PowerSeries.C a * xPS ^ n := fun a n => by
    rw [← mul_assoc, mul_comm (1 - PowerSeries.X) (PowerSeries.C a), mul_assoc, hmul]; ring
  rw [mul_add, hcomm, hcomm]
  have hh1 : (harmonic (k + 1) : ℚ) - (harmonic k : ℚ) = ((k + 1 : ℕ) : ℚ)⁻¹ := by
    rw [harmonic_succ]; push_cast; ring
  have hh2 : (harmonic (k + 2) : ℚ) - (harmonic (k + 1) : ℚ) = ((k + 2 : ℕ) : ℚ)⁻¹ := by
    rw [harmonic_succ]; push_cast; ring
  have hc1 : PowerSeries.C ((harmonic k : ℚ) - (harmonic (k + 1) : ℚ)) =
      -PowerSeries.C (((k + 1 : ℕ) : ℚ)⁻¹) := by
    rw [← map_neg]; congr 1; linarith
  have hc2 : PowerSeries.C ((harmonic (k + 1) : ℚ) - (harmonic (k + 2) : ℚ)) =
      -PowerSeries.C (((k + 2 : ℕ) : ℚ)⁻¹) := by
    rw [← map_neg]; congr 1; linarith
  calc -PowerSeries.C (harmonic (k + 1) : ℚ) * xPS ^ (k + 1) +
        -PowerSeries.C (harmonic (k + 2) : ℚ) * xPS ^ (k + 2) +
        (PowerSeries.C (harmonic k : ℚ) * xPS ^ (k + 1) +
         PowerSeries.C (harmonic (k + 1) : ℚ) * xPS ^ (k + 2))
      = (PowerSeries.C (harmonic k : ℚ) - PowerSeries.C (harmonic (k + 1) : ℚ)) * xPS ^ (k + 1) +
        (PowerSeries.C (harmonic (k + 1) : ℚ) - PowerSeries.C (harmonic (k + 2) : ℚ)) * xPS ^ (k + 2) := by
          ring
    _ = PowerSeries.C ((harmonic k : ℚ) - (harmonic (k + 1) : ℚ)) * xPS ^ (k + 1) +
        PowerSeries.C ((harmonic (k + 1) : ℚ) - (harmonic (k + 2) : ℚ)) * xPS ^ (k + 2) := by
          rw [map_sub, map_sub]
    _ = _ := by rw [hc1, hc2]; ring

private lemma harmonic_eq_sum_Ico_rat (n : ℕ) :
    harmonic n = ∑ j ∈ Ico 1 (n + 1), ((j : ℚ))⁻¹ := by
  have h : Icc 1 n = Ico 1 (n + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [harmonic_eq_sum_Icc, h]

theorem coeff_m1valPS (k s : ℕ) :
    PowerSeries.coeff s (m1valPS k) = m1Coeff (binomP k) s := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [m1valPS, map_zero, m1Coeff, binomP, descPochhammer_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, C_1, mul_one, derivative_one, eval_zero, eval_one, mul_one, zero_sub]
      have hh : ∑ j ∈ Ico 1 (s + 1), (1 : ℚ) / (j : ℚ) = harmonic s := by
        rw [harmonic_eq_sum_Ico_rat]
        exact sum_congr rfl fun j _ => one_div _
      rw [hh]; ring
    | 1 =>
      have hb1 : (binomP 1 : ℚ[X]) = X := by simp [binomP]
      have hL : PowerSeries.coeff s (m1valPS 1) = (s : ℚ) + 1 := by
        have hm1 : m1valPS 1 = xPS ^ 2 := by
          simp [m1valPS, harmonic_zero, harmonic_succ]
        rw [hm1, coeff_xPS_pow 2 (by omega), show s + 2 - 1 = s + 1 by omega, Nat.choose_one_right]
        push_cast; ring
      rw [hL, m1Coeff, hb1, derivative_X, eval_one]
      simp_rw [eval_X]
      have hsum : ∑ j ∈ Ico 1 (s + 1), (-((s - j : ℕ) : ℚ)) / (j : ℚ) =
          -(s : ℚ) * harmonic s + (s : ℚ) := by
        have hpt : ∀ j ∈ Ico 1 (s + 1),
            (-((s - j : ℕ) : ℚ)) / (j : ℚ) = -(s : ℚ) * ((j : ℚ)⁻¹) + 1 := by
          intro j hj
          have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
          have hjs : j ≤ s := by have := (mem_Ico.mp hj).2; omega
          have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
          rw [Nat.cast_sub hjs]; field_simp [hjne]; ring
        rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← harmonic_eq_sum_Ico_rat]
      rw [hsum]; ring
    | k' + 2 =>
      induction s with
      | zero =>
        simp only [m1valPS, map_add, PowerSeries.coeff_C_mul,
          coeff_xPS_pow (k' + 2) (by omega), coeff_xPS_pow (k' + 3) (by omega),
          zero_add, Nat.choose_self, Nat.cast_one, mul_one]
        rw [m1Coeff]
        have hIco : Ico 1 (0 + 1) = ∅ := by decide
        simp only [Nat.cast_zero, neg_zero, harmonic_zero, zero_mul, sub_zero, hIco, sum_empty,
          add_zero, derivative_binomP_eval_zero (k' + 2) (by omega)]
        rw [harmonic_succ (k' + 1)]
        have hk2 : ((k' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast at hk2 ⊢
        rw [pow_succ (-1 : ℚ) (k' + 2), pow_succ (-1 : ℚ) (k' + 1)]
        field_simp [hk2]; ring
      | succ s ihs =>
        have hstep := congrArg (PowerSeries.coeff (s + 1)) (one_sub_X_mul_m1valPS_add k')
        rw [map_add, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, map_sub,
          neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          coeff_xPS_pow (k' + 1) (by omega), coeff_xPS_pow (k' + 2) (by omega)] at hstep
        have hL_step : PowerSeries.coeff (s + 1) (m1valPS (k' + 2)) -
            PowerSeries.coeff s (m1valPS (k' + 2)) + PowerSeries.coeff (s + 1) (m1valPS (k' + 1)) =
            -(((k' + 1 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (k' + 1) * ((s + 1 + (k' + 1) - 1).choose (k' + 1 - 1) : ℚ))) -
            ((k' + 2 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (k' + 2) * ((s + 1 + (k' + 2) - 1).choose (k' + 2 - 1) : ℚ)) :=
          hstep
        -- Simplify RHS of `hL_step` to `-(1/(s+1)) * binomP (k' + 2) (-s)`
        have hRHS_eq :
            -(((k' + 1 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (k' + 1) * ((s + 1 + (k' + 1) - 1).choose (k' + 1 - 1) : ℚ))) -
            ((k' + 2 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (k' + 2) * ((s + 1 + (k' + 2) - 1).choose (k' + 2 - 1) : ℚ)) =
            -(((s + 1 : ℕ) : ℚ)⁻¹) * (binomP (k' + 2) : ℚ[X]).eval (-(s : ℚ)) := by
          rw [binomP_eval_neg_nat]
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · simp only [↓reduceIte, mul_zero]
            have h1 : 0 + 1 + (k' + 1) - 1 = k' + 1 := by omega
            have h2 : k' + 1 - 1 = k' := by omega
            have h3 : 0 + 1 + (k' + 2) - 1 = k' + 2 := by omega
            have h4 : k' + 2 - 1 = k' + 1 := by omega
            rw [h1, h2, h3, h4, Nat.choose_succ_self_right, Nat.choose_succ_self_right]
            have hk1 : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hk2 : ((k' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
            rw [pow_succ (-1 : ℚ) (k' + 1)]
            field_simp [hk1, hk2]; ring
          · simp only [show s ≠ 0 by omega, ↓reduceIte]
            have h1 : s + 1 + (k' + 1) - 1 = s + k' + 1 := by omega
            have h2 : k' + 1 - 1 = k' := by omega
            have h3 : s + 1 + (k' + 2) - 1 = s + k' + 2 := by omega
            have h4 : k' + 2 - 1 = k' + 1 := by omega
            have h5 : s + (k' + 2) - 1 = s + k' + 1 := by omega
            rw [h1, h2, h3, h4, h5]
            have hc1 : (s + k' + 1).choose (k' + 1) * (k' + 1) = (s + k' + 1).choose k' * (s + 1) := by
              have h := Nat.choose_succ_right_eq (s + k' + 1) k'
              rwa [show s + k' + 1 - k' = s + 1 by omega] at h
            have hc2 : (s + k' + 2).choose (k' + 1) * (s + 1) = (s + k' + 1).choose (k' + 1) * (s + k' + 2) := by
              have hp : (s + k' + 2).choose (k' + 1) = (s + k' + 1).choose k' + (s + k' + 1).choose (k' + 1) :=
                Nat.choose_succ_succ (s + k' + 1) k'
              rw [hp, add_mul, ← hc1]; ring
            have hc3 : (s + k' + 1).choose (k' + 2) * (k' + 2) = (s + k' + 1).choose (k' + 1) * s := by
              have h := Nat.choose_succ_right_eq (s + k' + 1) (k' + 1)
              rwa [show s + k' + 1 - (k' + 1) = s by omega] at h
            have hc1Q : ((s + k' + 1).choose k' : ℚ) * ((s + 1 : ℕ) : ℚ) =
                ((s + k' + 1).choose (k' + 1) : ℚ) * ((k' + 1 : ℕ) : ℚ) := by exact_mod_cast hc1.symm
            have hc2Q : ((s + k' + 2).choose (k' + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) =
                ((s + k' + 1).choose (k' + 1) : ℚ) * ((s + k' + 2 : ℕ) : ℚ) := by exact_mod_cast hc2
            have hc3Q : ((s + k' + 1).choose (k' + 2) : ℚ) * ((k' + 2 : ℕ) : ℚ) =
                ((s + k' + 1).choose (k' + 1) : ℚ) * (s : ℚ) := by exact_mod_cast hc3
            have hk1 : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hk2 : ((k' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
            have hs1 : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hnum : (-1 : ℚ) ^ (k' + 1) *
                (-(((k' + 2 : ℕ) : ℚ) * (((s + k' + 1).choose k' : ℚ) * ((s + 1 : ℕ) : ℚ))) +
                  ((k' + 1 : ℕ) : ℚ) * (((s + k' + 2).choose (k' + 1) : ℚ) * ((s + 1 : ℕ) : ℚ))) =
                (-1 : ℚ) ^ (k' + 1) *
                  (((k' + 1 : ℕ) : ℚ) * (((s + k' + 1).choose (k' + 2) : ℚ) * ((k' + 2 : ℕ) : ℚ))) := by
              rw [hc1Q, hc2Q, hc3Q]; push_cast; ring
            rw [pow_succ (-1 : ℚ) (k' + 1)]
            have h1' : -(((k' + 1 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (k' + 1) * ((s + k' + 1).choose k' : ℚ))) -
                ((k' + 2 : ℕ) : ℚ)⁻¹ * (((-1 : ℚ) ^ (k' + 1) * -1) * ((s + k' + 2).choose (k' + 1) : ℚ)) =
                ((-1 : ℚ) ^ (k' + 1) *
                  (-(((k' + 2 : ℕ) : ℚ) * (((s + k' + 1).choose k' : ℚ) * ((s + 1 : ℕ) : ℚ))) +
                    ((k' + 1 : ℕ) : ℚ) * (((s + k' + 2).choose (k' + 1) : ℚ) * ((s + 1 : ℕ) : ℚ)))) /
                (((k' + 1 : ℕ) : ℚ) * ((k' + 2 : ℕ) : ℚ) * ((s + 1 : ℕ) : ℚ)) := by
              field_simp [hk1, hk2, hs1]; ring
            rw [h1', hnum]
            field_simp [hk1, hk2, hs1]
        -- Compute the matching recurrence for `m1Coeff`
        have hM_step : m1Coeff (binomP (k' + 2)) (s + 1) - m1Coeff (binomP (k' + 2)) s +
            m1Coeff (binomP (k' + 1)) (s + 1) =
            -(((s + 1 : ℕ) : ℚ)⁻¹) * (binomP (k' + 2) : ℚ[X]).eval (-(s : ℚ)) := by
          have hP_diff : ∀ t : ℕ,
              (binomP (k' + 2) : ℚ[X]).eval (-((t + 1 : ℕ) : ℚ)) -
                (binomP (k' + 2) : ℚ[X]).eval (-(t : ℚ)) =
              -(binomP (k' + 1) : ℚ[X]).eval (-((t + 1 : ℕ) : ℚ)) := fun t => by
            have h := congrArg (fun p : ℚ[X] => p.eval (-((t + 1 : ℕ) : ℚ)))
              (binomP_comp_add_one (k' + 1))
            simp only [eval_comp, eval_add, eval_X, eval_one] at h
            have ht : -((t + 1 : ℕ) : ℚ) + 1 = -(t : ℚ) := by push_cast; ring
            rw [ht] at h; linarith
          have hdP_diff : ∀ t : ℕ,
              (derivative (binomP (k' + 2) : ℚ[X])).eval (-((t + 1 : ℕ) : ℚ)) -
                (derivative (binomP (k' + 2) : ℚ[X])).eval (-(t : ℚ)) =
              -(derivative (binomP (k' + 1) : ℚ[X])).eval (-((t + 1 : ℕ) : ℚ)) := fun t => by
            have h := congrArg (fun p : ℚ[X] => p.eval (-((t + 1 : ℕ) : ℚ)))
              (derivative_binomP_comp_add_one (k' + 1))
            simp only [eval_comp, eval_add, eval_X, eval_one] at h
            have ht : -((t + 1 : ℕ) : ℚ) + 1 = -(t : ℚ) := by push_cast; ring
            rw [ht] at h; linarith
          have h0_k2 : (binomP (k' + 2) : ℚ[X]).eval 0 = 0 := by
            have := binomP_eval_neg_nat (k' + 2) 0; simpa using this
          have h0_k1 : (binomP (k' + 1) : ℚ[X]).eval 0 = 0 := by
            have := binomP_eval_neg_nat (k' + 1) 0; simpa using this
          have hsum_diff :
              (∑ j ∈ Ico 1 (s + 2), (binomP (k' + 2) : ℚ[X]).eval (-((s + 1 - j : ℕ) : ℚ)) / (j : ℚ)) -
              (∑ j ∈ Ico 1 (s + 1), (binomP (k' + 2) : ℚ[X]).eval (-((s - j : ℕ) : ℚ)) / (j : ℚ)) +
              (∑ j ∈ Ico 1 (s + 2), (binomP (k' + 1) : ℚ[X]).eval (-((s + 1 - j : ℕ) : ℚ)) / (j : ℚ)) = 0 := by
            rw [sum_Ico_succ_top (by omega : 1 ≤ s + 1), sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
            simp only [Nat.sub_self, Nat.cast_zero, neg_zero, h0_k2, h0_k1, zero_div, add_zero]
            rw [← sum_sub_distrib, ← sum_add_distrib]
            refine sum_eq_zero fun j hj => ?_
            have hjs : j ≤ s := by have := (mem_Ico.mp hj).2; omega
            have heq : s + 1 - j = (s - j) + 1 := by omega
            rw [heq, ← sub_div, hP_diff (s - j)]; ring
          unfold m1Coeff
          have hH : (harmonic (s + 1) : ℚ) = (harmonic s : ℚ) + ((s + 1 : ℕ) : ℚ)⁻¹ :=
            harmonic_succ s
          have h1 := hP_diff s
          have h2 := hdP_diff s
          linear_combination h2 - (harmonic (s + 1) : ℚ) * h1 +
            (binomP (k' + 2) : ℚ[X]).eval (-(s : ℚ)) * (by linarith [hH] :
              (harmonic s : ℚ) - (harmonic (s + 1) : ℚ) = -(((s + 1 : ℕ) : ℚ)⁻¹)) + hsum_diff
        have hih_prev := ih (k' + 1) (by omega) (s + 1)
        linarith [hL_step, hRHS_eq, hM_step, ihs, hih_prev]

theorem coeff_M0PS (Q : ℚ[X]) (s : ℕ) :
    PowerSeries.coeff s (M0PS Q) = -Q.eval (-(s : ℚ)) := by
  unfold M0PS
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul, coeff_m0valPS, mul_neg, sum_neg_distrib]
  congr 1
  conv_rhs => rw [eq_sum_newton_binomP Q]
  rw [eval_finsetSum]
  exact sum_congr rfl fun r _ => by rw [eval_mul, eval_C]

theorem coeff_M1PS (Q : ℚ[X]) (s : ℕ) :
    PowerSeries.coeff s (M1PS Q) = m1Coeff Q s := by
  unfold M1PS
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul, coeff_m1valPS]
  have hQ := eq_sum_newton_binomP Q
  have h1 : ∑ r ∈ range (Q.natDegree + 1), newton Q r * (derivative (binomP r : ℚ[X])).eval (-(s : ℚ)) =
      (derivative Q).eval (-(s : ℚ)) := by
    conv_rhs => rw [hQ, derivative_sum]
    rw [eval_finsetSum]
    exact sum_congr rfl fun r _ => by rw [derivative_C_mul, eval_mul, eval_C]
  have h2 : ∑ r ∈ range (Q.natDegree + 1), newton Q r * (harmonic s * (binomP r : ℚ[X]).eval (-(s : ℚ))) =
      harmonic s * Q.eval (-(s : ℚ)) := by
    conv_rhs => rw [hQ]
    rw [eval_finsetSum, mul_sum]
    exact sum_congr rfl fun r _ => by rw [eval_mul, eval_C]; ring
  have h3 : ∑ r ∈ range (Q.natDegree + 1), newton Q r *
      (∑ j ∈ Ico 1 (s + 1), (binomP r : ℚ[X]).eval (-((s - j : ℕ) : ℚ)) / (j : ℚ)) =
      ∑ j ∈ Ico 1 (s + 1), Q.eval (-((s - j : ℕ) : ℚ)) / (j : ℚ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_div_assoc', ← sum_div]
    congr 1
    conv_rhs => rw [hQ]
    rw [eval_finsetSum]
    exact sum_congr rfl fun r _ => by rw [eval_mul, eval_C]
  unfold m1Coeff
  simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [h1, h2, h3]

/-! ## Formal power series of `N_ℓ(Q; u)` and exact vanishing -/

/-- `α^ℓ * T(ℓ) = ∑_{n=1}^ℓ (c₁/n + c₂/n² + c₃ H_{n-1}/n) α^{ℓ - n}` in `ℚ[[α]]`. -/
noncomputable def aPowTsumPS (c₁ c₂ c₃ : ℤ) (ℓ : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Ico 1 (ℓ + 1),
    PowerSeries.C ((c₁ : ℚ) / (n : ℚ) + (c₂ : ℚ) / (n : ℚ) ^ 2 +
      (c₃ : ℚ) * (harmonic (n - 1) : ℚ) / (n : ℚ)) * PowerSeries.X ^ (ℓ - n)

/-- Formal power series at `α = 0` of `N_ℓ(Q; u)`. -/
noncomputable def NfunPS (c₁ c₂ c₃ : ℤ) (ℓ : ℕ) (Q : ℚ[X]) (u : ℤ) : PowerSeries ℚ :=
  PowerSeries.C (Q.eval (-(ℓ : ℚ)) * (u : ℚ)) * PowerSeries.X ^ ℓ
    - PowerSeries.C (Q.eval (-(ℓ : ℚ))) * aPowTsumPS c₁ c₂ c₃ ℓ
    + PowerSeries.C ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) * M0PS (dq ℓ Q)
    - PowerSeries.C (c₃ : ℚ) * M1PS (dq ℓ Q)
    - PowerSeries.C (c₂ : ℚ) * M0PS (derivative (dq ℓ Q))

theorem coeff_aPowTsumPS (c₁ c₂ c₃ : ℤ) {ℓ s : ℕ} (hs : s < ℓ) :
    PowerSeries.coeff s (aPowTsumPS c₁ c₂ c₃ ℓ) =
      (c₁ : ℚ) / ((ℓ - s : ℕ) : ℚ) + (c₂ : ℚ) / ((ℓ - s : ℕ) : ℚ) ^ 2 +
        (c₃ : ℚ) * (harmonic (ℓ - s - 1) : ℚ) / ((ℓ - s : ℕ) : ℚ) := by
  unfold aPowTsumPS
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [sum_eq_single (ℓ - s)]
  · simp [show ℓ - (ℓ - s) = s by omega]
  · intro n hn hne
    have h1 := (mem_Ico.mp hn).1
    have h2 := (mem_Ico.mp hn).2
    rw [ite_eq_right (by omega), mul_zero]
  · intro hmem; exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hmem

/-- Telescoping partial-fraction identity for the `c₃` cancellation. -/
theorem sum_partial_frac_harmonic {ℓ s : ℕ} (hs : s < ℓ) :
    ∑ j ∈ Ico 1 (s + 1), (1 : ℚ) / ((j : ℚ) * ((ℓ - s + j : ℕ) : ℚ)) =
      ((harmonic s : ℚ) - ((harmonic ℓ : ℚ) - (harmonic (ℓ - s) : ℚ))) / ((ℓ - s : ℕ) : ℚ) := by
  have hls : ((ℓ - s : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ℓ - s ≠ 0 by omega)
  have hpt : ∀ j ∈ Ico 1 (s + 1),
      (1 : ℚ) / ((j : ℚ) * ((ℓ - s + j : ℕ) : ℚ)) =
        ((1 : ℚ) / (j : ℚ) - (1 : ℚ) / ((ℓ - s + j : ℕ) : ℚ)) / ((ℓ - s : ℕ) : ℚ) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hlj0 : ((ℓ - s + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ℓ - s + j ≠ 0 by omega)
    push_cast
    field_simp [hls, hj0, hlj0]; ring
  rw [sum_congr rfl hpt, ← sum_div, sum_sub_distrib]
  congr 1
  have h1 : ∑ j ∈ Ico 1 (s + 1), (1 : ℚ) / (j : ℚ) = harmonic s := by
    rw [harmonic_eq_sum_Ico_rat]; exact sum_congr rfl fun j _ => one_div _
  have h2 : ∑ j ∈ Ico 1 (s + 1), (1 : ℚ) / ((ℓ - s + j : ℕ) : ℚ) =
      harmonic ℓ - harmonic (ℓ - s) := by
    have hH : ∀ n : ℕ, harmonic n = ∑ k ∈ Ico 1 (n + 1), (1 : ℚ) / (k : ℚ) := fun n => by
      rw [harmonic_eq_sum_Ico_rat]; exact sum_congr rfl fun j _ => (one_div _).symm
    rw [hH ℓ, hH (ℓ - s)]
    have hsplit := sum_Ico_consecutive (fun k => (1 : ℚ) / (k : ℚ))
      (show 1 ≤ ℓ - s + 1 by omega) (show ℓ - s + 1 ≤ ℓ + 1 by omega)
    have hshift : ∑ j ∈ Ico 1 (s + 1), (1 : ℚ) / ((ℓ - s + j : ℕ) : ℚ) =
        ∑ k ∈ Ico (ℓ - s + 1) (ℓ + 1), (1 : ℚ) / (k : ℚ) := by
      refine Finset.sum_bij (fun j _ => ℓ - s + j)
        (fun j hj => mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega, by have := (mem_Ico.mp hj).2; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - (ℓ - s), mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).1; omega,
          by have := (mem_Ico.mp hk).2; omega⟩, by have := (mem_Ico.mp hk).1; omega⟩)
        (fun _ _ => rfl)
    rw [hshift]; linarith
  rw [h1, h2]

theorem mul_dq_eq (ℓ : ℕ) (Q : ℚ[X]) :
    (X + C (ℓ : ℚ)) * dq ℓ Q = Q - C (Q.eval (-(ℓ : ℚ))) := by
  have hdvd : (X + C (ℓ : ℚ)) ∣ Q - C (Q.eval (-(ℓ : ℚ))) := by
    rw [show X + C (ℓ : ℚ) = X - C (-(ℓ : ℚ)) by simp [sub_neg_eq_add]]
    exact dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨R, hR⟩ := hdvd
  rw [dq, hR, mul_divByMonic_cancel_left R (monic_X_add_C (ℓ : ℚ))]

/-- Key algebraic vanishing theorem (Lemma 3.1):
if `Q` vanishes to order ≥ 2 at `0, -1, ..., -(r-1)` and to order ≥ 3 at `-ℓ` when `1 ≤ ℓ < r`,
then every `NfunPS c₁ c₂ c₃ ℓ Q u` has vanishing coefficients for all `s < r`. -/
theorem coeff_NfunPS_eq_zero (c₁ c₂ c₃ u : ℤ) {r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Q : ℚ[X])
    (hQ2 : ∀ s < r, Q.eval (-(s : ℚ)) = 0 ∧ (derivative Q).eval (-(s : ℚ)) = 0)
    (hQ3 : ℓ < r → (X + C (ℓ : ℚ)) ^ 3 ∣ Q) :
    ∀ s < r, PowerSeries.coeff s (NfunPS c₁ c₂ c₃ ℓ Q u) = 0 := by
  intro s hs
  have hmul : (X + C (ℓ : ℚ)) * dq ℓ Q = Q - C (Q.eval (-(ℓ : ℚ))) := mul_dq_eq ℓ Q
  have hderiv := congrArg derivative hmul
  rw [derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    derivative_sub, derivative_C, sub_zero] at hderiv
  by_cases hlt : ℓ < r
  · obtain ⟨R, hR⟩ := hQ3 hlt
    have hQℓ : Q.eval (-(ℓ : ℚ)) = 0 := by
      rw [hR, eval_mul, eval_pow, eval_add, eval_X, eval_C]; ring
    have hdq_eq : dq ℓ Q = (X + C (ℓ : ℚ)) ^ 2 * R := by
      have h1 : (X + C (ℓ : ℚ)) * dq ℓ Q = (X + C (ℓ : ℚ)) * ((X + C (ℓ : ℚ)) ^ 2 * R) := by
        rw [hmul, hQℓ, C_0, sub_zero, hR]; ring
      exact mul_left_cancel₀ (monic_X_add_C (ℓ : ℚ)).ne_zero h1
    have hq2 : ∀ m < r, (dq ℓ Q).eval (-(m : ℚ)) = 0 ∧ (derivative (dq ℓ Q)).eval (-(m : ℚ)) = 0 := by
      intro m hm
      by_cases hmℓ : m = ℓ
      · subst hmℓ
        rw [hdq_eq]
        constructor
        · simp
        · rw [derivative_mul, derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one]
          simp
      · have hne : (-(m : ℚ)) + (ℓ : ℚ) ≠ 0 := by
          intro h; apply hmℓ; exact_mod_cast (show (m : ℚ) = (ℓ : ℚ) by linarith)
        have he1 := congrArg (fun p : ℚ[X] => p.eval (-(m : ℚ))) hmul
        simp only [eval_mul, eval_add, eval_X, eval_C, eval_sub, hQℓ, (hQ2 m hm).1, sub_self] at he1
        have hqm : (dq ℓ Q).eval (-(m : ℚ)) = 0 := (mul_eq_zero.mp he1).resolve_left hne
        have he2 := congrArg (fun p : ℚ[X] => p.eval (-(m : ℚ))) hderiv
        simp only [eval_add, eval_mul, eval_X, eval_C, hqm, zero_add, (hQ2 m hm).2] at he2
        exact ⟨hqm, (mul_eq_zero.mp he2).resolve_left hne⟩
    unfold NfunPS
    rw [hQℓ, zero_mul, map_zero, zero_mul, zero_sub, zero_mul, neg_zero, zero_add,
      map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_M0PS, coeff_M1PS, coeff_M0PS, (hq2 s hs).1, (hq2 s hs).2]
    unfold m1Coeff
    rw [(hq2 s hs).1, (hq2 s hs).2]
    have hsum0 : ∑ j ∈ Ico 1 (s + 1), (dq ℓ Q).eval (-((s - j : ℕ) : ℚ)) / (j : ℚ) = 0 :=
      sum_eq_zero fun j _ => by rw [(hq2 (s - j) (by omega)).1, zero_div]
    rw [hsum0]; ring
  · have hsℓ : s < ℓ := by omega
    have hq_val : ∀ m < r, (dq ℓ Q).eval (-(m : ℚ)) = -Q.eval (-(ℓ : ℚ)) / ((ℓ - m : ℕ) : ℚ) := by
      intro m hm
      have hne : ((ℓ - m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ℓ - m ≠ 0 by omega)
      have he1 := congrArg (fun p : ℚ[X] => p.eval (-(m : ℚ))) hmul
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_sub, (hQ2 m hm).1, zero_sub] at he1
      have hdiff : -(m : ℚ) + (ℓ : ℚ) = ((ℓ - m : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hdiff] at he1
      exact (eq_div_iff hne).mpr (by linarith)
    have hdq_val : ∀ m < r,
        (derivative (dq ℓ Q)).eval (-(m : ℚ)) = Q.eval (-(ℓ : ℚ)) / ((ℓ - m : ℕ) : ℚ) ^ 2 := by
      intro m hm
      have hne : ((ℓ - m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ℓ - m ≠ 0 by omega)
      have he2 := congrArg (fun p : ℚ[X] => p.eval (-(m : ℚ))) hderiv
      simp only [eval_add, eval_mul, eval_X, eval_C, (hQ2 m hm).2, hq_val m hm] at he2
      have hdiff : -(m : ℚ) + (ℓ : ℚ) = ((ℓ - m : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hdiff] at he2
      field_simp [hne] at he2 ⊢
      linarith
    unfold NfunPS
    rw [map_sub, map_sub, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega : s ≠ ℓ), mul_zero,
      PowerSeries.coeff_C_mul, coeff_aPowTsumPS c₁ c₂ c₃ hsℓ,
      PowerSeries.coeff_C_mul, coeff_M0PS,
      PowerSeries.coeff_C_mul, coeff_M1PS,
      PowerSeries.coeff_C_mul, coeff_M0PS,
      hq_val s hs, hdq_val s hs]
    unfold m1Coeff
    rw [hq_val s hs, hdq_val s hs]
    have hsum_eq : ∑ j ∈ Ico 1 (s + 1), (dq ℓ Q).eval (-((s - j : ℕ) : ℚ)) / (j : ℚ) =
        -Q.eval (-(ℓ : ℚ)) *
          (((harmonic s : ℚ) - ((harmonic ℓ : ℚ) - (harmonic (ℓ - s) : ℚ))) / ((ℓ - s : ℕ) : ℚ)) := by
      rw [← sum_partial_frac_harmonic hsℓ, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjs : j ≤ s := by have := (mem_Ico.mp hj).2; omega
      rw [hq_val (s - j) (by omega), show ℓ - (s - j) = ℓ - s + j by omega]
      ring
    rw [hsum_eq]
    have hH_step : (harmonic (ℓ - s) : ℚ) = (harmonic (ℓ - s - 1) : ℚ) + ((ℓ - s : ℕ) : ℚ)⁻¹ := by
      have hpos : ℓ - s = (ℓ - s - 1) + 1 := by omega
      conv_lhs => rw [hpos, harmonic_succ]
      push_cast
      rw [show ((ℓ - s - 1 : ℕ) : ℚ) + 1 = ((ℓ - s : ℕ) : ℚ) by exact_mod_cast hpos.symm]
    have hls : ((ℓ - s : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ℓ - s ≠ 0 by omega)
    rw [hH_step]
    field_simp [hls]
    ring

/-! ## Cap-3 zero basis and determinant vanishing in `PowerSeries ℚ` -/

/-- The monic integer cap-3 zero polynomial `P_k(t) = ∏_{j < k} (t + ⌊(j+1)/3⌋)`. -/
noncomputable def cap3P (k : ℕ) : ℚ[X] :=
  ∏ j ∈ range k, (X + C (((j + 1) / 3 : ℕ) : ℚ))

theorem cap3P_monic (k : ℕ) : (cap3P k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem cap3P_natDegree (k : ℕ) : (cap3P k).natDegree = k := by
  rw [cap3P, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem cap3P_newton_diag (k : ℕ) : newton (cap3P k) k = (k.factorial : ℚ) := by
  have h := congrArg (fun p : ℚ[X] => p.coeff k) (eq_sum_newton_binomP (cap3P k))
  rw [cap3P_natDegree] at h
  have hlhs : (cap3P k).coeff k = 1 := by
    have := (cap3P_monic k).leadingCoeff
    rwa [leadingCoeff, cap3P_natDegree] at this
  rw [hlhs, coeff_finset_sum, sum_eq_single k] at h
  · rw [coeff_C_mul, binomP_leadingCoeff] at h
    have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hf] at h
    linarith
  · intro r hr hrk
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [binomP_natDegree]; have := mem_range.mp hr; omega),
      mul_zero]
  · intro hk; exact absurd (mem_range.mpr (by omega)) hk

theorem cap3P_dvd_sq_zero {k : ℕ} (hk : 1 ≤ (k + 1) / 3) : (X + C (0 : ℚ)) ^ 2 ∣ cap3P k := by
  have hk2 : 2 ≤ k := by omega
  have hsub : ({0, 1} : Finset ℕ) ⊆ range k := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> simp <;> omega
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun j => X + C (((j + 1) / 3 : ℕ) : ℚ)) hsub
  rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)] at hdvd
  simpa [sq, cap3P] using hdvd

theorem cap3P_dvd_cube {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlt : ℓ < (k + 1) / 3) :
    (X + C (ℓ : ℚ)) ^ 3 ∣ cap3P k := by
  have hsub : ({3 * ℓ - 1, 3 * ℓ, 3 * ℓ + 1} : Finset ℕ) ⊆ range k := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> (rw [mem_range]; omega)
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun j => X + C (((j + 1) / 3 : ℕ) : ℚ)) hsub
  have hne1 : 3 * ℓ - 1 ∉ ({3 * ℓ, 3 * ℓ + 1} : Finset ℕ) := by simp; omega
  have hne2 : (3 * ℓ : ℕ) ≠ 3 * ℓ + 1 := by omega
  rw [Finset.prod_insert hne1, Finset.prod_pair hne2] at hdvd
  have e1 : (3 * ℓ - 1 + 1) / 3 = ℓ := by omega
  have e2 : (3 * ℓ + 1) / 3 = ℓ := by omega
  have e3 : (3 * ℓ + 1 + 1) / 3 = ℓ := by omega
  rw [e1, e2, e3] at hdvd
  simpa [pow_succ, pow_zero, one_mul, mul_assoc, cap3P] using hdvd

theorem cap3P_vanish (k : ℕ) :
    ∀ s < (k + 1) / 3, (cap3P k).eval (-(s : ℚ)) = 0 ∧ (derivative (cap3P k)).eval (-(s : ℚ)) = 0 := by
  intro s hs
  have hdvd2 : (X + C (s : ℚ)) ^ 2 ∣ cap3P k := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · exact cap3P_dvd_sq_zero (by omega)
    · exact dvd_trans (pow_dvd_pow _ (by decide : 2 ≤ 3)) (cap3P_dvd_cube hspos hs)
  obtain ⟨R, hR⟩ := hdvd2
  rw [hR]
  constructor
  · simp
  · rw [derivative_mul, derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one]
    simp

/-- `𝒩_m^{(K)}(α; u)` as a matrix over `PowerSeries ℚ` evaluated on a general column basis `P`. -/
noncomputable def NmatPS (c₁ c₂ c₃ : ℤ) (m K : ℕ) (P : Fin m → ℚ[X]) (u : ℤ) :
    Matrix (Fin m) (Fin m) (PowerSeries ℚ) :=
  fun j k => ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
    PowerSeries.C ((-1 : ℚ) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : ℚ)) *
      NfunPS c₁ c₂ c₃ ℓ (P k) u

theorem NfunPS_linear_sum {ι : Type*} (s : Finset ι) (a : ι → ℚ) (P : ι → ℚ[X])
    (c₁ c₂ c₃ u : ℤ) (ℓ : ℕ) :
    NfunPS c₁ c₂ c₃ ℓ (∑ i ∈ s, C (a i) * P i) u =
      ∑ i ∈ s, PowerSeries.C (a i) * NfunPS c₁ c₂ c₃ ℓ (P i) u := by
  have hdq : dq ℓ (∑ i ∈ s, C (a i) * P i) = ∑ i ∈ s, C (a i) * dq ℓ (P i) := by
    have hmul : (X + C (ℓ : ℚ)) * (∑ i ∈ s, C (a i) * dq ℓ (P i)) =
        (∑ i ∈ s, C (a i) * P i) - C ((∑ i ∈ s, C (a i) * P i).eval (-(ℓ : ℚ))) := by
      rw [mul_sum, eval_finsetSum, map_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (X + C (ℓ : ℚ)) (C (a i)), mul_assoc, mul_dq_eq, eval_mul,
        eval_C, C_mul, mul_sub]
    exact mul_left_cancel₀ (monic_X_add_C (ℓ : ℚ)).ne_zero (by rw [mul_dq_eq, hmul])
  have hM0_sum : M0PS (∑ i ∈ s, C (a i) * dq ℓ (P i)) =
      ∑ i ∈ s, PowerSeries.C (a i) * M0PS (dq ℓ (P i)) := by
    ext n
    rw [coeff_M0PS, map_sum, eval_finsetSum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_C_mul, coeff_M0PS, eval_mul, eval_C]; ring
  have hM0d_sum : M0PS (derivative (∑ i ∈ s, C (a i) * dq ℓ (P i))) =
      ∑ i ∈ s, PowerSeries.C (a i) * M0PS (derivative (dq ℓ (P i))) := by
    ext n
    rw [coeff_M0PS, map_sum, map_sum, eval_finsetSum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_C_mul, coeff_M0PS, derivative_C_mul, eval_mul, eval_C]; ring
  have hM1_sum : M1PS (∑ i ∈ s, C (a i) * dq ℓ (P i)) =
      ∑ i ∈ s, PowerSeries.C (a i) * M1PS (dq ℓ (P i)) := by
    ext n
    rw [coeff_M1PS, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, coeff_M1PS]
    unfold m1Coeff
    rw [derivative_sum, eval_finsetSum, eval_finsetSum, mul_sum]
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, derivative_C_mul, eval_mul, eval_C]
    congr 1
    · congr 1
      refine sum_congr rfl fun i _ => by ring
    · simp_rw [eval_finsetSum, sum_div, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [eval_mul, eval_C]; ring
  unfold NfunPS
  rw [hdq, hM0_sum, hM0d_sum, hM1_sum, eval_finsetSum, sum_mul, map_sum, map_sum,
    sum_mul, sum_mul, mul_sum, mul_sum, mul_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, map_mul, map_mul, map_mul]
  ring

/-- `X ^ V2 m ∣ det (NmatPS c₁ c₂ c₃ m K (fun k => binomP k) u)` in `PowerSeries ℚ`. -/
theorem X_pow_V2_dvd_det_NmatPS (c₁ c₂ c₃ : ℤ) (m K : ℕ) (u : ℤ) :
    PowerSeries.X ^ V2 m ∣ (NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u).det := by
  have hcol_dvd : ∀ j k : Fin m,
      PowerSeries.X ^ (((k : ℕ) + 1) / 3) ∣ NmatPS c₁ c₂ c₃ m K (fun k => cap3P (k : ℕ)) u j k := by
    intro j k
    rw [PowerSeries.X_pow_dvd_iff]
    intro s hs
    unfold NmatPS
    rw [map_sum]
    refine sum_eq_zero fun ℓ hℓ => ?_
    rw [PowerSeries.coeff_C_mul,
      coeff_NfunPS_eq_zero c₁ c₂ c₃ u (mem_Ico.mp hℓ).1 (cap3P (k : ℕ))
        (cap3P_vanish (k : ℕ)) (fun hlt => cap3P_dvd_cube (mem_Ico.mp hℓ).1 hlt) s hs,
      mul_zero]
  have hdet_cap3 : PowerSeries.X ^ V2 m ∣ (NmatPS c₁ c₂ c₃ m K (fun k => cap3P (k : ℕ)) u).det := by
    choose Q hQ using hcol_dvd
    have hfac : NmatPS c₁ c₂ c₃ m K (fun k => cap3P (k : ℕ)) u =
        Matrix.of Q * Matrix.diagonal (fun k : Fin m => PowerSeries.X ^ (((k : ℕ) + 1) / 3)) := by
      ext j k
      simp only [Matrix.mul_diagonal, Matrix.of_apply, hQ j k, mul_comm]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun k => (k + 1) / 3) m]
    exact dvd_mul_left _ _
  let U : Matrix (Fin m) (Fin m) (PowerSeries ℚ) :=
    fun r k => PowerSeries.C (newton (cap3P (k : ℕ)) (r : ℕ))
  have hchange : NmatPS c₁ c₂ c₃ m K (fun k => cap3P (k : ℕ)) u =
      NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u * U := by
    refine Matrix.ext fun j k => ?_
    have hP : cap3P (k : ℕ) = ∑ r : Fin m, C (newton (cap3P (k : ℕ)) (r : ℕ)) * binomP (r : ℕ) := by
      have h1 := eq_sum_newton_binomP (cap3P (k : ℕ))
      rw [cap3P_natDegree] at h1
      rw [Fin.sum_univ_eq_sum_range (fun r => C (newton (cap3P (k : ℕ)) r) * binomP r) m]
      conv_lhs => rw [h1]
      refine sum_subset (fun r hr => mem_range.mpr (by have := mem_range.mp hr; have := k.2; omega))
        fun r _ hr => ?_
      rw [newton_eq_zero (by rw [cap3P_natDegree]; simp only [mem_range, not_lt] at hr; omega), C_0, zero_mul]
    have hstep : NmatPS c₁ c₂ c₃ m K (fun k => cap3P (k : ℕ)) u j k =
        ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
          ∑ r : Fin m,
            PowerSeries.C ((-1 : ℚ) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : ℚ)) *
              (PowerSeries.C (newton (cap3P (k : ℕ)) (r : ℕ)) * NfunPS c₁ c₂ c₃ ℓ (binomP (r : ℕ)) u) := by
      unfold NmatPS
      refine sum_congr rfl fun ℓ _ => ?_
      dsimp only
      conv_lhs => rw [hP, NfunPS_linear_sum, mul_sum]
    rw [hstep, Finset.sum_comm, Matrix.mul_apply]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [U, NmatPS]
    rw [sum_mul]
    refine sum_congr rfl fun ℓ _ => by ring
  have hU_tri : U.BlockTriangular id := by
    intro r k hlt
    change (k : ℕ) < (r : ℕ) at hlt
    simp only [U, newton_eq_zero (by rw [cap3P_natDegree]; exact hlt), map_zero]
  have hU_det : U.det = PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ))) := by
    rw [Matrix.det_of_upperTriangular hU_tri, map_prod]
    refine prod_congr rfl fun k _ => by simp only [U, cap3P_newton_diag]
  have hfac_ne : (∏ k : Fin m, (((k : ℕ).factorial : ℚ))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by exact_mod_cast Nat.factorial_ne_zero (k : ℕ)
  rw [hchange, Matrix.det_mul, hU_det] at hdet_cap3
  obtain ⟨W, hW⟩ := hdet_cap3
  refine ⟨PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ * W, ?_⟩
  have h1 := congrArg (fun f => PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ * f) hW
  have h2 : PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ *
      PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ))) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hfac_ne, map_one]
  calc (NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u).det
      = (PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ *
          PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))) *
          (NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u).det := by rw [h2, one_mul]
    _ = PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ *
          ((NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u).det *
            PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))) := by ring
    _ = PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ * (PowerSeries.X ^ V2 m * W) := h1
    _ = PowerSeries.X ^ V2 m * (PowerSeries.C (∏ k : Fin m, (((k : ℕ).factorial : ℚ)))⁻¹ * W) := by ring

/-! ## Polynomial clearing matrix `PmatPoly` and 2-adic valuation bound -/

/-- `α^ℓ * T(ℓ)` as a polynomial in `ℚ[X]`. -/
noncomputable def aPowTsumPoly (c₁ c₂ c₃ : ℤ) (ℓ : ℕ) : ℚ[X] :=
  ∑ n ∈ Ico 1 (ℓ + 1),
    C ((c₁ : ℚ) / (n : ℚ) + (c₂ : ℚ) / (n : ℚ) ^ 2 +
      (c₃ : ℚ) * (harmonic (n - 1) : ℚ) / (n : ℚ)) * X ^ (ℓ - n)

/-- `(X - 1)^k * m0val (X - 1)⁻¹ r` as a polynomial in `ℚ[X]` (valid for `r < k`). -/
noncomputable def m0valPoly (k : ℕ) : ℕ → ℚ[X]
  | 0 => (X - 1) ^ (k - 1)
  | r + 1 => (X - 1) ^ (k - (r + 1)) + (X - 1) ^ (k - (r + 2))

/-- `(X - 1)^k * m1val (X - 1)⁻¹ r` as a polynomial in `ℚ[X]` (valid for `r < k`). -/
noncomputable def m1valPoly (k : ℕ) : ℕ → ℚ[X]
  | 0 => 0
  | r + 1 =>
    C (harmonic r : ℚ) * (X - 1) ^ (k - (r + 1)) +
      C (harmonic (r + 1) : ℚ) * (X - 1) ^ (k - (r + 2))

/-- `(X - 1)^k * N_ℓ(binomP k; u)` as a polynomial in `ℚ[X]`. -/
noncomputable def NclosedPoly (c₁ c₂ c₃ u : ℤ) (ℓ k : ℕ) : ℚ[X] :=
  (X - 1) ^ k * (C ((Zeta3.gbinom (-(ℓ : ℤ)) k : ℚ) * (u : ℚ)) * X ^ ℓ -
      C (Zeta3.gbinom (-(ℓ : ℤ)) k : ℚ) * aPowTsumPoly c₁ c₂ c₃ ℓ)
    + C ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) *
        ∑ r ∈ range k, C (qc ℓ k r) * m0valPoly k r
    - C (c₃ : ℚ) * ∑ r ∈ range k, C (qc ℓ k r) * m1valPoly k r
    - C (c₂ : ℚ) * ∑ r ∈ range k, C (qc ℓ k r) *
        ∑ j ∈ range r, C (dcoef r j) * m0valPoly k j

/-- `𝒩_m^{(K)}(X; u)` with column `k` scaled by `(X - 1)^k`, as a matrix over `ℚ[X]`. -/
noncomputable def PmatPoly (c₁ c₂ c₃ : ℤ) (m K : ℕ) (u : ℤ) : Matrix (Fin m) (Fin m) ℚ[X] :=
  fun j k => ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
    C ((-1 : ℚ) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : ℚ)) *
      NclosedPoly c₁ c₂ c₃ u ℓ (k : ℕ)

private lemma toPS_X_sub_one_pow (n : ℕ) :
    toPS ((X - 1 : ℚ[X]) ^ n) = (PowerSeries.X - 1) ^ n := by
  simp only [map_pow, map_sub, map_one, toPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

theorem toPS_m0valPoly {k r : ℕ} (hr : r < k) :
    toPS (m0valPoly k r) = (PowerSeries.X - 1) ^ k * m0valPS r := by
  have h1 : ∀ a : ℕ, a ≤ k → toPS ((X - 1 : ℚ[X]) ^ (k - a)) =
      (PowerSeries.X - 1) ^ k * xPS ^ a := fun a ha => by
    rw [toPS_X_sub_one_pow]
    have hpow : (PowerSeries.X - 1 : PowerSeries ℚ) ^ k =
        (PowerSeries.X - 1) ^ (k - a) * (PowerSeries.X - 1) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    rw [hpow, mul_assoc, ← mul_pow, X_sub_one_mul_xPS, one_pow, mul_one]
  cases r with
  | zero =>
    simp only [m0valPoly, m0valPS]
    simpa [pow_one] using h1 1 (by omega)
  | succ r =>
    simp only [m0valPoly, m0valPS, map_add, mul_add]
    rw [h1 (r + 1) (by omega), h1 (r + 2) (by omega)]

theorem toPS_m1valPoly {k r : ℕ} (hr : r < k) :
    toPS (m1valPoly k r) = (PowerSeries.X - 1) ^ k * m1valPS r := by
  have h1 : ∀ a : ℕ, a ≤ k → toPS ((X - 1 : ℚ[X]) ^ (k - a)) =
      (PowerSeries.X - 1) ^ k * xPS ^ a := fun a ha => by
    rw [toPS_X_sub_one_pow]
    have hpow : (PowerSeries.X - 1 : PowerSeries ℚ) ^ k =
        (PowerSeries.X - 1) ^ (k - a) * (PowerSeries.X - 1) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    rw [hpow, mul_assoc, ← mul_pow, X_sub_one_mul_xPS, one_pow, mul_one]
  cases r with
  | zero =>
    simp [m1valPoly, m1valPS]
  | succ r =>
    simp only [m1valPoly, m1valPS, map_add, map_mul, toPS_C, mul_add]
    rw [h1 (r + 1) (by omega), h1 (r + 2) (by omega)]
    ring

theorem M0PS_binom {ι : Type*} (s : Finset ι) (a : ι → ℚ) (e : ι → ℕ) :
    M0PS (∑ i ∈ s, C (a i) * binomP (e i)) = ∑ i ∈ s, PowerSeries.C (a i) * m0valPS (e i) := by
  ext n
  rw [coeff_M0PS, map_sum, eval_finsetSum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_m0valPS, eval_mul, eval_C]; ring

theorem M1PS_binom {ι : Type*} (s : Finset ι) (a : ι → ℚ) (e : ι → ℕ) :
    M1PS (∑ i ∈ s, C (a i) * binomP (e i)) = ∑ i ∈ s, PowerSeries.C (a i) * m1valPS (e i) := by
  ext n
  rw [coeff_M1PS, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, coeff_m1valPS]
  unfold m1Coeff
  rw [derivative_sum, eval_finsetSum, eval_finsetSum, mul_sum]
  simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, derivative_C_mul, eval_mul, eval_C]
  congr 1
  · congr 1
    refine sum_congr rfl fun i _ => by ring
  · simp_rw [eval_finsetSum, sum_div, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [eval_mul, eval_C]; ring

theorem toPS_NclosedPoly (c₁ c₂ c₃ u : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    toPS (NclosedPoly c₁ c₂ c₃ u ℓ k) =
      (PowerSeries.X - 1) ^ k * NfunPS c₁ c₂ c₃ ℓ (binomP k) u := by
  have hT : toPS (aPowTsumPoly c₁ c₂ c₃ ℓ) = aPowTsumPS c₁ c₂ c₃ ℓ := by
    unfold aPowTsumPoly aPowTsumPS
    rw [map_sum]
    refine sum_congr rfl fun n _ => by rw [map_mul, toPS_C, toPS_X_pow]
  have hM0 : M0PS (dq ℓ (binomP k : ℚ[X])) = ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) * m0valPS r := by
    rw [dq_binomP ℓ k hℓ, M0PS_binom]
  have hM1 : M1PS (dq ℓ (binomP k : ℚ[X])) = ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) * m1valPS r := by
    rw [dq_binomP ℓ k hℓ, M1PS_binom]
  have hM0d : M0PS (derivative (dq ℓ (binomP k : ℚ[X]))) =
      ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) * ∑ j ∈ range r, PowerSeries.C (dcoef r j) * m0valPS j := by
    have e : derivative (dq ℓ (binomP k : ℚ[X])) =
        ∑ rj ∈ (range k).sigma (fun r => range r), C (qc ℓ k rj.1 * dcoef rj.1 rj.2) * binomP rj.2 := by
      rw [dq_binomP ℓ k hℓ, derivative_sum, sum_sigma]
      refine sum_congr rfl fun r _ => ?_
      rw [derivative_C_mul, derivative_binomP, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [C_mul, mul_assoc]
    rw [e, M0PS_binom, sum_sigma]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
  have s1 : toPS (∑ r ∈ range k, C (qc ℓ k r) * m0valPoly k r) =
      (PowerSeries.X - 1) ^ k * ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) * m0valPS r := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r hr => by rw [map_mul, toPS_C, toPS_m0valPoly (mem_range.mp hr)]; ring
  have s2 : toPS (∑ r ∈ range k, C (qc ℓ k r) * m1valPoly k r) =
      (PowerSeries.X - 1) ^ k * ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) * m1valPS r := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r hr => by rw [map_mul, toPS_C, toPS_m1valPoly (mem_range.mp hr)]; ring
  have s3 : toPS (∑ r ∈ range k, C (qc ℓ k r) * ∑ j ∈ range r, C (dcoef r j) * m0valPoly k j) =
      (PowerSeries.X - 1) ^ k * ∑ r ∈ range k, PowerSeries.C (qc ℓ k r) *
        ∑ j ∈ range r, PowerSeries.C (dcoef r j) * m0valPS j := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [map_mul, toPS_C, map_sum]
    have hinner : ∑ j ∈ range r, toPS (C (dcoef r j) * m0valPoly k j) =
        (PowerSeries.X - 1) ^ k * ∑ j ∈ range r, PowerSeries.C (dcoef r j) * m0valPS j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => by
        rw [map_mul, toPS_C, toPS_m0valPoly (lt_trans (mem_range.mp hj) (mem_range.mp hr))]; ring
    rw [hinner]; ring
  unfold NclosedPoly NfunPS
  rw [binomP_eval_negl, hM0, hM1, hM0d]
  simp only [map_sub, map_add, map_mul, toPS_X_sub_one_pow, toPS_C, toPS_X_pow, hT, s1, s2, s3]
  ring

theorem PmatPoly_det_coeff_eq_zero (c₁ c₂ c₃ : ℤ) (m K : ℕ) (u : ℤ) :
    ∀ s < V2 m, (PmatPoly c₁ c₂ c₃ m K u).det.coeff s = 0 := by
  have hmap : toPS (PmatPoly c₁ c₂ c₃ m K u).det =
      (NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u).det *
        ∏ k : Fin m, (PowerSeries.X - 1) ^ (k : ℕ) := by
    have hmat : toPS.mapMatrix (PmatPoly c₁ c₂ c₃ m K u) =
        NmatPS c₁ c₂ c₃ m K (fun k => binomP (k : ℕ)) u *
          Matrix.diagonal (fun k : Fin m => (PowerSeries.X - 1) ^ (k : ℕ)) := by
      ext j k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_diagonal, PmatPoly, NmatPS,
        map_sum, map_mul, toPS_C, sum_mul]
      refine sum_congr rfl fun ℓ hℓ => ?_
      rw [toPS_NclosedPoly c₁ c₂ c₃ u (mem_Ico.mp hℓ).1 (k : ℕ)]; ring
    have hdet := congrArg Matrix.det hmat
    rw [← RingHom.map_det, Matrix.det_mul, Matrix.det_diagonal] at hdet
    exact hdet
  have hdvd : PowerSeries.X ^ V2 m ∣ toPS (PmatPoly c₁ c₂ c₃ m K u).det := by
    rw [hmap]
    exact dvd_mul_of_dvd_left (X_pow_V2_dvd_det_NmatPS c₁ c₂ c₃ m K u) _
  intro s hs
  rw [← coeff_toPS]
  exact PowerSeries.X_pow_dvd_iff.mp hdvd s hs

theorem eval_two_PmatPoly_det (c₁ c₂ c₃ : ℤ) (m K : ℕ) (u : ℤ) :
    (PmatPoly c₁ c₂ c₃ m K u).det.eval (2 : ℚ) = (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det := by
  have hmat : (Polynomial.evalRingHom (2 : ℚ)).mapMatrix (PmatPoly c₁ c₂ c₃ m K u) =
      Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ) := by
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, PmatPoly, Nmat,
      eval_finsetSum, eval_mul, eval_C]
    refine sum_congr rfl fun ℓ hℓ => ?_
    congr 1
    rw [Nfun_closed (2 : ℚ) (c₁ : ℚ) (c₂ : ℚ) (c₃ : ℚ) (u : ℚ) (mem_Ico.mp hℓ).1 (k : ℕ)]
    unfold NclosedPoly Nclosed
    have h21 : ((2 : ℚ) - 1) = 1 := by norm_num
    have hm0 : ∀ r : ℕ, (m0valPoly (k : ℕ) r).eval (2 : ℚ) = m0val ((2 : ℚ) - 1)⁻¹ r := by
      intro r; cases r <;> simp [m0valPoly, m0val, h21]
    have hm1 : ∀ r : ℕ, (m1valPoly (k : ℕ) r).eval (2 : ℚ) = m1val ((2 : ℚ) - 1)⁻¹ r := by
      intro r; cases r <;> simp [m1valPoly, m1val, h21]
    have hT : (aPowTsumPoly c₁ c₂ c₃ ℓ).eval (2 : ℚ) = (2 : ℚ) ^ ℓ * Tsum (2 : ℚ) c₁ c₂ c₃ ℓ := by
      unfold aPowTsumPoly Tsum
      rw [eval_finsetSum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hnℓ : n ≤ ℓ := by have := (mem_Ico.mp hn).2; omega
      simp only [eval_mul, eval_C, eval_pow, eval_X, Rat.cast_id]
      have hpow : (2 : ℚ) ^ ℓ * ((2 : ℚ) ^ n)⁻¹ = (2 : ℚ) ^ (ℓ - n) := by
        have h1 : (2 : ℚ) ^ ℓ = (2 : ℚ) ^ (ℓ - n) * (2 : ℚ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hnℓ]
        rw [h1, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rw [← mul_assoc, mul_comm ((2 : ℚ) ^ ℓ) _, mul_assoc, hpow]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C, eval_finsetSum,
      h21, one_pow, one_mul, hT, hm0, hm1, Rat.cast_id]
    ring
  rw [← coe_evalRingHom, RingHom.map_det, hmat]

/-! ## `2`-integrality of the coefficients of `2^{2 m ⌊log₂ K⌋} PmatPoly.det` -/

private lemma coeff_V_mul {q : ℕ} [Fact q.Prime] {a b : ℕ} {P Q : ℚ[X]}
    (hP : ∀ i, Zeta3.V q a (P.coeff i)) (hQ : ∀ i, Zeta3.V q b (Q.coeff i)) :
    ∀ i, Zeta3.V q (a + b) ((P * Q).coeff i) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Zeta3.V_sum _ _ fun x _ => Zeta3.V_mul (hP x.1) (hQ x.2)

private lemma coeff_V_pow_X_sub_one {q : ℕ} [Fact q.Prime] (n i : ℕ) :
    Zeta3.V q 0 (((X - 1 : ℚ[X]) ^ n).coeff i) := by
  have h0 : ((X - 1 : ℚ[X]) ^ n).coeff i ∈ Zeta3.pIntRing q := by
    have heq : (X - 1 : ℚ[X]) ^ n = Polynomial.map (Int.castRingHom ℚ) ((X - 1 : ℤ[X]) ^ n) := by
      simp
    rw [heq, coeff_map]
    exact intCast_mem (Zeta3.pIntRing q) _
  exact Zeta3.V_of_mem h0 0

private lemma coeff_V_C_mul {q : ℕ} [Fact q.Prime] {a b : ℕ} {c : ℚ} {P : ℚ[X]}
    (hc : Zeta3.V q a c) (hP : ∀ i, Zeta3.V q b (P.coeff i)) :
    ∀ i, Zeta3.V q (a + b) ((C c * P).coeff i) := fun i => by
  rw [coeff_C_mul]; exact Zeta3.V_mul hc (hP i)

private lemma V_qc_small {q : ℕ} [Fact q.Prime] {L : ℕ} (ℓ k r : ℕ) (hk : k < q ^ (L + 1)) :
    Zeta3.V q L (qc ℓ k r : ℚ) := by
  unfold qc
  refine Zeta3.V_sum _ _ fun u hu => ?_
  have huk : u < k := (mem_Ico.mp hu).2
  have h1 : (Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) / ((u : ℚ) + 1) *
      (((ℓ - 1).choose (u - r) : ℕ) : ℚ) =
      ((Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) * (((ℓ - 1).choose (u - r) : ℕ) : ℚ)) *
        (((u + 1 : ℕ) : ℚ))⁻¹ := by push_cast; ring
  rw [h1]
  exact Zeta3.V_mem_mul (mul_mem (intCast_mem (Zeta3.pIntRing q) _) (natCast_mem (Zeta3.pIntRing q) _))
    (Zeta3.V_inv_succ L (by omega))

private lemma V_dcoef_small {q : ℕ} [Fact q.Prime] {L : ℕ} {r j : ℕ} (hj : j < r) (hr : r < q ^ (L + 1)) :
    Zeta3.V q L (dcoef r j : ℚ) := by
  unfold dcoef
  rw [div_eq_mul_inv]
  exact Zeta3.V_mem_mul (Zeta3.neg_one_pow_mem _) (Zeta3.V_inv_nat L (by omega) (by omega))

private lemma V_harmonic_small {q : ℕ} [Fact q.Prime] {L n : ℕ} (hn : n < q ^ (L + 1)) :
    Zeta3.V q L (harmonic n : ℚ) := by
  rw [harmonic_eq_sum_Icc]
  refine Zeta3.V_sum _ _ fun i hi => ?_
  simp only [mem_Icc] at hi
  exact Zeta3.V_inv_nat L (by omega) (by omega)

theorem coeff_V_PmatPoly (c₁ c₂ c₃ : ℤ) {m K : ℕ} (hmK : m ≤ K) (u : ℤ) (j k : Fin m) :
    ∀ i, Zeta3.V 2 (2 * Nat.log 2 K) ((PmatPoly c₁ c₂ c₃ m K u j k).coeff i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set L : ℕ := Nat.log 2 K
  have hKL : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hN : ∀ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2), ∀ i,
      Zeta3.V 2 (2 * L) ((NclosedPoly c₁ c₂ c₃ u ℓ (k : ℕ)).coeff i) := by
    intro ℓ hℓ i
    have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
    have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
    unfold NclosedPoly
    have hT1 : ∀ t, Zeta3.V 2 (2 * L)
        (((X - 1 : ℚ[X]) ^ (k : ℕ) * (C ((Zeta3.gbinom (-(ℓ : ℤ)) (k : ℕ) : ℚ) * (u : ℚ)) * X ^ ℓ -
          C (Zeta3.gbinom (-(ℓ : ℤ)) (k : ℕ) : ℚ) * aPowTsumPoly c₁ c₂ c₃ ℓ)).coeff t) := by
      have hinner : ∀ t, Zeta3.V 2 (2 * L)
          ((C ((Zeta3.gbinom (-(ℓ : ℤ)) (k : ℕ) : ℚ) * (u : ℚ)) * X ^ ℓ -
            C (Zeta3.gbinom (-(ℓ : ℤ)) (k : ℕ) : ℚ) * aPowTsumPoly c₁ c₂ c₃ ℓ).coeff t) := by
        intro t
        rw [coeff_sub]
        refine Zeta3.V_sub ?_ ?_
        · rw [coeff_C_mul, coeff_X_pow]
          split_ifs
          · rw [mul_one]
            exact Zeta3.V_of_mem (mul_mem (intCast_mem (Zeta3.pIntRing 2) _) (intCast_mem (Zeta3.pIntRing 2) _)) _
          · rw [mul_zero]; exact Zeta3.V_zero
        · rw [coeff_C_mul]
          refine Zeta3.V_int_mul _ ?_
          unfold aPowTsumPoly
          rw [coeff_finset_sum]
          refine Zeta3.V_sum _ _ fun n hn => ?_
          have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
          have hnℓ : n ≤ ℓ := by have := (mem_Ico.mp hn).2; omega
          rw [coeff_C_mul, coeff_X_pow]
          split_ifs
          · rw [mul_one]
            have h1 : Zeta3.V 2 (2 * L) ((c₁ : ℚ) / (n : ℚ)) := by
              rw [div_eq_mul_inv]
              exact Zeta3.V_int_mul c₁ (Zeta3.V_mono (Zeta3.V_inv_nat L (by omega) (by omega)) (by omega))
            have h2 : Zeta3.V 2 (2 * L) ((c₂ : ℚ) / (n : ℚ) ^ 2) := by
              rw [div_eq_mul_inv, ← inv_pow, sq]
              have hv := Zeta3.V_mul (Zeta3.V_inv_nat (q := 2) L (n := n) (by omega) (by omega))
                (Zeta3.V_inv_nat (q := 2) L (n := n) (by omega) (by omega))
              rw [show L + L = 2 * L by omega] at hv
              exact Zeta3.V_int_mul c₂ hv
            have h3 : Zeta3.V 2 (2 * L) ((c₃ : ℚ) * (harmonic (n - 1) : ℚ) / (n : ℚ)) := by
              rw [mul_div_assoc, div_eq_mul_inv]
              have hv := Zeta3.V_mul (V_harmonic_small (q := 2) (L := L) (n := n - 1) (by omega))
                (Zeta3.V_inv_nat (q := 2) L (n := n) (by omega) (by omega))
              rw [show L + L = 2 * L by omega] at hv
              exact Zeta3.V_int_mul c₃ hv
            exact Zeta3.V_add (Zeta3.V_add h1 h2) h3
          · rw [mul_zero]; exact Zeta3.V_zero
      intro t
      simpa using coeff_V_mul (coeff_V_pow_X_sub_one (q := 2) (k : ℕ)) hinner t
    have hm0V : ∀ r t, Zeta3.V 2 0 ((m0valPoly (k : ℕ) r).coeff t) := fun r t => by
      cases r with
      | zero => exact coeff_V_pow_X_sub_one _ _
      | succ r =>
        simp only [m0valPoly, coeff_add]
        exact Zeta3.V_add (coeff_V_pow_X_sub_one _ _) (coeff_V_pow_X_sub_one _ _)
    have hT2 : Zeta3.V 2 (2 * L)
        ((C ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) *
          ∑ r ∈ range (k : ℕ), C (qc ℓ (k : ℕ) r) * m0valPoly (k : ℕ) r).coeff i) := by
      have hc : Zeta3.V 2 L ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) :=
        Zeta3.V_add (Zeta3.V_of_mem (intCast_mem (Zeta3.pIntRing 2) c₁) L)
          (Zeta3.V_int_mul c₃ (V_harmonic_small (by omega)))
      have hs : ∀ t, Zeta3.V 2 L ((∑ r ∈ range (k : ℕ), C (qc ℓ (k : ℕ) r) * m0valPoly (k : ℕ) r).coeff t) := fun t => by
        rw [coeff_finset_sum]
        refine Zeta3.V_sum _ _ fun r _ => ?_
        simpa using coeff_V_C_mul (V_qc_small (q := 2) ℓ (k : ℕ) r (by omega)) (hm0V r) t
      have := coeff_V_C_mul hc hs i
      rwa [show L + L = 2 * L by omega] at this
    have hm1V : ∀ r < (k : ℕ), ∀ t, Zeta3.V 2 L ((m1valPoly (k : ℕ) r).coeff t) := fun r hr t => by
      cases r with
      | zero => simp [m1valPoly]; exact Zeta3.V_zero
      | succ r =>
        simp only [m1valPoly, coeff_add]
        have ha : Zeta3.V 2 L ((C (harmonic r : ℚ) * (X - 1 : ℚ[X]) ^ ((k : ℕ) - (r + 1))).coeff t) := by
          have := coeff_V_C_mul (V_harmonic_small (q := 2) (L := L) (n := r) (by omega))
            (coeff_V_pow_X_sub_one (q := 2) ((k : ℕ) - (r + 1))) t
          rwa [add_zero] at this
        have hb : Zeta3.V 2 L ((C (harmonic (r + 1) : ℚ) * (X - 1 : ℚ[X]) ^ ((k : ℕ) - (r + 2))).coeff t) := by
          have := coeff_V_C_mul (V_harmonic_small (q := 2) (L := L) (n := r + 1) (by omega))
            (coeff_V_pow_X_sub_one (q := 2) ((k : ℕ) - (r + 2))) t
          rwa [add_zero] at this
        exact Zeta3.V_add ha hb
    have hT3 : Zeta3.V 2 (2 * L)
        ((C (c₃ : ℚ) * ∑ r ∈ range (k : ℕ), C (qc ℓ (k : ℕ) r) * m1valPoly (k : ℕ) r).coeff i) := by
      rw [coeff_C_mul, coeff_finset_sum]
      refine Zeta3.V_int_mul c₃ (Zeta3.V_sum _ _ fun r hr => ?_)
      have := coeff_V_C_mul (V_qc_small (q := 2) (L := L) ℓ (k : ℕ) r (by omega)) (hm1V r (mem_range.mp hr)) i
      rwa [show L + L = 2 * L by omega] at this
    have hT4 : Zeta3.V 2 (2 * L)
        ((C (c₂ : ℚ) * ∑ r ∈ range (k : ℕ), C (qc ℓ (k : ℕ) r) *
          ∑ j' ∈ range r, C (dcoef r j') * m0valPoly (k : ℕ) j').coeff i) := by
      rw [coeff_C_mul, coeff_finset_sum]
      refine Zeta3.V_int_mul c₂ (Zeta3.V_sum _ _ fun r hr => ?_)
      have hinner : ∀ t, Zeta3.V 2 L
          ((∑ j' ∈ range r, C (dcoef r j') * m0valPoly (k : ℕ) j').coeff t) := fun t => by
        rw [coeff_finset_sum]
        refine Zeta3.V_sum _ _ fun j' hj' => ?_
        simpa using coeff_V_C_mul
          (V_dcoef_small (q := 2) (L := L) (mem_range.mp hj') (by have := mem_range.mp hr; omega)) (hm0V j') t
      have := coeff_V_C_mul (V_qc_small (q := 2) (L := L) ℓ (k : ℕ) r (by omega)) hinner i
      rwa [show L + L = 2 * L by omega] at this
    simp only [coeff_sub, coeff_add]
    exact Zeta3.V_sub (Zeta3.V_sub (Zeta3.V_add (hT1 i) hT2) hT3) hT4
  intro i
  unfold PmatPoly
  rw [coeff_finset_sum]
  refine Zeta3.V_sum _ _ fun ℓ hℓ => ?_
  rw [coeff_C_mul]
  exact Zeta3.V_mem_mul (mul_mem (Zeta3.neg_one_pow_mem _) (natCast_mem (Zeta3.pIntRing 2) _)) (hN ℓ hℓ i)

/-- Lift a polynomial in `ℚ[X]` whose coefficients lie in `pIntRing 2` to `(pIntRing 2)[X]`. -/
private noncomputable def liftPoly {q : ℕ} [Fact q.Prime] (P : ℚ[X])
    (hP : ∀ i, P.coeff i ∈ Zeta3.pIntRing q) : (Zeta3.pIntRing q)[X] :=
  ∑ i ∈ range (P.natDegree + 1), C ⟨P.coeff i, hP i⟩ * X ^ i

private lemma map_liftPoly {q : ℕ} [Fact q.Prime] (P : ℚ[X])
    (hP : ∀ i, P.coeff i ∈ Zeta3.pIntRing q) :
    Polynomial.map (Zeta3.pIntRing q).subtype (liftPoly P hP) = P := by
  unfold liftPoly
  rw [Polynomial.map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  refine sum_congr rfl fun i _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- **Lemma 3.1 + Gauss division at `q = 2`**:
`2^{2 m ⌊log₂ K⌋ - V₂(m)} · det 𝒩_m^{(K)}(2; u) ∈ ℤ_{(2)}`. -/
theorem val_two_Nmat_det (c₁ c₂ c₃ : ℤ) {m K : ℕ} (hmK : m ≤ K) (u : ℤ) :
    (2 : ℚ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ)) *
      (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det ∈ Zeta3.pIntRing 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set L : ℕ := Nat.log 2 K
  set F : ℚ[X] := C ((2 : ℚ) ^ (2 * m * L)) * (PmatPoly c₁ c₂ c₃ m K u).det
  have hF_int : ∀ i, F.coeff i ∈ Zeta3.pIntRing 2 := by
    have hmat_scale : F = (Matrix.of fun j k : Fin m =>
        C ((2 : ℚ) ^ (2 * L)) * PmatPoly c₁ c₂ c₃ m K u j k).det := by
      have heq : (Matrix.of fun j k : Fin m =>
          C ((2 : ℚ) ^ (2 * L)) * PmatPoly c₁ c₂ c₃ m K u j k) =
          Matrix.diagonal (fun _ : Fin m => C ((2 : ℚ) ^ (2 * L))) * PmatPoly c₁ c₂ c₃ m K u := by
        ext j k; simp
      rw [heq, Matrix.det_mul, Matrix.det_diagonal, prod_const, card_univ, Fintype.card_fin,
        ← map_pow, ← pow_mul, show 2 * L * m = 2 * m * L by ring]
    let M' : Matrix (Fin m) (Fin m) (Zeta3.pIntRing 2)[X] :=
      Matrix.of fun j k =>
        liftPoly (C ((2 : ℚ) ^ (2 * L)) * PmatPoly c₁ c₂ c₃ m K u j k)
          (fun i => by rw [coeff_C_mul]; exact coeff_V_PmatPoly c₁ c₂ c₃ hmK u j k i)
    have hmap : (Polynomial.mapRingHom (Zeta3.pIntRing 2).subtype).mapMatrix M' =
        Matrix.of fun j k : Fin m => C ((2 : ℚ) ^ (2 * L)) * PmatPoly c₁ c₂ c₃ m K u j k := by
      refine Matrix.ext fun j k => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M',
        Polynomial.coe_mapRingHom]
      exact map_liftPoly (q := 2) _ _
    have hF_eq : F = Polynomial.map (Zeta3.pIntRing 2).subtype M'.det := by
      rw [hmat_scale, ← hmap, ← RingHom.map_det, Polynomial.coe_mapRingHom]
    intro i
    rw [hF_eq, coeff_map]
    exact (M'.det.coeff i).2
  set G : ℚ[X] := ∑ i ∈ range (F.natDegree + 1), C (F.coeff (i + V2 m)) * X ^ i
  have hFG : F = X ^ V2 m * G := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · dsimp only [G]
      rw [coeff_finset_sum]
      by_cases hlt : n - V2 m < F.natDegree + 1
      · rw [sum_eq_single (n - V2 m)]
        · conv_rhs => rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, Nat.sub_add_cancel hn]
        · intro i _ hne; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
        · intro hmem; exact absurd (mem_range.mpr hlt) hmem
      · rw [sum_eq_zero fun i hi => by
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := mem_range.mp hi; omega), mul_zero]]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [show F = C ((2 : ℚ) ^ (2 * m * L)) * (PmatPoly c₁ c₂ c₃ m K u).det from rfl,
        coeff_C_mul, PmatPoly_det_coeff_eq_zero c₁ c₂ c₃ m K u n (by omega), mul_zero]
  have hG2 : G.eval (2 : ℚ) ∈ Zeta3.pIntRing 2 := by
    dsimp only [G]
    rw [eval_finsetSum]
    refine sum_mem fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_mem (hF_int (i + V2 m)) (pow_mem (natCast_mem (Zeta3.pIntRing 2) 2) i)
  have hev := congrArg (fun p : ℚ[X] => p.eval (2 : ℚ)) hFG
  simp only [F, eval_mul, eval_C, eval_pow, eval_X, eval_two_PmatPoly_det] at hev
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hfinal : (2 : ℚ) ^ (((2 * m * L : ℕ) : ℤ) - (V2 m : ℤ)) *
      (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det = G.eval (2 : ℚ) := by
    rw [zpow_sub₀ h2ne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, hev,
      mul_div_cancel_left₀ _ (pow_ne_zero _ h2ne)]
  rw [hfinal]
  exact hG2

end FourNum.Denom
