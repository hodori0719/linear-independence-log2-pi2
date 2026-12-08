module

public import Mathlib
public import HexagonProofs.FourNum.Defs
public import HexagonProofs.Lucas

@[expose] public section

/-!
# NonVanishing, part 2: closed form of the entries `N_ℓ(binom(t,k); ξ)`

We express `N_ℓ((t choose k); ξ)` as an explicit finite sum (`Nclosed`):

* `newton (binomP j) r = [r = j]` (from Mathlib's `fwdDiff_iter_choose_zero`), so the functionals
  `M₀, M₁` act on `∑ aᵣ (t choose r)` by `∑ aᵣ m₀(r)`;
* `q_ℓ((t choose k)) = ∑_{r<k} qc(ℓ,k,r) (t choose r)` with
  `qc(ℓ,k,r) = ∑_{r ≤ u < k} binom(-ℓ, k-1-u)/(u+1) · binom(ℓ-1, u-r)` (Chu–Vandermonde);
* `d/dt (t choose r) = ∑_{j<r} (-1)^{r-1-j}/(r-j) · (t choose j)`.
-/

open Polynomial Finset

namespace FourNum

variable {F : Type*} [Field F] [CharZero F]

/-! ## Values of `binomP` -/

theorem binomP_eval_int (z : ℤ) (k : ℕ) :
    (binomP k : F[X]).eval (z : F) = ((Ring.choose z k : ℤ) : F) := by
  have h1 : (descPochhammer F k).eval (z : F) = (((descPochhammer ℤ k).eval z : ℤ) : F) := by
    rw [← descPochhammer_map (Int.castRingHom F) k, eval_intCast_map, Int.cast_id, eq_intCast]
  have h2 : (descPochhammer ℤ k).eval z = (k.factorial : ℤ) * Ring.choose z k := by
    rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  have hk : (k.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [binomP, eval_mul, eval_C, h1, h2]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]

theorem binomP_eval_nat (n k : ℕ) : (binomP k : F[X]).eval (n : F) = ((n.choose k : ℕ) : F) := by
  have := binomP_eval_int (F := F) (n : ℤ) k
  rw [Ring.choose_natCast] at this
  exact_mod_cast this

theorem binomP_eval_negl (ℓ k : ℕ) :
    (binomP k : F[X]).eval (-(ℓ : F)) = (Zeta3.gbinom (-(ℓ : ℤ)) k : F) := by
  rw [Zeta3.gbinom_eq_choose, ← binomP_eval_int]
  push_cast
  rfl

/-! ## Newton coefficients -/

theorem newton_eq_sum (P : F[X]) (r : ℕ) :
    newton P r = ∑ i ∈ range (r + 1), (-1 : F) ^ (r - i) * (r.choose i : F) * P.eval (i : F) := by
  rw [newton, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

theorem newton_binomP (j r : ℕ) : newton (binomP j : F[X]) r = if r = j then 1 else 0 := by
  rw [← fwdDiff_iter_choose_zero (R := F) j r, fwdDiff_iter_eq_sum_shift, newton_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [binomP_eval_nat]
  simp [zsmul_eq_mul]

theorem newton_C_mul (a : F) (P : F[X]) (r : ℕ) : newton (C a * P) r = a * newton P r := by
  simp only [newton_eq_sum, eval_mul, eval_C, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem newton_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (r : ℕ) :
    newton (∑ i ∈ s, f i) r = ∑ i ∈ s, newton (f i) r := by
  simp only [newton_eq_sum, eval_finsetSum, mul_sum]
  rw [sum_comm]

theorem newton_eq_zero {P : F[X]} {r : ℕ} (h : P.natDegree < r) : newton P r = 0 := by
  have := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) 0
  simpa [newton] using this

theorem sum_newton_ext (P : F[X]) (g : ℕ → F) (L : ℕ) (hL : P.natDegree < L) :
    ∑ r ∈ range (P.natDegree + 1), newton P r * g r = ∑ r ∈ range L, newton P r * g r := by
  refine sum_subset (fun x hx => by simp at hx ⊢; omega) fun r _ hr => ?_
  rw [newton_eq_zero (by simp at hr; omega), zero_mul]

theorem sum_newton_binom {ι : Type*} (s : Finset ι) (a : ι → F) (e : ι → ℕ) (g : ℕ → F) (L : ℕ)
    (he : ∀ i ∈ s, e i < L) :
    ∑ r ∈ range L, newton (∑ i ∈ s, C (a i) * binomP (e i)) r * g r =
      ∑ i ∈ s, a i * g (e i) := by
  simp only [newton_sum, newton_C_mul, newton_binomP, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : e i ∈ range L := mem_range.mpr (he i hi)
  simp [mul_ite, ite_mul, hi']

/-- The functional `P ↦ ∑_r newton(P)_r g(r)` on a combination of binomial polynomials. -/
theorem functional_binom {ι : Type*} (s : Finset ι) (a : ι → F) (e : ι → ℕ) (g : ℕ → F) :
    ∑ r ∈ range ((∑ i ∈ s, C (a i) * binomP (e i)).natDegree + 1),
      newton (∑ i ∈ s, C (a i) * binomP (e i)) r * g r = ∑ i ∈ s, a i * g (e i) := by
  rw [sum_newton_ext _ _ ((∑ i ∈ s, C (a i) * binomP (e i)).natDegree + ∑ i ∈ s, e i + 1)
    (by omega)]
  refine sum_newton_binom _ _ _ _ _ fun i hi => ?_
  have := single_le_sum (fun j _ => Nat.zero_le (e j)) hi
  omega

theorem M0_binom {ι : Type*} (s : Finset ι) (a : ι → F) (e : ι → ℕ) (x : F) :
    M0 x (∑ i ∈ s, C (a i) * binomP (e i)) = ∑ i ∈ s, a i * m0val x (e i) :=
  functional_binom s a e _

theorem M1_binom {ι : Type*} (s : Finset ι) (a : ι → F) (e : ι → ℕ) (x : F) :
    M1 x (∑ i ∈ s, C (a i) * binomP (e i)) = ∑ i ∈ s, a i * m1val x (e i) :=
  functional_binom s a e _

/-! ## The difference quotient -/

/-- Binomial-basis coefficients of `q_ℓ((t choose k))`. -/
def qc (ℓ k r : ℕ) : F :=
  ∑ u ∈ Ico r k, (Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : F) / ((u : F) + 1) *
    (((ℓ - 1).choose (u - r) : ℕ) : F)

/-- Chu–Vandermonde over `ℤ`: `∑_{v ≤ k} binom(n+ℓ, v) binom(-ℓ, k-v) = binom(n, k)`. -/
theorem vandermonde_negl (n ℓ k : ℕ) :
    ∑ v ∈ range (k + 1), (((n + ℓ).choose v : ℕ) : F) * (Zeta3.gbinom (-(ℓ : ℤ)) (k - v) : F) =
      ((n.choose k : ℕ) : F) := by
  have h := Ring.add_choose_eq (R := ℤ) (r := ((n + ℓ : ℕ) : ℤ)) (s := -(ℓ : ℤ)) k
    (Commute.all _ _)
  have e : ((n + ℓ : ℕ) : ℤ) + -(ℓ : ℤ) = (n : ℤ) := by push_cast; ring
  rw [e, Ring.choose_natCast, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have h' := congrArg (fun z : ℤ => (z : F)) h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h'
  rw [h']
  refine sum_congr rfl fun v _ => ?_
  rw [Ring.choose_natCast, Zeta3.gbinom_eq_choose]
  push_cast
  rfl

/-- The value identity behind `q_ℓ`: at `t = n`,
`(n + ℓ) ∑_r qc(ℓ,k,r) binom(n,r) = binom(n,k) - binom(-ℓ,k)`. -/
theorem qc_eval (n ℓ k : ℕ) (hℓ : 1 ≤ ℓ) :
    ((n : F) + ℓ) * ∑ r ∈ range k, qc ℓ k r * ((n.choose r : ℕ) : F) =
      ((n.choose k : ℕ) : F) - (Zeta3.gbinom (-(ℓ : ℤ)) k : F) := by
  set g : ℕ → F := fun u => (Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : F) / ((u : F) + 1) with hg
  have hA : ∑ r ∈ range k, qc ℓ k r * ((n.choose r : ℕ) : F) =
      ∑ u ∈ range k, g u * (((n + (ℓ - 1)).choose u : ℕ) : F) := by
    simp only [qc, sum_mul]
    rw [sum_comm' (t' := range k) (s' := fun u => range (u + 1))
      (fun r u => by simp only [mem_range, mem_Ico]; omega)]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
      mul_sum]
    refine sum_congr rfl fun r _ => ?_
    push_cast
    ring
  have hB : ∀ u, ((n : F) + ℓ) * (g u * (((n + (ℓ - 1)).choose u : ℕ) : F)) =
      (Zeta3.gbinom (-(ℓ : ℤ)) (k - (u + 1)) : F) * (((n + ℓ).choose (u + 1) : ℕ) : F) := by
    intro u
    have h := Nat.add_one_mul_choose_eq (n + (ℓ - 1)) u
    have e : n + (ℓ - 1) + 1 = n + ℓ := by omega
    rw [e] at h
    have h' : ((n : F) + ℓ) * (((n + (ℓ - 1)).choose u : ℕ) : F) =
        (((n + ℓ).choose (u + 1) : ℕ) : F) * ((u : F) + 1) := by
      exact_mod_cast h
    have hu : (u : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero u
    simp only [hg, show k - 1 - u = k - (u + 1) by omega]
    field_simp
    linear_combination (Zeta3.gbinom (-(ℓ : ℤ)) (k - (u + 1)) : F) * h'
  rw [hA, mul_sum, sum_congr rfl fun u _ => hB u, ← vandermonde_negl n ℓ k, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [add_sub_cancel_right]
  exact sum_congr rfl fun u _ => mul_comm _ _

theorem dq_binomP (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) :
    dq ℓ (binomP k : F[X]) = ∑ r ∈ range k, C (qc ℓ k r) * binomP r := by
  have key : (X + C (ℓ : F)) * ∑ r ∈ range k, C (qc ℓ k r) * binomP r =
      binomP k - C ((binomP k : F[X]).eval (-(ℓ : F))) := by
    apply eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := F)))
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_setOf_eq, eval_mul, eval_add, eval_X, eval_C, eval_finsetSum, eval_sub,
      binomP_eval_nat, binomP_eval_negl]
    exact qc_eval n ℓ k hℓ
  rw [dq, ← key, mul_divByMonic_cancel_left _ (monic_X_add_C _)]

/-! ## The derivative of `binomP` -/

/-- `(-1)^{r-1-j}/(r-j)`. -/
def dcoef (r j : ℕ) : F := (-1 : F) ^ (r - 1 - j) / ((r - j : ℕ) : F)

theorem dcoef_eq {r j d : ℕ} (h : r = j + d + 1) : (dcoef r j : F) = (-1) ^ d / ((d : F) + 1) := by
  rw [dcoef, show r - 1 - j = d by omega, show r - j = d + 1 by omega]
  push_cast
  rfl

theorem binomP_succ (r : ℕ) :
    (binomP (r + 1) : F[X]) = C (((r : F) + 1)⁻¹) * (binomP r * (X - C (r : F))) := by
  rw [binomP, binomP, descPochhammer_succ_right, Nat.factorial_succ, ← C_eq_natCast]
  push_cast
  rw [mul_inv, C_mul]
  ring

theorem binomP_mul_X_sub (j r : ℕ) :
    (binomP j : F[X]) * (X - C (r : F)) =
      C ((j : F) + 1) * binomP (j + 1) + C ((j : F) - r) * binomP j := by
  have h : (j : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [binomP_succ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul, C_sub]
  ring

theorem dcoef_rec (r j : ℕ) (hj : j < r + 1) :
    (if j = 0 then 0 else (dcoef r (j - 1) : F) * j) +
      (if j < r then (dcoef r j : F) * ((j : F) - r) else 0) + (if j = r then 1 else 0) =
      ((r : F) + 1) * dcoef (r + 1) j := by
  rcases Nat.lt_or_ge j r with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, r = j + d + 1 := ⟨r - j - 1, by omega⟩
    have hd1 : (d : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero d
    have hd2 : (d : F) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [dcoef_eq (d := d) (by ring), dcoef_eq (d := d + 1) (by ring)]
      simp only [if_true, show (0 : ℕ) < 0 + d + 1 by omega, if_true,
        show (0 : ℕ) ≠ 0 + d + 1 by omega, if_false]
      push_cast
      field_simp
      ring
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show i + 1 - 1 = i by omega, dcoef_eq (r := i + 1 + d + 1) (j := i) (d := d + 1) (by ring),
        dcoef_eq (r := i + 1 + d + 1) (j := i + 1) (d := d) (by ring),
        dcoef_eq (r := i + 1 + d + 1 + 1) (j := i + 1) (d := d + 1) (by ring)]
      simp only [show i + 1 ≠ 0 by omega, if_false, show i + 1 < i + 1 + d + 1 by omega, if_true,
        show i + 1 ≠ i + 1 + d + 1 by omega]
      push_cast
      field_simp
      ring
  · have hjr : j = r := by omega
    subst hjr
    rw [dcoef_eq (r := j + 1) (j := j) (d := 0) (by ring)]
    simp only [lt_irrefl, if_false, if_true, add_zero, pow_zero, Nat.cast_zero, zero_add, div_one,
      mul_one]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; simp
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [if_neg (by omega), show i + 1 - 1 = i by omega,
        dcoef_eq (r := i + 1) (j := i) (d := 0) (by ring)]
      simp

theorem derivative_binomP (r : ℕ) :
    derivative (binomP r : F[X]) = ∑ j ∈ range r, C (dcoef r j) * binomP j := by
  induction r with
  | zero => simp [binomP]
  | succ r ih =>
    rw [binomP_succ, derivative_C_mul, derivative_mul, ih, derivative_X_sub_C, mul_one]
    have hA : ∑ j ∈ range (r + 1), C (if j = 0 then 0 else (dcoef r (j - 1) : F) * j) *
        (binomP j : F[X]) = ∑ j ∈ range r, C ((dcoef r j : F) * ((j : F) + 1)) * binomP (j + 1) := by
      rw [sum_range_succ']
      simp
    have hB : ∑ j ∈ range (r + 1), C (if j < r then (dcoef r j : F) * ((j : F) - r) else 0) *
        (binomP j : F[X]) = ∑ j ∈ range r, C ((dcoef r j : F) * ((j : F) - r)) * binomP j := by
      rw [sum_range_succ]
      simp only [lt_irrefl, if_false, C_0, zero_mul, add_zero]
      exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]
    have hC : ∑ j ∈ range (r + 1), C (if j = r then (1 : F) else 0) * (binomP j : F[X]) =
        binomP r := by
      simp [apply_ite C, ite_mul]
    have hsum : (∑ j ∈ range r, C (dcoef r j) * (binomP j : F[X])) * (X - C (r : F)) +
        binomP r = ∑ j ∈ range (r + 1), C (((r : F) + 1) * dcoef (r + 1) j) * binomP j := by
      have e : ∀ j ∈ range (r + 1), C (((r : F) + 1) * dcoef (r + 1) j) * (binomP j : F[X]) =
          C (if j = 0 then 0 else (dcoef r (j - 1) : F) * j) * binomP j +
          C (if j < r then (dcoef r j : F) * ((j : F) - r) else 0) * binomP j +
          C (if j = r then (1 : F) else 0) * binomP j := by
        intro j hj
        rw [← dcoef_rec r j (mem_range.mp hj), C_add, C_add]
        ring
      rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, hA, hB, hC, sum_mul,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, binomP_mul_X_sub, C_mul, C_mul]
      ring
    rw [hsum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : (r : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero r
    rw [← mul_assoc, ← C_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem M0_derivative_dq (x : F) (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) :
    M0 x (derivative (dq ℓ (binomP k : F[X]))) =
      ∑ r ∈ range k, qc ℓ k r * ∑ j ∈ range r, dcoef r j * m0val x j := by
  have e : derivative (dq ℓ (binomP k : F[X])) =
      ∑ rj ∈ (range k).sigma (fun r => range r), C (qc ℓ k rj.1 * dcoef rj.1 rj.2) * binomP rj.2 := by
    rw [dq_binomP ℓ k hℓ, derivative_sum, sum_sigma]
    refine sum_congr rfl fun r _ => ?_
    rw [derivative_C_mul, derivative_binomP, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [C_mul, mul_assoc]
  rw [e, M0_binom, sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! ## The closed form -/

/-- Closed form of `N_ℓ((t choose k); ξ)`. -/
noncomputable def Nclosed (α c₁ c₂ c₃ ξ : F) (ℓ k : ℕ) : F :=
  α ^ ℓ * (Zeta3.gbinom (-(ℓ : ℤ)) k : F) * (ξ - Tsum α c₁ c₂ c₃ ℓ)
    + (c₁ + c₃ * (harmonic ℓ : F)) * ∑ r ∈ range k, qc ℓ k r * m0val (α - 1)⁻¹ r
    - c₃ * ∑ r ∈ range k, qc ℓ k r * m1val (α - 1)⁻¹ r
    - c₂ * ∑ r ∈ range k, qc ℓ k r * ∑ j ∈ range r, dcoef r j * m0val (α - 1)⁻¹ j

theorem Nfun_closed (α c₁ c₂ c₃ ξ : F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    Nfun α c₁ c₂ c₃ ℓ (binomP k) ξ = Nclosed α c₁ c₂ c₃ ξ ℓ k := by
  rw [Nfun, Nclosed, binomP_eval_negl, M0_derivative_dq _ _ _ hℓ, dq_binomP ℓ k hℓ, M0_binom,
    M1_binom]

end FourNum
