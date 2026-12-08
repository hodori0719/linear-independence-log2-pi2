module

public import HexagonProofs.FourNum.Defs

@[expose] public section

/-!
# Lemma 2.1(2): `det A_m(α) = (1 - α)^{m(K-m)} α^{m(m+1)/2}`

We prove the factorisation `A_m(α) = S · diag(α^{r+1}) · T` with
`S_{j,r} = (1-α)^{j+c-r} C(j+c, r)` and `T_{r,k} = (-1)^{k+r} C(k, r)`, then compute the three
determinants (`det S = (1-α)^{mc}` through the shifted Pascal matrix `C(j+c, r)`, which has
determinant `1`).
-/

open Polynomial Finset Matrix

namespace FourNum

variable {F : Type*} [Field F] [CharZero F]

/-- `(-(i+1) choose k) = (-1)ᵏ C(i+k, k)`. -/
lemma binomP_eval_neg (i k : ℕ) :
    (binomP k : F[X]).eval (-((i + 1 : ℕ) : F)) = (-1) ^ k * ((i + k).choose k : F) := by
  induction k with
  | zero => simp [binomP]
  | succ k ih =>
    have hstep : (binomP (k + 1) : F[X]).eval (-((i + 1 : ℕ) : F))
        = (binomP k : F[X]).eval (-((i + 1 : ℕ) : F)) * (-((i + 1 : ℕ) : F) - k) / (k + 1) := by
      simp only [binomP, eval_mul, eval_C, descPochhammer_succ_right, eval_sub, eval_X,
        eval_natCast, Nat.factorial_succ, Nat.cast_mul]
      have : ((k : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2 : ((k.factorial : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      push_cast
      field_simp
    rw [hstep, ih]
    have key : ((i + (k + 1)).choose (k + 1) : F) * (k + 1) = (i + k + 1) * ((i + k).choose k) := by
      have := Nat.add_one_mul_choose_eq (i + k) k
      rw [show i + (k + 1) = i + k + 1 by omega]
      exact_mod_cast this.symm
    have hk : ((k : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    push_cast
    linear_combination (-1 : F) ^ k * key

omit [CharZero F] in
/-- Inner binomial sum. -/
lemma inner_sum (S r : ℕ) (α : F) :
    ∑ i ∈ range (S + 1), (-1 : F) ^ i * (S.choose i : F) * (i.choose r : F) * α ^ (i + 1)
      = (S.choose r : F) * (-1) ^ r * α ^ (r + 1) * (1 - α) ^ (S - r) := by
  rcases le_or_gt r S with hr | hr
  · rw [show S + 1 = r + (S - r + 1) by omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ range r, (-1 : F) ^ x * (S.choose x : F) * (x.choose r : F) * α ^ (x + 1)
        = 0 := Finset.sum_eq_zero fun x hx => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)]; simp
    rw [h0, zero_add]
    have hbin : (1 - α) ^ (S - r) = ∑ t ∈ range (S - r + 1), (-α) ^ t * ((S - r).choose t : F) := by
      rw [show (1 - α) = -α + 1 by ring, add_pow]
      simp
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ S - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hc : S.choose (r + t) * (r + t).choose r = S.choose r * (S - r).choose t := by
      have := Nat.choose_mul (n := S) (k := r + t) (s := r) (by omega)
      rw [this, show r + t - r = t by omega]
    have hc' : (S.choose (r + t) : F) * ((r + t).choose r : F) = (S.choose r : F) * ((S - r).choose t : F) := by
      have := congrArg (fun n : ℕ => (n : F)) hc
      push_cast at this
      exact this
    rw [pow_add, show r + t + 1 = (r + 1) + t by omega, pow_add, neg_pow]
    linear_combination ((-1 : F) ^ r * (-1) ^ t * (α ^ (r + 1) * α ^ t)) * hc'
  · rw [Nat.choose_eq_zero_of_lt hr]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Nat.choose_eq_zero_of_lt (n := i) (k := r) (by have := Finset.mem_range.mp hi; omega)]
    simp

omit [CharZero F] in
/-- Vandermonde in the form `C(i+k, k) = ∑_{r ≤ k} C(i, r) C(k, r)`. -/
lemma choose_add_eq_sum (i k : ℕ) :
    ((i + k).choose k : F) = ∑ r ∈ range (k + 1), (i.choose r : F) * (k.choose r : F) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.choose_symm hr']

omit [CharZero F] in
/-- The core coefficient identity behind (2.6). -/
lemma A_entry_formula (S k : ℕ) (α : F) :
    ∑ i ∈ range (S + 1), (-1 : F) ^ i * (S.choose i : F) * α ^ (i + 1) *
        ((-1) ^ k * ((i + k).choose k : F))
      = ∑ r ∈ range (k + 1), (-1 : F) ^ (k + r) * (k.choose r : F) * (S.choose r : F) *
          α ^ (r + 1) * (1 - α) ^ (S - r) := by
  simp_rw [choose_add_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := inner_sum (F := F) S r α
  have : ∑ i ∈ range (S + 1), (-1 : F) ^ i * (S.choose i : F) * α ^ (i + 1) *
      ((-1) ^ k * ((i.choose r : F) * (k.choose r : F)))
      = ((-1) ^ k * (k.choose r : F)) *
        ∑ i ∈ range (S + 1), (-1 : F) ^ i * (S.choose i : F) * (i.choose r : F) * α ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, h, pow_add]
  ring

/-- The matrix `A_m(α)` with the `ℓ`-sum reindexed by `i = ℓ - 1`. -/
lemma Amat_apply (α : F) (m K : ℕ) (j k : Fin m) :
    Amat α m K j k = ∑ r ∈ range ((k : ℕ) + 1),
      (-1 : F) ^ ((k : ℕ) + r) * ((k : ℕ).choose r : F) * (((j : ℕ) + (K - m)).choose r : F) *
        α ^ (r + 1) * (1 - α) ^ ((j : ℕ) + (K - m) - r) := by
  rw [← A_entry_formula]
  simp only [Amat]
  rw [Finset.sum_Ico_eq_sum_range, show (j : ℕ) + (K - m) + 2 - 1 = (j : ℕ) + (K - m) + 1 by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show 1 + i = i + 1 by omega, show (((i + 1 : ℕ) : F)) = ((i + 1 : ℕ) : F) from rfl,
    binomP_eval_neg, show i + 1 - 1 = i by omega, pow_succ]
  ring

/-- `S_{j,r} = (1-α)^{j+c-r} C(j+c, r)`. -/
def Smat (α : F) (m c : ℕ) : Matrix (Fin m) (Fin m) F :=
  fun j r => (1 - α) ^ ((j : ℕ) + c - r) * (((j : ℕ) + c).choose r : F)

/-- `T_{r,k} = (-1)^{k+r} C(k, r)`. -/
def Tmat (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  fun r k => (-1 : F) ^ ((k : ℕ) + (r : ℕ)) * ((k : ℕ).choose r : F)

/-- The diagonal `diag(α^{r+1})`. -/
def Dmat (α : F) (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  Matrix.diagonal fun r => α ^ ((r : ℕ) + 1)

theorem Amat_factor (α : F) (m K : ℕ) :
    Amat α m K = Smat α m (K - m) * Dmat α m * Tmat m := by
  ext j k
  rw [Amat_apply, Matrix.mul_apply]
  simp only [Dmat, Matrix.mul_diagonal, Smat, Tmat]
  rw [Fin.sum_univ_eq_sum_range (fun r => (1 - α) ^ ((j : ℕ) + (K - m) - r) *
      (((j : ℕ) + (K - m)).choose r : F) * α ^ (r + 1) *
      ((-1 : F) ^ ((k : ℕ) + r) * ((k : ℕ).choose r : F))) m]
  have hk : (k : ℕ) + 1 ≤ m := k.isLt
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hk)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · intro r _ hr
    rw [Finset.mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt (n := (k : ℕ)) (k := r) (by omega)]
    simp

omit [CharZero F] in
theorem det_Tmat (m : ℕ) : (Tmat m : Matrix (Fin m) (Fin m) F).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun r _ => ?_
    simp [Tmat, ← two_mul, pow_mul]
  · intro r k hkr
    simp only [Tmat]
    rw [Nat.choose_eq_zero_of_lt (show (k : ℕ) < r from hkr)]
    simp

omit [CharZero F] in
theorem det_Dmat (α : F) (m : ℕ) : (Dmat α m).det = α ^ (m * (m + 1) / 2) := by
  rw [Dmat, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r => r + 1) m]
  have h := Finset.sum_range_id_mul_two (m + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [add_zero, Nat.add_sub_cancel] at h
  have : ∑ i ∈ range m, (i + 1) = (m + 1) * m / 2 := by
    rw [← h, Nat.mul_div_cancel _ two_pos]
  rw [this, mul_comm]

omit [CharZero F] in
/-- The shifted Pascal matrix `C(j+c, r)` has determinant `1`. -/
theorem det_pascal_shift (m c : ℕ) :
    (Matrix.of fun j r : Fin m => (((j : ℕ) + c).choose r : F)).det = 1 := by
  set L : Matrix (Fin m) (Fin m) F := Matrix.of fun j i => ((j : ℕ).choose i : F) with hL
  set U : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i r => if (i : ℕ) ≤ r then (c.choose ((r : ℕ) - i) : F) else 0 with hU
  have hfac : (Matrix.of fun j r : Fin m => (((j : ℕ) + c).choose r : F)) = L * U := by
    ext j r
    rw [Matrix.mul_apply]
    simp only [hL, hU, Matrix.of_apply, mul_ite, mul_zero]
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ (r : ℕ) then
      ((j : ℕ).choose i : F) * (c.choose ((r : ℕ) - i) : F) else 0) m]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hr : (r : ℕ) < m := r.isLt
    have hset : (range m).filter (fun i => i ≤ (r : ℕ)) = range ((r : ℕ) + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
  rw [hfac, Matrix.det_mul]
  have hL1 : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => by simp [hL]
    · intro i j hij
      simp only [hL, Matrix.of_apply]
      rw [Nat.choose_eq_zero_of_lt (show (i : ℕ) < j from hij)]
      simp
  have hU1 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => by simp [hU]
    · intro i j hij
      simp only [hU, Matrix.of_apply]
      have : ¬ ((i : ℕ) ≤ j) := by have : (j : ℕ) < i := hij; omega
      simp [this]
  rw [hL1, hU1, mul_one]

omit [CharZero F] in
theorem det_Smat (α : F) (hα : α ≠ 1) (m c : ℕ) :
    (Smat α m c).det = (1 - α) ^ (m * c) := by
  set u : F := 1 - α with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  -- S · diag(u^r) = diag(u^{j+c}) · P
  have hfac : Smat α m c * Matrix.diagonal (fun r : Fin m => u ^ (r : ℕ))
      = Matrix.diagonal (fun j : Fin m => u ^ ((j : ℕ) + c)) *
        Matrix.of fun j r : Fin m => (((j : ℕ) + c).choose r : F) := by
    ext j r
    simp only [Smat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    rcases le_or_gt (r : ℕ) ((j : ℕ) + c) with h | h
    · rw [← hu, mul_comm (u ^ ((j : ℕ) + c - r)), mul_assoc, ← pow_add,
        Nat.sub_add_cancel h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_pascal_shift, mul_one, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hdet
  have hsum : ∑ j : Fin m, ((j : ℕ) + c) = (∑ r : Fin m, (r : ℕ)) + m * c := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum, pow_add] at hdet
  have hne : u ^ (∑ r : Fin m, (r : ℕ)) ≠ 0 := pow_ne_zero _ hu0
  rw [mul_comm] at hdet
  exact mul_left_cancel₀ hne hdet

/-- **Lemma 2.1(2):** `det A_m(α) = (1 - α)^{m(K-m)} α^{m(m+1)/2}` (for `α ≠ 1`). -/
theorem det_Amat (α : F) (hα : α ≠ 1) (m K : ℕ) :
    (Amat α m K).det = (1 - α) ^ (m * (K - m)) * α ^ (m * (m + 1) / 2) := by
  rw [Amat_factor, Matrix.det_mul, Matrix.det_mul, det_Smat α hα, det_Dmat, det_Tmat, mul_one]

/-- At `α = 2`: `det A_m(2) = (-1)^{m(K-m)} 2^{m(m+1)/2}`; in particular it is nonzero. -/
theorem det_Amat_two (m K : ℕ) :
    (Amat (2 : F) m K).det = (-1) ^ (m * (K - m)) * 2 ^ (m * (m + 1) / 2) := by
  rw [det_Amat (2 : F) (by norm_num)]
  norm_num

end FourNum
