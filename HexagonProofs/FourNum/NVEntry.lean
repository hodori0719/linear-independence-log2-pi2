module

public import Mathlib
public import HexagonProofs.FourNum.NVRow

@[expose] public section

/-!
# NonVanishing, part 5: Lemma 5.1 (mod-`p` block diagonalisation) and its determinant form

`ℳ = Mbig (m₀p) (K₀p)` is the Lagrange-transformed matrix
`ℳ_{i,k} = ∑_{ℓ<K} (-1)^ℓ C(K-1, ℓ) binom(-(ℓ+1), i) N_{ℓ+1}((t choose k); ξ)` at `α = 2`.
For `i = i₁p + i₀`, `k = k₁p + k₀`:

`p² ℳ_{i,k} ≡ ∑_{r<p} V_{r,i₀} V_{r,k₀} Blk_r(i₁, k₁)  (mod p)`,

with `V_{r,s} = C(p-1-r, s)`, `Blk_r = 2^{r+1} B^{(1)}` for `r + 1 < p` and `Blk_{p-1} = ℳ_{m₀}^{(K₀)}`.
Hence `p^{2m} det ℳ ≡ (det V)^{2m₀} ∏_r det Blk_r`, and `det ℳ ≠ 0` as soon as `p` does not divide
the numerators and denominators of `det B^{(1)}` and `det ℳ_{m₀}^{(K₀)}`.
-/

namespace FourNum.NV

open Finset Zeta3 Matrix

/-- `ℳ^{(K)}_m(2; c; ξ)`: the Lagrange-transformed matrix of the functionals `N_ℓ`. -/
noncomputable def Mbig (m K : ℕ) (c1 c2 c3 ξ : ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  lagr K (fun l k => Nclosed (2 : ℚ) c1 c2 c3 ξ (l + 1) k) m

/-- The diagonal blocks of Lemma 5.1. -/
noncomputable def Blk (m0 K0 p : ℕ) (c2 c3 : ℚ) (r : Fin p) : Matrix (Fin m0) (Fin m0) ℚ :=
  if (r : ℕ) + 1 < p then (2 : ℚ) ^ ((r : ℕ) + 1) • B1 m0 K0 c2 c3 else Msmall m0 K0 c2 c3

section entry
variable {p : ℕ} [hp : Fact p.Prime]

/-- `(-1)^ℓ C(K₀p-1, ℓ) binom(-(ℓ+1), i) ≡ (-1)^{ℓ₁} C(K₀-1, ℓ₁) binom(-(ℓ₁+1), i₁) C(p-1-r, i₀)`
for `ℓ = ℓ₁p + r`, `i = i₁p + i₀` (Lucas). -/
theorem coef_lucasK (hodd : Odd p) {K0 ℓ1 r : ℕ} (hK0 : 1 ≤ K0) (hr : r < p) (i1 i0 : ℕ)
    (hi0 : i0 < p) :
    (((-1) ^ (ℓ1 * p + r) * (((K0 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
      gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) (i1 * p + i0) : ℤ) : ZMod p) =
    (-1) ^ ℓ1 * (((K0 - 1).choose ℓ1 : ℕ) : ZMod p) * (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) i1 : ZMod p) *
      (((p - 1 - r).choose i0 : ℕ) : ZMod p) := by
  have hp0 := hp.out.pos
  obtain ⟨K, rfl⟩ : ∃ K, K0 = K + 1 := ⟨K0 - 1, by omega⟩
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := (K + 1) * p - 1)
    (k := ℓ1 * p + r) (p := p)
  have e : (K + 1) * p - 1 = (p - 1) + K * p := by rw [Nat.add_mul, one_mul]; omega
  have hm1 : ((K + 1) * p - 1) % p = p - 1 := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hd1 : ((K + 1) * p - 1) / p = K := by
    rw [e, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
  have hm2 : (ℓ1 * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hm1, hd1, hm2, div_kk hp0 hr] at hL
  have hL' := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hL
  push_cast at hL'
  have hg : (-((ℓ1 + 1 : ℕ) : ℤ)) = -((ℓ1 : ℤ) + 1) := by push_cast; ring
  rw [hg, Nat.add_sub_cancel, Int.cast_mul, Int.cast_mul, gbinom_negl_lucas hr i1 i0 hi0,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hL', choose_pred_zmod hr, pow_add,
    mul_comm ℓ1 p, pow_mul, Odd.neg_one_pow hodd]
  have hsq : ((-1 : ZMod p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1) ^ ℓ1 * ((K.choose ℓ1 : ℕ) : ZMod p) *
    (gbinom (-((ℓ1 : ℤ) + 1)) i1 : ZMod p) * (((p - 1 - r).choose i0 : ℕ) : ZMod p)) * hsq

omit hp in
theorem finProd_val {m0 : ℕ} (i1 : Fin m0) (i0 : Fin p) :
    ((finProdFinEquiv (i1, i0) : Fin (m0 * p)) : ℕ) = (i1 : ℕ) * p + i0 := by
  simp [finProdFinEquiv]
  ring

/-- **Lemma 5.1**, entrywise. -/
theorem entry_Cg (hodd : Odd p) (h2 : p ≠ 2) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (c1 c2 c3 ξ : ℤ) (i1 k1 : Fin m0) (i0 k0 : Fin p) :
    Cg p ((p : ℚ) ^ 2 *
        Mbig (m0 * p) (K0 * p) c1 c2 c3 ξ (finProdFinEquiv (i1, i0)) (finProdFinEquiv (k1, k0)))
      (∑ r ∈ range p, (((p - 1 - r).choose i0 : ℕ) : ZMod p) * (((p - 1 - r).choose k0 : ℕ) : ZMod p) *
        ∑ l1 ∈ range K0, (-1) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ZMod p) *
          (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) *
          (if r + 1 < p then 2 ^ (r + 1) * G1z p c2 c3 l1 k1 else G0z p c2 c3 l1 k1)) := by
  have hK0 : 1 ≤ K0 := by have := i1.2; omega
  have hk1 : (k1 : ℕ) < p := by have := k1.2; omega
  unfold Mbig lagr
  simp only [of_apply]
  rw [finProd_val, finProd_val, Finset.mul_sum (range (K0 * p)), sum_range_mul_split _ K0 p]
  have key : ∀ ℓ1 ∈ range K0, ∀ r ∈ range p,
      Cg p ((p : ℚ) ^ 2 * ((-1 : ℚ) ^ (ℓ1 * p + r) * (((K0 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℚ) *
          (gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) ((i1 : ℕ) * p + i0) : ℚ) *
          Nclosed (2 : ℚ) c1 c2 c3 ξ (ℓ1 * p + r + 1) ((k1 : ℕ) * p + k0)))
        (((-1) ^ ℓ1 * (((K0 - 1).choose ℓ1 : ℕ) : ZMod p) *
            (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) i1 : ZMod p) * (((p - 1 - r).choose i0 : ℕ) : ZMod p)) *
          ((((p - 1 - r).choose k0 : ℕ) : ZMod p) *
            (if r + 1 < p then 2 ^ (r + 1) * G1z p c2 c3 ℓ1 k1 else G0z p c2 c3 ℓ1 k1))) := by
    intro ℓ1 hℓ1 r hr
    rw [mem_range] at hℓ1 hr
    have hc := (Cg_intCast (p := p) ((-1) ^ (ℓ1 * p + r) *
      (((K0 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
      gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) ((i1 : ℕ) * p + i0))).congr
      (coef_lucasK hodd hK0 hr i1 i0 i0.2)
    refine (hc.mul (Cg_row hodd h2 c1 c2 c3 ξ hr k0.2 hk1 (by omega))).of_eq ?_
    push_cast
    ring
  refine (Cg.sum _ fun ℓ1 hℓ1 => Cg.sum _ fun r hr => key ℓ1 hℓ1 r hr).congr ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun ℓ1 _ => by ring

theorem Cg_B1 (h2 : p ≠ 2) (c2 c3 : ℤ) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (i1 k1 : Fin m0) :
    Cg p (B1 m0 K0 c2 c3 i1 k1) (∑ l1 ∈ range K0, (-1) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ZMod p) *
      (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) * G1z p c2 c3 l1 k1) := by
  unfold B1 lagr
  simp only [of_apply]
  refine Cg.sum _ fun l1 hl1 => ?_
  have hl := mem_range.mp hl1
  exact (((Cg_neg_one_pow l1).mul (Cg_natCast _)).mul (Cg_intCast _)).mul
    (Cg_g1 h2 c2 c3 (by omega) (by have := k1.2; omega))

theorem Cg_Msmall (h2 : p ≠ 2) (c2 c3 : ℤ) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (i1 k1 : Fin m0) :
    Cg p (Msmall m0 K0 c2 c3 i1 k1) (∑ l1 ∈ range K0, (-1) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ZMod p) *
      (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) * G0z p c2 c3 l1 k1) := by
  unfold Msmall lagr
  simp only [of_apply]
  refine Cg.sum _ fun l1 hl1 => ?_
  have hl := mem_range.mp hl1
  exact (((Cg_neg_one_pow l1).mul (Cg_natCast _)).mul (Cg_intCast _)).mul
    (Cg_g0 h2 c2 c3 (by omega) (by have := k1.2; omega))

theorem Cg_Blk (h2 : p ≠ 2) (c2 c3 : ℤ) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (r : Fin p) (i1 k1 : Fin m0) :
    Cg p (Blk m0 K0 p c2 c3 r i1 k1) (∑ l1 ∈ range K0, (-1) ^ l1 *
      (((K0 - 1).choose l1 : ℕ) : ZMod p) * (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) *
      (if (r : ℕ) + 1 < p then 2 ^ ((r : ℕ) + 1) * G1z p c2 c3 l1 k1 else G0z p c2 c3 l1 k1)) := by
  unfold Blk
  by_cases h : (r : ℕ) + 1 < p
  · rw [if_pos h, Matrix.smul_apply, smul_eq_mul]
    refine ((Cg_two.pow _).mul (Cg_B1 h2 c2 c3 hmK hKp i1 k1)).congr ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l1 _ => by rw [if_pos h]; ring
  · rw [if_neg h]
    refine (Cg_Msmall h2 c2 c3 hmK hKp i1 k1).congr ?_
    exact sum_congr rfl fun l1 _ => by rw [if_neg h]

/-- The kernel side of Lemma 5.1. -/
theorem Cg_kron (h2 : p ≠ 2) (c2 c3 : ℤ) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (i1 k1 : Fin m0) (i0 k0 : Fin p) :
    Cg p (kronForm (Vq p) (Blk m0 K0 p c2 c3) (i1, i0) (k1, k0))
      (∑ r ∈ range p, (((p - 1 - r).choose i0 : ℕ) : ZMod p) * (((p - 1 - r).choose k0 : ℕ) : ZMod p) *
        ∑ l1 ∈ range K0, (-1) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ZMod p) *
          (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) *
          (if r + 1 < p then 2 ^ (r + 1) * G1z p c2 c3 l1 k1 else G0z p c2 c3 l1 k1)) := by
  rw [kronForm_apply]
  refine (Cg.sum _ fun r _ => ?_).congr
    (Fin.sum_univ_eq_sum_range (fun r => (((p - 1 - r).choose i0 : ℕ) : ZMod p) *
      (((p - 1 - r).choose k0 : ℕ) : ZMod p) *
        ∑ l1 ∈ range K0, (-1) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ZMod p) *
          (gbinom (-((l1 + 1 : ℕ) : ℤ)) i1 : ZMod p) *
          (if r + 1 < p then 2 ^ (r + 1) * G1z p c2 c3 l1 k1 else G0z p c2 c3 l1 k1)) p)
  rw [Vq_apply, Vq_apply]
  exact ((Cg_natCast _).mul (Cg_natCast _)).mul (Cg_Blk h2 c2 c3 hmK hKp r i1 k1)

/-! ## The determinant -/

omit hp in
theorem det_Blk (m0 K0 p : ℕ) (c2 c3 : ℚ) (r : Fin p) :
    (Blk m0 K0 p c2 c3 r).det = if (r : ℕ) + 1 < p then
      ((2 : ℚ) ^ ((r : ℕ) + 1)) ^ m0 * (B1 m0 K0 c2 c3).det else (Msmall m0 K0 c2 c3).det := by
  unfold Blk
  split_ifs
  · rw [det_smul, Fintype.card_fin]
  · rfl

theorem norm_two (h2 : p ≠ 2) : ‖((2 : ℚ) : ℚ_[p])‖ = 1 := by
  have h1 := Padic.norm_int_le_one (p := p) 2
  have h3 : ¬ ‖((2 : ℤ) : ℚ_[p])‖ < 1 := fun h => by
    have hd := (Padic.norm_intCast_lt_one_iff (p := p) (k := 2)).mp h
    have : p ∣ 2 := by exact_mod_cast hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  push_cast at h1 h3 ⊢
  linarith [not_lt.mp h3]

/-- `‖q‖_p = 1` when `p` exceeds the numerator and the denominator of `q ≠ 0`. -/
theorem norm_rat_eq_one {q : ℚ} (hq : q ≠ 0) (hn : q.num.natAbs < p) (hd : q.den < p) :
    ‖(q : ℚ_[p])‖ = 1 := by
  have hnum : ‖((q.num : ℤ) : ℚ_[p])‖ = 1 := by
    have h1 := Padic.norm_int_le_one (p := p) q.num
    have h3 : ¬ ‖((q.num : ℤ) : ℚ_[p])‖ < 1 := fun h => by
      have hdv := (Padic.norm_intCast_lt_one_iff (p := p) (k := q.num)).mp h
      have h' : p ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hdv
      have hpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
      exact absurd (Nat.le_of_dvd hpos h') (by omega)
    linarith [not_lt.mp h3]
  have hden : ‖((q.den : ℕ) : ℚ_[p])‖ = 1 := by
    have h1 := Padic.norm_int_le_one (p := p) q.den
    have h3 : ¬ ‖(((q.den : ℤ)) : ℚ_[p])‖ < 1 := fun h => by
      have hdv := (Padic.norm_intCast_lt_one_iff (p := p) (k := q.den)).mp h
      have h' : p ∣ q.den := by exact_mod_cast hdv
      exact absurd (Nat.le_of_dvd q.den_pos h') (by omega)
    push_cast at h1 h3
    linarith [not_lt.mp h3]
  have e : (q : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) / ((q.den : ℕ) : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    rfl
  rw [e, norm_div, hnum, hden, div_one]

/-- **Lemma 5.1**, determinant form: if both reduced blocks have `p`-adic unit determinants, then
`det ℳ ≠ 0`. -/
theorem Mbig_det_ne_zero (hodd : Odd p) (h2 : p ≠ 2) {m0 K0 : ℕ} (hmK : m0 ≤ K0) (hKp : K0 < p)
    (c1 c2 c3 ξ : ℤ) (hB : ‖(((B1 m0 K0 c2 c3).det : ℚ) : ℚ_[p])‖ = 1)
    (hS : ‖(((Msmall m0 K0 c2 c3).det : ℚ) : ℚ_[p])‖ = 1) :
    (Mbig (m0 * p) (K0 * p) c1 c2 c3 ξ).det ≠ 0 := by
  intro h0
  set Q : Matrix (Fin m0 × Fin p) (Fin m0 × Fin p) ℚ :=
    (((p : ℚ) ^ 2) • Mbig (m0 * p) (K0 * p) c1 c2 c3 ξ).submatrix finProdFinEquiv finProdFinEquiv
    with hQdef
  set R : Matrix (Fin m0 × Fin p) (Fin m0 × Fin p) ℚ := kronForm (Vq p) (Blk m0 K0 p c2 c3)
    with hRdef
  have hQc : ∀ x y : Fin m0 × Fin p, Cg p (Q x y) _ := fun x y => by
    rw [hQdef, submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    exact entry_Cg hodd h2 hmK hKp c1 c2 c3 ξ x.1 y.1 x.2 y.2
  have hRc : ∀ x y : Fin m0 × Fin p, Cg p (R x y) _ := fun x y => by
    rw [hRdef]
    exact Cg_kron h2 c2 c3 hmK hKp x.1 y.1 x.2 y.2
  have hQR : ∀ x y, ‖((Q x y - R x y : ℚ) : ℚ_[p])‖ < 1 := fun x y =>
    norm_sub_lt_one_of_rd (hQc x y).1 (hRc x y).1 (by rw [(hQc x y).2, (hRc x y).2])
  have hdet := det_sub_norm_lt_one Q R (fun x y => (hQc x y).1) (fun x y => (hRc x y).1) hQR
  have hQdet : Q.det = 0 := by
    rw [hQdef, det_submatrix_equiv_self, det_smul, h0, mul_zero]
  have hRdet : ‖((R.det : ℚ) : ℚ_[p])‖ = 1 := by
    rw [hRdef, det_kronForm, pow_mul, det_Vq_sq, one_pow, one_mul, Rat.cast_prod, norm_prod]
    refine prod_eq_one fun r _ => ?_
    rw [det_Blk]
    split_ifs
    · rw [Rat.cast_mul, norm_mul, hB, Rat.cast_pow, Rat.cast_pow, norm_pow, norm_pow, norm_two h2]
      simp
    · exact hS
  rw [hQdet, zero_sub, Rat.cast_neg, norm_neg, hRdet] at hdet
  exact lt_irrefl _ hdet

end entry

end FourNum.NV
