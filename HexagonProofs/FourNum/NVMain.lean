module

public import Mathlib
public import HexagonProofs.FourNum.NVEntry
public import HexagonProofs.FourNum.Main

@[expose] public section

/-!
# NonVanishing, part 6: assembly

1. `𝒩^{(K)}_m(2; c; u)` over `ℝ` is the image of the same matrix over `ℚ`, and its entries are
   given by the closed form `Nclosed` (`Nfun_closed`).
2. Over `ℚ`, `𝒩 = T · ℳ` with the explicit anti-triangular matrix
   `T_{j,i} = C(K, d-i) / C(K-1, d)` for `i ≤ d = m-1-j` (Chu–Vandermonde), so `det T ≠ 0`.
3. Lemma 5.1 (`Mbig_det_ne_zero`) and Lemma 5.2(1) (`blocks_ne_zero`) give `det ℳ ≠ 0` for all
   large primes, hence **`NonVanishing`**.
-/

namespace FourNum.NV

open Finset Zeta3 Matrix Filter

/-! ## 1. Casting `ℚ → ℝ` -/

theorem Tsum_cast (c1 c2 c3 : ℚ) (ℓ : ℕ) :
    ((Tsum (2 : ℚ) c1 c2 c3 ℓ : ℚ) : ℝ) = Tsum (2 : ℝ) c1 c2 c3 ℓ := by
  unfold Tsum
  push_cast
  rfl

theorem qc_cast (ℓ k r : ℕ) : ((qc ℓ k r : ℚ) : ℝ) = (qc ℓ k r : ℝ) := by
  unfold qc
  push_cast
  rfl

theorem dcoef_cast (r j : ℕ) : ((dcoef r j : ℚ) : ℝ) = (dcoef r j : ℝ) := by
  unfold dcoef
  push_cast
  rfl

theorem m0val_cast (x : ℚ) (r : ℕ) : ((m0val x r : ℚ) : ℝ) = m0val (x : ℝ) r := by
  cases r <;> simp [m0val]

theorem m1val_cast (x : ℚ) (r : ℕ) : ((m1val x r : ℚ) : ℝ) = m1val (x : ℝ) r := by
  cases r <;> simp [m1val]

theorem Nclosed_cast (c1 c2 c3 ξ : ℤ) (ℓ k : ℕ) :
    ((Nclosed (2 : ℚ) c1 c2 c3 ξ ℓ k : ℚ) : ℝ) = Nclosed (2 : ℝ) c1 c2 c3 ξ ℓ k := by
  unfold Nclosed
  push_cast [Tsum_cast, qc_cast, dcoef_cast, m0val_cast, m1val_cast]
  rfl

theorem Nmat_closed {F : Type*} [Field F] [CharZero F] (c1 c2 c3 ξ : F) (m K : ℕ) :
    Nmat (2 : F) c1 c2 c3 m K ξ = of fun (j k : Fin m) => ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
      (-1 : F) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : F) *
        Nclosed (2 : F) c1 c2 c3 ξ ℓ (k : ℕ) := by
  ext j k
  simp only [Nmat, of_apply]
  exact sum_congr rfl fun ℓ hℓ => by rw [Nfun_closed _ _ _ _ _ (mem_Ico.mp hℓ).1]

theorem Ndet_eq_cast (m K : ℕ) (c1 c2 c3 u : ℤ) :
    Ndet m K c1 c2 c3 u = (((Nmat (2 : ℚ) c1 c2 c3 m K u).det : ℚ) : ℝ) := by
  rw [Ndet, ← Rat.coe_castHom, RingHom.map_det]
  congr 1
  rw [Nmat_closed, Nmat_closed]
  ext j k
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Rat.coe_castHom]
  push_cast [Nclosed_cast]
  rfl

/-! ## 2. The change of basis `𝒩 = T ℳ` -/

/-- `T_{j,i} = C(K, d-i)/C(K-1, d)` for `i ≤ d = m-1-j`, else `0`. -/
def Tlink (m K : ℕ) : Matrix (Fin m) (Fin m) ℚ := of fun j i =>
  if (i : ℕ) ≤ m - 1 - j then ((K.choose (m - 1 - j - i) : ℕ) : ℚ) / ((K - 1).choose (m - 1 - j) : ℕ)
  else 0

/-- Chu–Vandermonde: `C(K-1-l, d) = ∑_{i≤d} binom(-(l+1), i) C(K, d-i)`. -/
theorem vandermonde_lagr {K l : ℕ} (hl : l < K) (d : ℕ) :
    (((K - 1 - l).choose d : ℕ) : ℤ) =
      ∑ i ∈ range (d + 1), gbinom (-((l + 1 : ℕ) : ℤ)) i * ((K.choose (d - i) : ℕ) : ℤ) := by
  have e : ((K - 1 - l : ℕ) : ℤ) = -((l + 1 : ℕ) : ℤ) + (K : ℤ) := by push_cast; omega
  rw [← Ring.choose_natCast, e, Ring.add_choose_eq _ (Commute.all _ _),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [gbinom_eq_choose, Ring.choose_natCast]

theorem choose_swap (n l d : ℕ) :
    n.choose l * (n - l).choose d = n.choose d * (n - d).choose l := by
  by_cases h : l + d ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := l + d) (s := l) (Nat.le_add_right l d)
    have h2 := Nat.choose_mul (n := n) (k := l + d) (s := d) (Nat.le_add_left d l)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · have hl : n.choose l * (n - l).choose d = 0 := by
      rcases Nat.lt_or_ge n l with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h', zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - l < d), mul_zero]
    have hd : n.choose d * (n - d).choose l = 0 := by
      rcases Nat.lt_or_ge n d with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h', zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - d < l), mul_zero]
    rw [hl, hd]

/-- The coefficient identity behind `𝒩 = T ℳ`. -/
theorem T_coef {m K : ℕ} (hmK : m ≤ K) (j : Fin m) {l : ℕ} (hl : l < K) :
    (((K - 1).choose l : ℕ) : ℚ) * ∑ i : Fin m, Tlink m K j i * (gbinom (-((l + 1 : ℕ) : ℤ)) i : ℚ) =
      (((j : ℕ) + (K - m)).choose l : ℕ) := by
  have hj := j.2
  set d := m - 1 - (j : ℕ) with hd
  have hdm : d + 1 ≤ m := by omega
  have hsum : ∑ i : Fin m, Tlink m K j i * (gbinom (-((l + 1 : ℕ) : ℤ)) i : ℚ) =
      (∑ i ∈ range (d + 1), (gbinom (-((l + 1 : ℕ) : ℤ)) i : ℚ) * ((K.choose (d - i) : ℕ) : ℚ)) /
        ((K - 1).choose d : ℕ) := by
    simp only [Tlink, of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => (if i ≤ d then ((K.choose (d - i) : ℕ) : ℚ) /
      ((K - 1).choose d : ℕ) else 0) * (gbinom (-((l + 1 : ℕ) : ℤ)) i : ℚ)) m]
    · simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      have hf : (range m).filter (fun i => i ≤ d) = range (d + 1) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [hf, sum_div]
      exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hV := vandermonde_lagr hl d
  have hV' : (∑ i ∈ range (d + 1), (gbinom (-((l + 1 : ℕ) : ℤ)) i : ℚ) * ((K.choose (d - i) : ℕ) : ℚ)) =
      (((K - 1 - l).choose d : ℕ) : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hV
    push_cast at this ⊢
    rw [this]
  rw [hV']
  have hne : (((K - 1).choose d : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hsw := choose_swap (K - 1) l d
  have ha : K - 1 - d = (j : ℕ) + (K - m) := by omega
  rw [ha] at hsw
  have hsw' : (((K - 1).choose l : ℕ) : ℚ) * (((K - 1 - l).choose d : ℕ) : ℚ) =
      (((K - 1).choose d : ℕ) : ℚ) * ((((j : ℕ) + (K - m)).choose l : ℕ) : ℚ) := by
    exact_mod_cast hsw
  field_simp
  linear_combination hsw'

theorem Nmat_eq_T_mul {m K : ℕ} (hmK : m ≤ K) (c1 c2 c3 u : ℤ) :
    Nmat (2 : ℚ) c1 c2 c3 m K u = Tlink m K * Mbig m K c1 c2 c3 u := by
  rw [Nmat_closed]
  ext j k
  have hj := j.2
  simp only [of_apply, Matrix.mul_apply, Mbig, lagr, Finset.mul_sum]
  rw [sum_comm]
  -- left side: reindex `ℓ = l + 1` and extend to `l < K`
  have hL : ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2), (-1 : ℚ) ^ (ℓ - 1) *
      ((((j : ℕ) + (K - m)).choose (ℓ - 1) : ℕ) : ℚ) * Nclosed (2 : ℚ) c1 c2 c3 u ℓ k =
      ∑ l ∈ range K, (-1 : ℚ) ^ l * ((((j : ℕ) + (K - m)).choose l : ℕ) : ℚ) *
        Nclosed (2 : ℚ) c1 c2 c3 u (l + 1) k := by
    rw [sum_Ico_eq_sum_range]
    have e : (j : ℕ) + (K - m) + 2 - 1 = (j : ℕ) + (K - m) + 1 := by omega
    rw [e]
    have e2 : ∀ l ∈ range ((j : ℕ) + (K - m) + 1), (-1 : ℚ) ^ (1 + l - 1) *
        ((((j : ℕ) + (K - m)).choose (1 + l - 1) : ℕ) : ℚ) * Nclosed (2 : ℚ) c1 c2 c3 u (1 + l) k =
        (-1 : ℚ) ^ l * ((((j : ℕ) + (K - m)).choose l : ℕ) : ℚ) *
          Nclosed (2 : ℚ) c1 c2 c3 u (l + 1) k := fun l _ => by
      rw [Nat.add_sub_cancel_left, Nat.add_comm 1 l]
    rw [sum_congr rfl e2]
    refine sum_subset (fun l hl => by simp only [mem_range] at hl ⊢; omega) fun l _ hl => ?_
    simp only [mem_range, not_lt] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
  rw [hL]
  refine sum_congr rfl fun l hl => ?_
  have hc := T_coef hmK j (mem_range.mp hl)
  rw [← hc, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem det_Tmat_ne_zero {m K : ℕ} (hmK : m ≤ K) : (Tlink m K).det ≠ 0 := by
  have hT : ((Tlink m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id).det =
      ∏ i : Fin m, (Tlink m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id i i := by
    refine det_of_isLowerTriangular _ fun a b hab => ?_
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [submatrix_apply, id, Tlink, of_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [if_neg]
    have := Fin.lt_def.mp hab'
    have := b.2
    omega
  rw [det_permute] at hT
  intro h0
  rw [h0, mul_zero] at hT
  refine (prod_ne_zero_iff.mpr fun i _ => ?_) hT.symm
  have hi := i.2
  simp only [submatrix_apply, id, Tlink, of_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [if_pos (by omega)]
  have h1 : ((K.choose (m - 1 - (m - (i + 1)) - i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : (((K - 1).choose (m - 1 - (m - (i + 1))) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  exact div_ne_zero h1 h2

/-! ## 3. Assembly -/

/-- If both reduced blocks are nonsingular, `det 𝒩^{(K₀p)}_{m₀p}(u) ≠ 0` for all large primes. -/
theorem Ndet_ne_zero_of_blocks {m0 K0 : ℕ} (hmK : m0 ≤ K0) (c1 c2 c3 u : ℤ)
    (hS : (Msmall m0 K0 c2 c3).det ≠ 0) (hB : (B1 m0 K0 c2 c3).det ≠ 0) :
    ∀ᶠ p in atTop, Nat.Prime p → Ndet (m0 * p) (K0 * p) c1 c2 c3 u ≠ 0 := by
  refine eventually_atTop.mpr ⟨K0 + 3 + (Msmall m0 K0 c2 c3).det.num.natAbs +
    (Msmall m0 K0 c2 c3).det.den + (B1 m0 K0 c2 c3).det.num.natAbs + (B1 m0 K0 c2 c3).det.den,
    fun p hpN hpp => ?_⟩
  have : Fact p.Prime := ⟨hpp⟩
  have h2 : p ≠ 2 := by omega
  have hodd : Odd p := hpp.odd_of_ne_two h2
  have hM := Mbig_det_ne_zero (p := p) hodd h2 hmK (by omega) c1 c2 c3 u
    (norm_rat_eq_one hB (by omega) (by omega)) (norm_rat_eq_one hS (by omega) (by omega))
  rw [Ndet_eq_cast, Nmat_eq_T_mul (Nat.mul_le_mul_right p hmK), det_mul]
  exact_mod_cast mul_ne_zero (det_Tmat_ne_zero (Nat.mul_le_mul_right p hmK)) hM

end FourNum.NV

namespace FourNum

/-- **NonVanishing** (Lemma 5.1 + Lemma 5.2(1)), proved. -/
theorem nonVanishing : NonVanishing := by
  intro c1 c2 c3 u hc
  have hc' : (c2 : ℚ) ≠ 0 ∨ (c3 : ℚ) ≠ 0 :=
    hc.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)
  rcases NV.blocks_ne_zero c2 c3 hc' with ⟨hS, hB⟩ | ⟨hS, hB⟩
  · exact ⟨shape67, by simp, NV.Ndet_ne_zero_of_blocks (by simp [shape67]) c1 c2 c3 u hS hB⟩
  · exact ⟨shape78, by simp, NV.Ndet_ne_zero_of_blocks (by simp [shape78]) c1 c2 c3 u hS hB⟩

/-- The Phase-1A inputs that remain hypotheses: the denominator and analytic bounds.
(`NonVanishing` is now the theorem `nonVanishing`.) -/
structure Phase1InputsAB : Prop where
  denom67 : DenomBound shape67 (142846 / 100000)
  denom78 : DenomBound shape78 (139639 / 100000)
  analytic67 : AnalyticBound shape67 (-1448 / 1000)
  analytic78 : AnalyticBound shape78 (-1417 / 1000)

/-- **Theorem A(1), qualitative part**, with `NonVanishing` discharged: only the denominator and
analytic bounds remain as hypotheses. -/
theorem linearIndependent_of_AB (h : Phase1InputsAB) :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] :=
  linearIndependent_one_log2_log2sq_pisq
    ⟨h.denom67, h.denom78, h.analytic67, h.analytic78, nonVanishing⟩

end FourNum
