module

public import Mathlib
public import HexagonProofs.Zeta3Main
public import HexagonProofs.B0Cert

@[expose] public section

/-!
# Lemma 4: from the entrywise congruence to the determinant congruence

The paper proves Lemma 4 in two parts.
* **Entrywise congruence (Steps 1–2):** every entry of `p³ L^{(p,8p)}(X₀)` is `p`-integral, and
  `p³ L_{(i₁,i₀),(k₁,k₀)}(X₀) ≡ c₃ Σ_{ℓ₀} V_{ℓ₀,i₀} V_{ℓ₀,k₀} B^{(ℓ₀)}_{i₁,k₁} (mod p)`.
  This is `EntryCongr`; it is the only part of Lemma 4 still taken as a hypothesis.
* **Assembly (Step 3):** the right-hand side is `(1 ⊗ V)ᵀ · diag(c₃B^{(ℓ₀)}) · (1 ⊗ V)`,
  `det V = ±1`, and a determinant of `p`-integral matrices is determined modulo `p` by its entries
  modulo `p`. This file proves the assembly: `lemma4_of_entryCongr : EntryCongr → Lemma4Statement`.

`EntryCongr` was checked exactly, for all `(8p)²` entries, at `p = 11` and `p = 13`
(`certificates/z3alg.c`, mode `lem4e`).
-/

namespace Zeta3

open Matrix Finset Polynomial
open scoped Kronecker

/-! ## The Kronecker structure -/

section kron
variable {R : Type*} [CommRing R] {m0 p : ℕ}

/-- `(1 ⊗ V)ᵀ · diag(B_ℓ) · (1 ⊗ V)`, indexed by pairs `(i₁, i₀)`. -/
def kronForm (V : Matrix (Fin p) (Fin p) R) (B : Fin p → Matrix (Fin m0) (Fin m0) R) :
    Matrix (Fin m0 × Fin p) (Fin m0 × Fin p) R :=
  ((1 : Matrix (Fin m0) (Fin m0) R) ⊗ₖ V)ᵀ * blockDiagonal B * ((1 : Matrix (Fin m0) (Fin m0) R) ⊗ₖ V)

theorem kronForm_apply (V : Matrix (Fin p) (Fin p) R) (B : Fin p → Matrix (Fin m0) (Fin m0) R)
    (i1 k1 : Fin m0) (i0 k0 : Fin p) :
    kronForm V B (i1, i0) (k1, k0) = ∑ ℓ, V ℓ i0 * V ℓ k0 * B ℓ i1 k1 := by
  show (((1 : Matrix (Fin m0) (Fin m0) R) ⊗ₖ V)ᵀ * blockDiagonal B *
    ((1 : Matrix (Fin m0) (Fin m0) R) ⊗ₖ V)) (i1, i0) (k1, k0) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.blockDiagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ring
theorem det_kronForm (V : Matrix (Fin p) (Fin p) R) (B : Fin p → Matrix (Fin m0) (Fin m0) R) :
    (kronForm V B).det = V.det ^ (2 * m0) * ∏ ℓ, (B ℓ).det := by
  rw [kronForm, det_mul, det_mul, det_transpose, det_blockDiagonal, det_kronecker]
  simp
  ring

end kron

/-! ## The matrix `V` -/

/-- The Pascal matrix `binom(r, s)`. -/
def pascal (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := of fun r s => (((r : ℕ).choose s : ℕ) : ℚ)

theorem det_pascal (n : ℕ) : (pascal n).det = 1 := by
  rw [det_of_isLowerTriangular _ ?_]
  · simp [pascal]
  · intro i j h
    rw [OrderDual.toDual_lt_toDual] at h
    simp [pascal, Nat.choose_eq_zero_of_lt (show (i : ℕ) < j from h)]

/-- `V_{ℓ,s} = binom(p - 1 - ℓ, s)`; the index `ℓ : Fin p` stands for `ℓ₀ = ℓ + 1`. -/
def Vq (p : ℕ) : Matrix (Fin p) (Fin p) ℚ := (pascal p).submatrix (Fin.revPerm : Equiv.Perm (Fin p)) id

theorem Vq_apply (p : ℕ) (ℓ s : Fin p) : Vq p ℓ s = (((p - 1 - (ℓ : ℕ)).choose s : ℕ) : ℚ) := by
  have h : p - ((ℓ : ℕ) + 1) = p - 1 - ℓ := by omega
  simp [Vq, pascal, Fin.val_rev, h]

theorem det_Vq_sq (p : ℕ) : (Vq p).det ^ 2 = 1 := by
  rw [Vq, det_permute, det_pascal, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin p))) with h | h <;>
    simp [h]

/-! ## The blocks -/

/-- `B^{(ℓ₀)}` with `ℓ₀ = ℓ + 1`: `B⁽⁰⁾(8,1)` for `ℓ₀ < p` and `B⁽⁰⁾(8,2)` for `ℓ₀ = p`. -/
def Bblk (p : ℕ) (ℓ : Fin p) : Matrix (Fin 8) (Fin 8) ℚ :=
  if (ℓ : ℕ) + 1 < p then B0 8 1 else B0 8 2

theorem prod_det_Bblk (p : ℕ) (hp : 0 < p) (c3 : ℚ) :
    ∏ ℓ : Fin p, (c3 • Bblk p ℓ).det = c3 ^ (8 * p) * (B0 8 1).det ^ (p - 1) * (B0 8 2).det := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_castSucc]
  simp only [det_smul, Fintype.card_fin, Bblk, Fin.val_castSucc, Fin.val_last]
  simp [Finset.prod_const]
  ring

set_option maxRecDepth 200000 in
theorem B0_8_1_den : ∀ i k : Fin 8, (B0 8 1 i k).den ∣ 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 3 := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem B0_8_2_den : ∀ i k : Fin 8, (B0 8 2 i k).den ∣ 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 3 := by
  decide +kernel

/-! ## `p`-integral rationals and determinants modulo `p` -/

section padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- The ring of `p`-integral rationals. -/
noncomputable def pIntRing (p : ℕ) [Fact p.Prime] : Subring ℚ := (PadicInt.subring p).comap (Rat.castHom ℚ_[p])

theorem mem_pIntRing {q : ℚ} : q ∈ pIntRing p ↔ ‖(q : ℚ_[p])‖ ≤ 1 := Iff.rfl

theorem not_dvd_D (h9 : 9 < p) : ¬ p ∣ 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 3 := by
  intro h
  have hpr := hp.out
  rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega

theorem Bblk_mem (h9 : 9 < p) (ℓ : Fin p) (i k : Fin 8) : Bblk p ℓ i k ∈ pIntRing p := by
  rw [mem_pIntRing]
  apply Padic.norm_rat_le_one
  intro hd
  apply not_dvd_D h9
  unfold Bblk at hd
  split_ifs at hd
  · exact hd.trans (B0_8_1_den i k)
  · exact hd.trans (B0_8_2_den i k)

/-- The lift of a `p`-integral rational matrix to `ℤ_[p]`. -/
noncomputable def liftZp {n : Type*} (Q : Matrix n n ℚ) (hQ : ∀ i j, ‖((Q i j : ℚ) : ℚ_[p])‖ ≤ 1) :
    Matrix n n ℤ_[p] :=
  of fun i j => ⟨(Q i j : ℚ_[p]), hQ i j⟩

theorem det_lift {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℚ)
    (hQ : ∀ i j, ‖((Q i j : ℚ) : ℚ_[p])‖ ≤ 1) :
    (((liftZp Q hQ).det : ℤ_[p]) : ℚ_[p]) = ((Q.det : ℚ) : ℚ_[p]) := by
  show algebraMap ℤ_[p] ℚ_[p] (liftZp Q hQ).det = Rat.castHom ℚ_[p] Q.det
  rw [RingHom.map_det, RingHom.map_det]
  rfl

theorem toZMod_lift_eq {n : Type*} (Q R : Matrix n n ℚ)
    (hQ : ∀ i j, ‖((Q i j : ℚ) : ℚ_[p])‖ ≤ 1) (hR : ∀ i j, ‖((R i j : ℚ) : ℚ_[p])‖ ≤ 1)
    (i j : n) (h : ‖((Q i j - R i j : ℚ) : ℚ_[p])‖ < 1) :
    PadicInt.toZMod (liftZp Q hQ i j) = PadicInt.toZMod (liftZp R hR i j) := by
  have hmem : liftZp Q hQ i j - liftZp R hR i j ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
      PadicInt.norm_def, PadicInt.coe_sub]
    push_cast at h
    exact h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  exact hmem

/-- Determinants of `p`-integral matrices that agree entrywise modulo `p` agree modulo `p`. -/
theorem det_sub_norm_lt_one {n : Type*} [Fintype n] [DecidableEq n] (Q R : Matrix n n ℚ)
    (hQ : ∀ i j, ‖((Q i j : ℚ) : ℚ_[p])‖ ≤ 1) (hR : ∀ i j, ‖((R i j : ℚ) : ℚ_[p])‖ ≤ 1)
    (hQR : ∀ i j, ‖((Q i j - R i j : ℚ) : ℚ_[p])‖ < 1) :
    ‖((Q.det - R.det : ℚ) : ℚ_[p])‖ < 1 := by
  have key : (liftZp Q hQ).det - (liftZp R hR).det ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, RingHom.map_det, RingHom.map_det, sub_eq_zero]
    congr 1
    ext i j
    exact toZMod_lift_eq Q R hQ hR i j (hQR i j)
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
    PadicInt.norm_def, PadicInt.coe_sub, det_lift Q hQ, det_lift R hR] at key
  rw [Rat.cast_sub]
  exact key
theorem val_of_norm_lt_one (q : ℚ) (h : ‖(q : ℚ_[p])‖ < 1) : q = 0 ∨ 1 ≤ padicValRat p q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · right
    rw [Padic.eq_padicNorm] at h
    simp only [padicNorm, hq, ite_false] at h
    by_contra hv
    push Not at hv
    have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (-padicValRat p q) :=
      one_le_zpow₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
    have h2 : ((1 : ℚ) : ℝ) ≤ (((p : ℚ) ^ (-padicValRat p q) : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 h
    linarith

end padic

/-! ## The entrywise congruence and the assembly -/

/-- Entry `(i, k)` of `p³ L^{(p,8p)}(X₀)`. -/
noncomputable def Lent (c : Coeffs) (p : ℕ) (X0 : ℤ) (i k : Fin (8 * p)) : ℚ :=
  (p : ℚ) ^ 3 * (Lmat c p (8 * p) i k).eval (X0 : ℚ)

/-- `c₃ Σ_{ℓ₀=1}^{p} V_{ℓ₀,i₀} V_{ℓ₀,k₀} B^{(ℓ₀)}_{i₁,k₁}`. -/
def Rent (c : Coeffs) (p : ℕ) (i1 k1 : Fin 8) (i0 k0 : Fin p) : ℚ :=
  c.c3 * ∑ ℓ : Fin p, Vq p ℓ i0 * Vq p ℓ k0 * Bblk p ℓ i1 k1

/-- **Steps 1–2 of Lemma 4** (entrywise): for `i = i₁p + i₀`, `k = k₁p + k₀`, the entry
`p³ L_{i,k}(X₀)` is `p`-integral and congruent to `c₃ Σ_{ℓ₀} V_{ℓ₀,i₀} V_{ℓ₀,k₀} B^{(ℓ₀)}_{i₁,k₁}`
modulo `p`. (`finProdFinEquiv (i₁, i₀) = i₀ + p i₁`.) -/
def EntryCongr : Prop :=
  ∀ (c : Coeffs) (p : ℕ) [Fact p.Prime], 9 < p → ∀ (X0 : ℤ) (i1 k1 : Fin 8) (i0 k0 : Fin p),
    ‖((Lent c p X0 (finProdFinEquiv (i1, i0)) (finProdFinEquiv (k1, k0)) : ℚ) : ℚ_[p])‖ ≤ 1 ∧
    ‖((Lent c p X0 (finProdFinEquiv (i1, i0)) (finProdFinEquiv (k1, k0)) -
        Rent c p i1 k1 i0 k0 : ℚ) : ℚ_[p])‖ < 1

/-- **Step 3 of Lemma 4** (assembly): the entrywise congruence implies Lemma 4. -/
theorem lemma4_of_entryCongr (h : EntryCongr) : Lemma4Statement := by
  intro c p hp h9 X0
  have := Fact.mk hp
  set Q : Matrix (Fin 8 × Fin p) (Fin 8 × Fin p) ℚ :=
    of fun x y => Lent c p X0 (finProdFinEquiv x) (finProdFinEquiv y) with hQdef
  set R : Matrix (Fin 8 × Fin p) (Fin 8 × Fin p) ℚ :=
    kronForm (Vq p) (fun ℓ => (c.c3 : ℚ) • Bblk p ℓ) with hRdef
  have hRent : ∀ x y, R x y = Rent c p x.1 y.1 x.2 y.2 := by
    rintro ⟨i1, i0⟩ ⟨k1, k0⟩
    simp only [hRdef, kronForm_apply, Rent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ : ∀ x y, ‖((Q x y : ℚ) : ℚ_[p])‖ ≤ 1 := fun x y => (h c p h9 X0 x.1 y.1 x.2 y.2).1
  have hR : ∀ x y, ‖((R x y : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro x y
    rw [← mem_pIntRing, hRent, Rent]
    refine mul_mem (intCast_mem _ _) (sum_mem fun ℓ _ => mul_mem (mul_mem ?_ ?_) (Bblk_mem h9 _ _ _))
    · rw [Vq_apply]; exact natCast_mem _ _
    · rw [Vq_apply]; exact natCast_mem _ _
  have hQR : ∀ x y, ‖((Q x y - R x y : ℚ) : ℚ_[p])‖ < 1 := by
    intro x y
    rw [hRent]
    exact (h c p h9 X0 x.1 y.1 x.2 y.2).2
  have hdet := det_sub_norm_lt_one Q R hQ hR hQR
  have hQdet : Q.det = (p : ℚ) ^ (3 * (8 * p)) * (Lmat c p (8 * p)).det.eval (X0 : ℚ) := by
    have e1 : Q = (((p : ℚ) ^ 3) • (Lmat c p (8 * p)).map (eval (X0 : ℚ))).submatrix
        finProdFinEquiv finProdFinEquiv := by
      ext x y
      simp [hQdef, Lent]
    rw [e1, det_submatrix_equiv_self, det_smul, Fintype.card_fin, ← pow_mul]
    congr 1
    rw [← coe_evalRingHom, RingHom.map_det]
    rfl
  have hRdet : R.det = (c.c3 : ℚ) ^ (8 * p) * (B0 8 1).det ^ (p - 1) * (B0 8 2).det := by
    rw [hRdef, det_kronForm, prod_det_Bblk p hp.pos, pow_mul, det_Vq_sq, one_pow, one_mul]
  rw [hQdet, hRdet] at hdet
  exact val_of_norm_lt_one _ hdet

/-! ## Main theorem with the refined input -/

/-- The inputs of the proof that are not yet formalized, with Lemma 4 reduced to its entrywise
part. -/
structure InputsRefined : Prop where
  den : ∀ c : Coeffs, DenomBound c
  anal : ∀ c : Coeffs, AnalyticBound c
  entry : EntryCongr

/-- **Main theorem**, from the refined inputs. -/
theorem main_refined (H : InputsRefined) :
    LinearIndependent ℚ ![(1 : ℝ), Real.pi ^ 2, zeta3] :=
  main ⟨H.den, H.anal, lemma4_of_entryCongr H.entry⟩

end Zeta3
