module

public import Mathlib
public import HexagonProofs.FourNum.CertA2

@[expose] public section

/-!
# NonVanishing, part 1: the resultant certificates (Lemma 5.2(1))

Integer polynomials are coefficient lists (low to high).  We check the four Bézout identities
`U · F + V · G = C` of `CertA2.lean` exactly (by kernel evaluation of list arithmetic over `ℤ`)
and deduce: for `(a, b) ≠ (0, 0)` the homogenizations of `P₆₇ Q₆₇` (degree `6`) and of
`P₇₈ Q₇₈` (degree `7`) do not both vanish at `(a, b)`.
-/

namespace FourNum.NV

open FourNum.Certificates.NonVanishingA2

/-! ## List polynomials -/

/-- Evaluation of a coefficient list `[c₀, c₁, …]` at `t`. -/
def leval {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | a :: l, t => (a : R) + t * leval l t

def ladd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: ladd l m

def lsmul (a : ℤ) (l : List ℤ) : List ℤ := l.map (a * ·)

def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => ladd (lsmul a m) (0 :: lmul l m)

section eval
variable {R : Type*} [CommRing R]

theorem leval_ladd (l m : List ℤ) (t : R) : leval (ladd l m) t = leval l t + leval m t := by
  induction l generalizing m with
  | nil => simp [ladd, leval]
  | cons a l ih =>
    cases m with
    | nil => simp [ladd, leval]
    | cons b m => simp only [ladd, leval, ih]; push_cast; ring

theorem leval_lsmul (a : ℤ) (l : List ℤ) (t : R) : leval (lsmul a l) t = a * leval l t := by
  induction l with
  | nil => simp [lsmul, leval]
  | cons b l ih =>
    simp only [lsmul, List.map_cons, leval] at ih ⊢
    rw [ih]; push_cast; ring

theorem leval_lmul (l m : List ℤ) (t : R) : leval (lmul l m) t = leval l t * leval m t := by
  induction l with
  | nil => simp [lmul, leval]
  | cons a l ih =>
    simp only [lmul, leval_ladd, leval_lsmul, leval, ih]; push_cast; ring

/-- `l` is the constant list `c` (up to trailing zeros). -/
def isConst (l : List ℤ) (c : ℤ) : Bool := l.headD 0 == c && l.tail.all (· == 0)

theorem leval_of_all_zero (l : List ℤ) (h : l.all (· == 0) = true) (t : R) : leval l t = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [leval, h.1, ih h.2]

theorem leval_of_isConst {l : List ℤ} {c : ℤ} (h : isConst l c = true) (t : R) :
    leval l t = c := by
  cases l with
  | nil =>
    simp only [isConst, List.headD_nil, List.tail_nil, List.all_nil, Bool.and_true,
      beq_iff_eq] at h
    simp [leval, ← h]
  | cons a l =>
    simp only [isConst, List.headD_cons, List.tail_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [leval, h.1, leval_of_all_zero l h.2]

/-- Homogenization of degree `d`: `∑ cᵢ bⁱ a^{d-i}`. -/
def lhom : List ℤ → ℕ → R → R → R
  | [], _, _, _ => 0
  | c :: l, d, a, b => (c : R) * a ^ d + b * lhom l (d - 1) a b

end eval

theorem lhom_eq {F : Type*} [Field F] (l : List ℤ) (d : ℕ) (hl : l.length ≤ d + 1) {a : F}
    (ha : a ≠ 0) (b : F) : lhom l d a b = a ^ d * leval l (b / a) := by
  induction l generalizing d with
  | nil => simp [lhom, leval]
  | cons c l ih =>
    cases l with
    | nil => simp [lhom, leval, mul_comm]
    | cons c' l' =>
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at hl; omega⟩
      simp only [lhom, leval, Nat.add_sub_cancel] at ih ⊢
      rw [ih d' (by simpa using hl)]
      field_simp
      ring

theorem lhom_zero {R : Type*} [CommRing R] (l : List ℤ) (d : ℕ) (hl : l.length = d + 1) (b : R) :
    lhom l d 0 b = (l.getLast (by rintro rfl; simp at hl) : R) * b ^ d := by
  induction l generalizing d with
  | nil => simp at hl
  | cons c l ih =>
    cases l with
    | nil =>
      simp at hl; subst hl
      simp [lhom]
    | cons c' l' =>
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at hl; omega⟩
      show (c : R) * 0 ^ (d' + 1) + b * lhom (c' :: l') (d' + 1 - 1) 0 b = _
      rw [Nat.add_sub_cancel, ih d' (by simpa using hl), List.getLast_cons_cons]
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        mul_zero, zero_add]
      ring

/-! ## The certificates -/

set_option maxRecDepth 100000 in
theorem cert_lengths : P_6_7.length = 7 ∧ Q_6_7.length = 7 ∧ P_7_8.length = 8 ∧
    Q_7_8.length = 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_last : P_6_7.getLast? ≠ some 0 ∧ Q_6_7.getLast? ≠ some 0 ∧
    P_7_8.getLast? ≠ some 0 ∧ Q_7_8.getLast? ≠ some 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem bez_PP : isConst (ladd (lmul bez_67_78_P1_P2_U P_6_7) (lmul bez_67_78_P1_P2_V P_7_8))
    bez_67_78_P1_P2_C = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bez_PQ : isConst (ladd (lmul bez_67_78_P1_Q2_U P_6_7) (lmul bez_67_78_P1_Q2_V Q_7_8))
    bez_67_78_P1_Q2_C = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bez_QP : isConst (ladd (lmul bez_67_78_Q1_P2_U Q_6_7) (lmul bez_67_78_Q1_P2_V P_7_8))
    bez_67_78_Q1_P2_C = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bez_QQ : isConst (ladd (lmul bez_67_78_Q1_Q2_U Q_6_7) (lmul bez_67_78_Q1_Q2_V Q_7_8))
    bez_67_78_Q1_Q2_C = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bez_C_ne : bez_67_78_P1_P2_C ≠ 0 ∧ bez_67_78_P1_Q2_C ≠ 0 ∧ bez_67_78_Q1_P2_C ≠ 0 ∧
    bez_67_78_Q1_Q2_C ≠ 0 := by decide +kernel

/-- If `F(t) = 0` and `G(t) = 0` for a Bézout pair, then `C = 0`. -/
theorem bez_contra {F : Type*} [Field F] [CharZero F] {U V P Q : List ℤ} {C : ℤ}
    (h : isConst (ladd (lmul U P) (lmul V Q)) C = true) (hC : C ≠ 0) (t : F)
    (hP : leval P t = 0) (hQ : leval Q t = 0) : False := by
  have := leval_of_isConst h t
  rw [leval_ladd, leval_lmul, leval_lmul, hP, hQ] at this
  simp at this
  exact hC (by exact_mod_cast this.symm)

theorem getLast_ne {l : List ℤ} (h : l.getLast? ≠ some 0) (hl : l ≠ []) : l.getLast hl ≠ 0 := by
  intro h0
  apply h
  rw [List.getLast?_eq_some_getLast hl, h0]

/-- **Lemma 5.2(1)** at `α = 2`: the homogenized resultant polynomials of the shapes `(6,7)` and
`(7,8)` have no common zero `(a, b) ≠ (0, 0)`. -/
theorem coprime_hom {F : Type*} [Field F] [CharZero F] (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    (lhom P_6_7 6 a b ≠ 0 ∧ lhom Q_6_7 6 a b ≠ 0) ∨
      (lhom P_7_8 7 a b ≠ 0 ∧ lhom Q_7_8 7 a b ≠ 0) := by
  obtain ⟨l1, l2, l3, l4⟩ := cert_lengths
  obtain ⟨e1, e2, e3, e4⟩ := cert_last
  obtain ⟨c1, c2, c3, c4⟩ := bez_C_ne
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    left
    rw [lhom_zero _ _ l1, lhom_zero _ _ l2]
    exact ⟨mul_ne_zero (by exact_mod_cast getLast_ne e1 _) (pow_ne_zero _ hb),
      mul_ne_zero (by exact_mod_cast getLast_ne e2 _) (pow_ne_zero _ hb)⟩
  · rw [lhom_eq _ _ l1.le ha, lhom_eq _ _ l2.le ha, lhom_eq _ _ l3.le ha, lhom_eq _ _ l4.le ha]
    simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', ha, false_and, false_or]
    by_contra hcon
    simp only [not_or, not_and, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    by_cases hP : leval P_6_7 (b / a) = (0 : F)
    · by_cases hP' : leval P_7_8 (b / a) = (0 : F)
      · exact bez_contra bez_PP c1 _ hP hP'
      · exact bez_contra bez_PQ c2 _ hP (h2 hP')
    · have hQ := h1 hP
      by_cases hP' : leval P_7_8 (b / a) = (0 : F)
      · exact bez_contra bez_QP c3 _ hQ hP'
      · exact bez_contra bez_QQ c4 _ hQ (h2 hP')

/-! ## Determinants: LU certificates and interpolation -/

section interp

open Polynomial Matrix

theorem det_eq_of_LU {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℚ) (v : ℚ)
    (h : M = L * U ∧ (∀ ij : Fin n × Fin n, ij.1 < ij.2 → L ij.1 ij.2 = 0) ∧ (∀ i : Fin n, L i i = 1) ∧
      (∀ ij : Fin n × Fin n, ij.2 < ij.1 → U ij.1 ij.2 = 0) ∧ ∏ i, U i i = v) : M.det = v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [h1, det_mul, det_of_isLowerTriangular L
    (fun i j hij => h2 (i, j) (OrderDual.toDual_lt_toDual.mp hij)),
    det_of_isUpperTriangular (fun i j hij => h4 (i, j) hij)]
  simp [h3, h5]

/-- A coefficient list as a rational polynomial. -/
noncomputable def lpoly : List ℤ → ℚ[X]
  | [] => 0
  | a :: l => C (a : ℚ) + X * lpoly l

theorem eval_lpoly (l : List ℤ) (t : ℚ) : (lpoly l).eval t = leval l t := by
  induction l with
  | nil => simp [lpoly, leval]
  | cons a l ih => simp [lpoly, leval, ih]

theorem natDegree_lpoly (l : List ℤ) : (lpoly l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [lpoly]
  | cons a l ih =>
    show (C (a : ℚ) + X * lpoly l).natDegree ≤ (a :: l).length - 1
    by_cases hl : l = []
    · subst hl; simp [lpoly]
    · have hlen : 0 < l.length := List.length_pos_iff.mpr hl
      calc (C (a : ℚ) + X * lpoly l).natDegree
          ≤ max (C (a : ℚ)).natDegree (X * lpoly l).natDegree := natDegree_add_le _ _
        _ ≤ (lpoly l).natDegree + 1 := by
          rw [natDegree_C]
          refine max_le (Nat.zero_le _) ?_
          calc (X * lpoly l).natDegree ≤ (X : ℚ[X]).natDegree + (lpoly l).natDegree :=
                natDegree_mul_le
            _ ≤ 1 + (lpoly l).natDegree := by gcongr; exact natDegree_X_le
            _ = (lpoly l).natDegree + 1 := by ring
        _ ≤ (a :: l).length - 1 := by simp; omega

theorem coeff_lpoly_last (l : List ℤ) (n : ℕ) (hl : l.length = n + 1) :
    (lpoly l).coeff n = ((l.getLast (by rintro rfl; simp at hl) : ℤ) : ℚ) := by
  induction l generalizing n with
  | nil => simp at hl
  | cons a l ih =>
    by_cases h : l = []
    · subst h
      simp at hl
      subst hl
      simp [lpoly]
    · have hlen : 0 < l.length := List.length_pos_iff.mpr h
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
      show (C (a : ℚ) + X * lpoly l).coeff (n' + 1) = _
      rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih n' (by simpa using hl),
        List.getLast_cons h]

/-- If `det(M₂ + t M₃) = cont · P(t)` at `t = 0, …, n`, then
`det(a M₂ + b M₃) = cont · P^{hom}(a, b)` for all `a, b`. -/
theorem det_hom_of_interp {n : ℕ} (M2 M3 : Matrix (Fin n) (Fin n) ℚ) (P : List ℤ)
    (hP : P.length = n + 1) (cont : ℚ)
    (hev : ∀ t : Fin (n + 1), (M2 + ((t : ℕ) : ℚ) • M3).det = cont * leval P ((t : ℕ) : ℚ))
    (a b : ℚ) : (a • M2 + b • M3).det = cont * lhom P n a b := by
  set D : ℚ[X] := ((X : ℚ[X]) • M3.map C + M2.map C).det with hD
  have hDeval : ∀ t : ℚ, D.eval t = (M2 + t • M3).det := by
    intro t
    rw [hD, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply]
    ring
  have h1 : D.natDegree ≤ n := by
    have := natDegree_det_X_add_C_le M3 M2
    rwa [Fintype.card_fin] at this
  have h2 : (C cont * lpoly P).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (by have := natDegree_lpoly P; omega)
  have hpoly : D = C cont * lpoly P := by
    apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
      (v := fun t : Fin (n + 1) => ((t : ℕ) : ℚ))
    · intro x _ y _ hxy
      simp only at hxy
      exact Fin.ext (by exact_mod_cast hxy)
    · rw [Finset.card_univ, Fintype.card_fin]
      calc (D - C cont * lpoly P).degree
          ≤ ((D - C cont * lpoly P).natDegree : WithBot ℕ) := degree_le_natDegree
        _ < ((n + 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le h1 h2))
    · intro t _
      rw [hDeval, eval_mul, eval_C, eval_lpoly]
      exact hev t
  by_cases ha : a = 0
  · subst ha
    have hc : D.coeff n = M3.det := by
      have := coeff_det_X_add_C_card M3 M2
      rwa [Fintype.card_fin] at this
    rw [hpoly, coeff_C_mul, coeff_lpoly_last P n hP] at hc
    rw [zero_smul, zero_add, det_smul, Fintype.card_fin, ← hc, lhom_zero P n hP]
    ring
  · have e : a • M2 + b • M3 = a • (M2 + (b / a) • M3) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [e, det_smul, Fintype.card_fin, ← hDeval, hpoly, eval_mul, eval_C, eval_lpoly,
      lhom_eq P n hP.le ha]
    ring

end interp

end FourNum.NV
