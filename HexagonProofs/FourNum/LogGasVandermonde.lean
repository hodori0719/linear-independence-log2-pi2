module

public import Mathlib
public import HexagonProofs.FourNum.LogGasWKB

@[expose] public section

/-!
# Log-gas reduction, part 3: confluent Vandermonde and derivative determinant bounds

For any injective `f : Fin m → Fin N ⊕ Fin N` with site indices `n j = siteIdx (f j)`:
* `det_confVand_eq_prod`: exact algebraic confluent Vandermonde determinant (proved in
  `MvPolynomial` by cancelling `∏ (X_a - u_a)` from Mathlib's `Matrix.det_vandermonde`, no limits).
* `abs_eval_listPderiv_prod_le`: elementary Leibniz induction bounding mixed first partials of
  a product of affine linear forms evaluated at integer differences.
* `abs_det_mixedVand_le`: `|det M(n, b)| ≤ m^m ∏_{j<j', n j ≠ n j'} |n j' - n j|`.
* `abs_det_Wmat_submatrix_le` and `abs_det_Bmat_submatrix_le`: the resulting submatrix bounds
  for `Wmat` and `Bmat`.
-/

open Polynomial Finset Matrix

namespace FourNum.LogGas

/-! ## 1. Confluent Vandermonde determinant over an integral domain -/

/-- The `(2d + t) × (2d + t)` confluent Vandermonde matrix with `d` doubletons `u` (each
contributing columns `u_a^i` and `i u_a^(i-1)`) and `t` singletons `y` (`y_b^i`). -/
def confVand {R : Type*} [CommRing R] {d t : ℕ} (u : Fin d → R) (y : Fin t → R) :
    Matrix (Fin (2 * d + t)) (Fin (2 * d + t)) R :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < 2 * d then
      if (j : ℕ) % 2 = 0 then u ⟨(j : ℕ) / 2, by omega⟩ ^ (i : ℕ)
      else ((i : ℕ) : R) * u ⟨(j : ℕ) / 2, by omega⟩ ^ ((i : ℕ) - 1)
    else
      y ⟨(j : ℕ) - 2 * d, by omega⟩ ^ (i : ℕ)

private lemma mvpoly_geom2_mul {R : Type*} [CommRing R] {d : ℕ}
    (x y : MvPolynomial (Fin d) R) (n : ℕ) :
    (∑ k ∈ range n, x ^ k * y ^ (n - 1 - k)) * (x - y) = x ^ n - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ, add_mul]
      have h1 : ∑ k ∈ range (n + 1), x ^ k * y ^ (n + 1 - k) =
          (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k)) * y := by
        rw [sum_mul]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at ih ⊢
      rw [h1, mul_right_comm, ih]; ring

/-- Exact confluent Vandermonde determinant over any integral domain:
`(confVand u y).det = ∏_{j < j', not adjacent doubleton} (z j' - z j)`. -/
theorem det_confVand_eq_prod {R : Type*} [CommRing R] [IsDomain R] {d t : ℕ}
    (u : Fin d → R) (y : Fin t → R) :
    (confVand u y).det =
      ∏ p ∈ (univ ×ˢ univ : Finset (Fin (2 * d + t) × Fin (2 * d + t))).filter
          (fun p => p.1 < p.2 ∧ ¬((p.1 : ℕ) < 2 * d ∧ (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1)),
        ((if h : (p.2 : ℕ) < 2 * d then u ⟨(p.2 : ℕ) / 2, by omega⟩
          else y ⟨(p.2 : ℕ) - 2 * d, by omega⟩) -
         (if h : (p.1 : ℕ) < 2 * d then u ⟨(p.1 : ℕ) / 2, by omega⟩
          else y ⟨(p.1 : ℕ) - 2 * d, by omega⟩)) := by
  let z : Fin (2 * d + t) → MvPolynomial (Fin d) R := fun j =>
    if h : (j : ℕ) < 2 * d then
      if (j : ℕ) % 2 = 0 then MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩)
      else MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩
    else
      MvPolynomial.C (y ⟨(j : ℕ) - 2 * d, by omega⟩)
  let Mdiv : Matrix (Fin (2 * d + t)) (Fin (2 * d + t)) (MvPolynomial (Fin d) R) := Matrix.of fun i j =>
    if h : (j : ℕ) < 2 * d then
      if (j : ℕ) % 2 = 0 then MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
      else ∑ k ∈ range (i : ℕ),
        MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩ ^ k *
          MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ ((i : ℕ) - 1 - k)
    else
      MvPolynomial.C (y ⟨(j : ℕ) - 2 * d, by omega⟩) ^ (i : ℕ)
  let P : MvPolynomial (Fin d) R := ∏ a : Fin d, (MvPolynomial.X a - MvPolynomial.C (u a))
  have hP_ne : P ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun a _ h0 => ?_
    have h1 := congrArg (MvPolynomial.eval (fun b => u b + 1)) h0
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero, add_sub_cancel_left] at h1
    exact one_ne_zero h1
  -- Factor `(vandermonde z)ᵀ = Mdiv * D * U`
  have hdet_eq : P * Mdiv.det = (Matrix.vandermonde z)ᵀ.det := by
    let dvec : Fin (2 * d + t) → MvPolynomial (Fin d) R := fun j =>
      if h : (j : ℕ) < 2 * d then
        if (j : ℕ) % 2 = 0 then 1
        else MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩ - MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩)
      else 1
    let D : Matrix (Fin (2 * d + t)) (Fin (2 * d + t)) (MvPolynomial (Fin d) R) := Matrix.diagonal dvec
    let U : Matrix (Fin (2 * d + t)) (Fin (2 * d + t)) (MvPolynomial (Fin d) R) := Matrix.of fun j k =>
      if j = k then 1
      else if (j : ℕ) < 2 * d ∧ (j : ℕ) % 2 = 0 ∧ (k : ℕ) = (j : ℕ) + 1 then 1
      else 0
    have hMD : ∀ i j : Fin (2 * d + t), (Mdiv * D) i j =
        if h : (j : ℕ) < 2 * d then
          if (j : ℕ) % 2 = 0 then MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
          else MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩ ^ (i : ℕ) -
            MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
        else MvPolynomial.C (y ⟨(j : ℕ) - 2 * d, by omega⟩) ^ (i : ℕ) := by
      intro i j
      rw [Matrix.mul_diagonal]
      dsimp only [Mdiv, dvec, Matrix.of_apply]
      by_cases h1 : (j : ℕ) < 2 * d
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : (j : ℕ) % 2 = 0
        · simp only [h2, ↓reduceIte, mul_one]
        · simp only [h2, ↓reduceIte]
          exact mvpoly_geom2_mul (MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩)
            (MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩)) (i : ℕ)
      · simp only [h1, ↓reduceDIte, mul_one]
    have hMDU : Mdiv * D * U = (Matrix.vandermonde z)ᵀ := by
      apply Matrix.ext
      intro i k
      rw [Matrix.mul_apply]
      simp_rw [hMD]
      simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, U, Matrix.of_apply]
      by_cases hk : (k : ℕ) < 2 * d ∧ (k : ℕ) % 2 = 1
      · let k0 : Fin (2 * d + t) := ⟨(k : ℕ) - 1, by omega⟩
        have hk0_ne : k0 ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k0] at this; omega
        rw [← Finset.add_sum_erase _ _ (mem_univ k),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hk0_ne, mem_univ k0⟩)]
        have hrest : ∑ j ∈ (univ.erase k).erase k0,
            (if h : (j : ℕ) < 2 * d then
              if (j : ℕ) % 2 = 0 then MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
              else MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩ ^ (i : ℕ) -
                MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
            else MvPolynomial.C (y ⟨(j : ℕ) - 2 * d, by omega⟩) ^ (i : ℕ)) *
            (if j = k then (1 : MvPolynomial (Fin d) R)
              else if (j : ℕ) < 2 * d ∧ (j : ℕ) % 2 = 0 ∧ (k : ℕ) = (j : ℕ) + 1 then 1
              else 0) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hj1 : j ≠ k := (mem_erase.mp (mem_of_mem_erase hj)).1
          have hj0 : j ≠ k0 := (mem_erase.mp hj).1
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj1),
            ite_eq_right_iff.mpr (fun ⟨_, _, hkj⟩ => absurd (Fin.ext (by dsimp [k0]; omega)) hj0),
            mul_zero]
        rw [hrest, add_zero]
        have hk1 : (k : ℕ) < 2 * d := hk.1
        have hk0_lt : (k0 : ℕ) < 2 * d := by dsimp [k0]; omega
        have hk0_even : (k0 : ℕ) % 2 = 0 := by dsimp [k0]; omega
        have hkeq : (k : ℕ) = (k0 : ℕ) + 1 := by dsimp [k0]; omega
        have hk_odd : (k : ℕ) % 2 ≠ 0 := by omega
        have hcond0 : (k0 : ℕ) < 2 * d ∧ (k0 : ℕ) % 2 = 0 ∧ (k : ℕ) = (k0 : ℕ) + 1 :=
          ⟨hk0_lt, hk0_even, hkeq⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_right_iff.mpr (fun h => absurd h hk0_ne),
          ite_eq_left_iff.mpr (fun h => absurd hcond0 h),
          dif_pos hk1, ite_eq_right_iff.mpr (fun h => absurd h hk_odd),
          dif_pos hk0_lt, ite_eq_left_iff.mpr (fun h => absurd hk0_even h),
          mul_one, mul_one]
        simp only [z, hk1, hk_odd, ↓reduceDIte, ↓reduceIte]
        have hidx : (⟨(k0 : ℕ) / 2, by omega⟩ : Fin d) = ⟨(k : ℕ) / 2, by omega⟩ := by
          ext; dsimp [k0]; omega
        rw [hidx]; ring
      · rw [← Finset.add_sum_erase _ _ (mem_univ k)]
        have hrest : ∑ j ∈ univ.erase k,
            (if h : (j : ℕ) < 2 * d then
              if (j : ℕ) % 2 = 0 then MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
              else MvPolynomial.X ⟨(j : ℕ) / 2, by omega⟩ ^ (i : ℕ) -
                MvPolynomial.C (u ⟨(j : ℕ) / 2, by omega⟩) ^ (i : ℕ)
            else MvPolynomial.C (y ⟨(j : ℕ) - 2 * d, by omega⟩) ^ (i : ℕ)) *
            (if j = k then (1 : MvPolynomial (Fin d) R)
              else if (j : ℕ) < 2 * d ∧ (j : ℕ) % 2 = 0 ∧ (k : ℕ) = (j : ℕ) + 1 then 1
              else 0) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hj1 : j ≠ k := (mem_erase.mp hj).1
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj1),
            ite_eq_right_iff.mpr (fun ⟨h1, h2, h3⟩ => absurd ⟨by omega, by omega⟩ hk), mul_zero]
        rw [hrest, add_zero]
        simp only [↓reduceIte, mul_one, z]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact hk ⟨h1, by omega⟩
        · rfl
    have hD_det : D.det = P := by
      rw [Matrix.det_diagonal]
      let odds : Finset (Fin (2 * d + t)) :=
        univ.filter fun j : Fin (2 * d + t) => (j : ℕ) < 2 * d ∧ (j : ℕ) % 2 = 1
      let nonodds : Finset (Fin (2 * d + t)) :=
        univ.filter fun j : Fin (2 * d + t) => ¬((j : ℕ) < 2 * d ∧ (j : ℕ) % 2 = 1)
      have hsplit : (univ : Finset (Fin (2 * d + t))) = odds ∪ nonodds := by
        ext j; simp only [mem_univ, mem_union, odds, nonodds, mem_filter, true_and]; tauto
      have hdisj : Disjoint odds nonodds := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [hsplit, prod_union hdisj]
      have h1 : ∏ j ∈ nonodds, dvec j = 1 := by
        refine prod_eq_one fun j hj => ?_
        have hnot := (mem_filter.mp hj).2
        dsimp only [dvec]
        split_ifs with ha hb
        · rfl
        · exfalso; exact hnot ⟨ha, by omega⟩
        · rfl
      rw [h1, mul_one]
      refine prod_bij (fun j hj => (⟨(j : ℕ) / 2, by
          have := (mem_filter.mp hj).2.1; omega⟩ : Fin d))
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (mem_filter.mp hj₁).2
        have h2 := (mem_filter.mp hj₂).2
        have hv := congrArg Fin.val h; dsimp only at hv
        ext; omega
      · intro a _
        refine ⟨⟨2 * (a : ℕ) + 1, by have := a.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; have := a.2; omega⟩, ?_⟩
        ext; dsimp only; omega
      · intro j hj
        have h1 := (mem_filter.mp hj).2
        dsimp only [dvec]
        simp only [h1.1, ↓reduceDIte, show (j : ℕ) % 2 ≠ 0 by omega, ↓reduceIte]
    have hU_det : U.det = 1 := by
      have htri : U.BlockTriangular id := by
        intro j k hjk
        have hlt : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp hjk
        simp only [U, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h => by subst h; omega)]
        exact ite_eq_right_iff.mpr (fun ⟨_, _, h3⟩ => by omega)
      rw [Matrix.det_of_isUpperTriangular htri]
      refine prod_eq_one fun j _ => ?_
      simp [U]
    have hdet := congrArg Matrix.det hMDU
    rw [Matrix.det_mul, Matrix.det_mul, hD_det, hU_det, mul_one, mul_comm] at hdet
    exact hdet
  -- Expand `(vandermonde z)ᵀ.det = ∏_{j < j'} (z j' - z j)` and cancel `P`
  set allPairs : Finset (Fin (2 * d + t) × Fin (2 * d + t)) :=
    (univ ×ˢ univ).filter fun p => p.1 < p.2
  set adjPairs : Finset (Fin (2 * d + t) × Fin (2 * d + t)) :=
    allPairs.filter fun p => (p.1 : ℕ) < 2 * d ∧ (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1
  set otherPairs : Finset (Fin (2 * d + t) × Fin (2 * d + t)) :=
    allPairs.filter fun p => ¬((p.1 : ℕ) < 2 * d ∧ (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1)
  have hvand_pair : (Matrix.vandermonde z)ᵀ.det = ∏ p ∈ allPairs, (z p.2 - z p.1) := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    simp only [allPairs, Finset.prod_filter, Finset.prod_product]
    refine prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_filter]
    congr 1; ext j'; simp [Finset.mem_Ioi]
  have hsplit_pairs : ∏ p ∈ allPairs, (z p.2 - z p.1) =
      (∏ p ∈ adjPairs, (z p.2 - z p.1)) * (∏ p ∈ otherPairs, (z p.2 - z p.1)) := by
    rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext p; simp only [mem_union, adjPairs, otherPairs, mem_filter]; tauto
  have hadj_eq : ∏ p ∈ adjPairs, (z p.2 - z p.1) = P := by
    refine prod_bij (fun p hp => (⟨(p.1 : ℕ) / 2, by
        have := (mem_filter.mp hp).2.1; omega⟩ : Fin d))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      obtain ⟨h1a, h1b, h1c⟩ := (mem_filter.mp hp₁).2
      obtain ⟨h2a, h2b, h2c⟩ := (mem_filter.mp hp₂).2
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro a _
      refine ⟨(⟨2 * (a : ℕ), by have := a.2; omega⟩, ⟨2 * (a : ℕ) + 1, by have := a.2; omega⟩), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          Fin.lt_def.mpr (by dsimp; omega)⟩, by dsimp; have := a.2; omega⟩
      · ext; dsimp only; omega
    · intro p hp
      have h1 := (mem_filter.mp hp).2
      have hp2_lt : (p.2 : ℕ) < 2 * d := by omega
      have hp2_odd : (p.2 : ℕ) % 2 ≠ 0 := by omega
      have hdiv : (p.2 : ℕ) / 2 = (p.1 : ℕ) / 2 := by omega
      simp only [z, h1.1, h1.2.1, hp2_lt, hp2_odd, ↓reduceDIte, ↓reduceIte]
      have hidx : (⟨(p.2 : ℕ) / 2, by omega⟩ : Fin d) = ⟨(p.1 : ℕ) / 2, by omega⟩ := by
        ext; exact hdiv
      rw [hidx]
  rw [hvand_pair, hsplit_pairs, hadj_eq] at hdet_eq
  have hcancel : Mdiv.det = ∏ p ∈ otherPairs, (z p.2 - z p.1) :=
    mul_left_cancel₀ hP_ne hdet_eq
  have hev := congrArg (MvPolynomial.eval u) hcancel
  have hLHS : MvPolynomial.eval u Mdiv.det = (confVand u y).det := by
    rw [RingHom.map_det (MvPolynomial.eval u) Mdiv]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mdiv, confVand, Matrix.of_apply]
    split_ifs with h1 h2
    · simp
    · simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hterm : ∀ k ∈ range (i : ℕ),
          u ⟨(j : ℕ) / 2, by omega⟩ ^ k * u ⟨(j : ℕ) / 2, by omega⟩ ^ ((i : ℕ) - 1 - k) =
            u ⟨(j : ℕ) / 2, by omega⟩ ^ ((i : ℕ) - 1) := by
        intro k hk; rw [← pow_add]; congr 1; rw [mem_range] at hk; omega
      rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
    · simp
  rw [hLHS, map_prod] at hev
  rw [hev]
  have hop : otherPairs = (univ ×ˢ univ : Finset (Fin (2 * d + t) × Fin (2 * d + t))).filter
      (fun p => p.1 < p.2 ∧ ¬((p.1 : ℕ) < 2 * d ∧ (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1)) := by
    ext p; simp [otherPairs, allPairs, and_assoc]
  rw [hop]
  refine prod_congr rfl fun p _ => ?_
  rw [map_sub]
  have hevz : ∀ j : Fin (2 * d + t), MvPolynomial.eval u (z j) =
      if h : (j : ℕ) < 2 * d then u ⟨(j : ℕ) / 2, by omega⟩
      else y ⟨(j : ℕ) - 2 * d, by omega⟩ := by
    intro j; dsimp [z]; split_ifs <;> simp
  rw [hevz, hevz]

/-! ## 2. Leibniz derivative bound for a product of affine linear forms -/

/-- Apply `MvPolynomial.pderiv c` sequentially along a list `cs`. -/
noncomputable def listPderiv {s : ℕ} :
    List (Fin s) → MvPolynomial (Fin s) ℝ → MvPolynomial (Fin s) ℝ
  | [], f => f
  | c :: cs, f => listPderiv cs (MvPolynomial.pderiv c f)

theorem listPderiv_zero {s : ℕ} (cs : List (Fin s)) :
    listPderiv cs 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [listPderiv, map_zero, ih]

theorem listPderiv_add {s : ℕ} (cs : List (Fin s)) (f g : MvPolynomial (Fin s) ℝ) :
    listPderiv cs (f + g) = listPderiv cs f + listPderiv cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih => simp only [listPderiv, map_add, ih]

theorem listPderiv_sum {s : ℕ} {α : Type*} (cs : List (Fin s)) (E : Finset α)
    (f : α → MvPolynomial (Fin s) ℝ) :
    listPderiv cs (∑ e ∈ E, f e) = ∑ e ∈ E, listPderiv cs (f e) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [listPderiv_zero]
  | insert a E ha ih => rw [sum_insert ha, sum_insert ha, listPderiv_add, ih]

theorem listPderiv_C_mul {s : ℕ} (cs : List (Fin s)) (a : ℝ) (f : MvPolynomial (Fin s) ℝ) :
    listPderiv cs (MvPolynomial.C a * f) = MvPolynomial.C a * listPderiv cs f := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [listPderiv, Derivation.leibniz, MvPolynomial.pderiv_C, mul_zero, add_zero,
      smul_eq_mul, ih]

theorem pderiv_prod {s : ℕ} {α : Type*} [DecidableEq α] (c : Fin s) (E : Finset α)
    (L : α → MvPolynomial (Fin s) ℝ) :
    MvPolynomial.pderiv c (∏ e ∈ E, L e) =
      ∑ e ∈ E, MvPolynomial.pderiv c (L e) * ∏ e' ∈ E.erase e, L e' := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert a E ha ih =>
    rw [prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, sum_insert ha,
      Finset.erase_insert ha, mul_sum, add_comm]
    congr 1
    · exact mul_comm _ _
    · refine sum_congr rfl fun e he => ?_
      have hne : e ≠ a := fun h => ha (h ▸ he)
      rw [Finset.erase_insert_of_ne hne.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring

/-- Elementary Leibniz bound for mixed first partials of a product of affine linear forms
evaluated at a point `w` where every factor has `|L e (w)| ≥ 1`. -/
theorem abs_eval_listPderiv_prod_le {s : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin s → ℝ) (cs : List (Fin s)) (E : Finset α) (L : α → MvPolynomial (Fin s) ℝ)
    (haff : ∀ e ∈ E, ∀ c : Fin s, ∃ r : ℝ, |r| ≤ 1 ∧ MvPolynomial.pderiv c (L e) = MvPolynomial.C r)
    (hge1 : ∀ e ∈ E, 1 ≤ |MvPolynomial.eval w (L e)|) :
    |MvPolynomial.eval w (listPderiv cs (∏ e ∈ E, L e))| ≤
      (∏ e ∈ E, |MvPolynomial.eval w (L e)|) *
        (cs.map fun c => ((E.filter fun e => MvPolynomial.pderiv c (L e) ≠ 0).card : ℝ)).prod := by
  induction cs generalizing E with
  | nil =>
    simp only [listPderiv, List.map_nil, List.prod_nil, mul_one, map_prod, Finset.abs_prod, le_rfl]
  | cons c cs ih =>
    simp only [listPderiv, List.map_cons, List.prod_cons]
    rw [pderiv_prod, listPderiv_sum, map_sum]
    set cnt := ((E.filter fun e => MvPolynomial.pderiv c (L e) ≠ 0).card : ℝ)
    set rest := (cs.map fun c' => ((E.filter fun e => MvPolynomial.pderiv c' (L e) ≠ 0).card : ℝ)).prod
    have hprod_nn : 0 ≤ ∏ e ∈ E, |MvPolynomial.eval w (L e)| :=
      prod_nonneg fun _ _ => abs_nonneg _
    have hsplit : ∑ e ∈ E, MvPolynomial.eval w (listPderiv cs (MvPolynomial.pderiv c (L e) *
          ∏ e' ∈ E.erase e, L e')) =
        ∑ e ∈ E.filter (fun e => MvPolynomial.pderiv c (L e) ≠ 0),
          MvPolynomial.eval w (listPderiv cs (MvPolynomial.pderiv c (L e) *
            ∏ e' ∈ E.erase e, L e')) := by
      rw [← sum_filter_add_sum_filter_not E (fun e => MvPolynomial.pderiv c (L e) ≠ 0)]
      have h0 : ∑ e ∈ E.filter (fun e => ¬MvPolynomial.pderiv c (L e) ≠ 0),
          MvPolynomial.eval w (listPderiv cs (MvPolynomial.pderiv c (L e) *
            ∏ e' ∈ E.erase e, L e')) = 0 := by
        refine sum_eq_zero fun e he => ?_
        have hzero : MvPolynomial.pderiv c (L e) = 0 := not_not.mp (mem_filter.mp he).2
        rw [hzero, zero_mul, listPderiv_zero, map_zero]
      rw [h0, add_zero]
    rw [hsplit]
    calc |∑ e ∈ E.filter (fun e => MvPolynomial.pderiv c (L e) ≠ 0),
            MvPolynomial.eval w (listPderiv cs (MvPolynomial.pderiv c (L e) *
              ∏ e' ∈ E.erase e, L e'))|
        ≤ ∑ e ∈ E.filter (fun e => MvPolynomial.pderiv c (L e) ≠ 0),
            |MvPolynomial.eval w (listPderiv cs (MvPolynomial.pderiv c (L e) *
              ∏ e' ∈ E.erase e, L e'))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E.filter (fun e => MvPolynomial.pderiv c (L e) ≠ 0),
            (∏ e' ∈ E, |MvPolynomial.eval w (L e')|) * rest := by
          refine sum_le_sum fun e he => ?_
          have heE : e ∈ E := (mem_filter.mp he).1
          obtain ⟨r, hr, hLr⟩ := haff e heE c
          rw [hLr, listPderiv_C_mul, map_mul, MvPolynomial.eval_C, abs_mul]
          have hih := ih (E.erase e)
            (fun e' he' => haff e' (mem_of_mem_erase he'))
            (fun e' he' => hge1 e' (mem_of_mem_erase he'))
          have hsub_prod : ∏ e' ∈ E.erase e, |MvPolynomial.eval w (L e')| ≤
              ∏ e' ∈ E, |MvPolynomial.eval w (L e')| := by
            rw [← Finset.mul_prod_erase E (fun e' => |MvPolynomial.eval w (L e')|) heE]
            exact le_mul_of_one_le_left (prod_nonneg fun _ _ => abs_nonneg _) (hge1 e heE)
          have hsub_rest : (cs.map fun c' =>
                (((E.erase e).filter fun e' => MvPolynomial.pderiv c' (L e') ≠ 0).card : ℝ)).prod ≤
              rest := by
            clear ih hih hsub_prod hLr hr r he hsplit
            dsimp only [rest]
            induction cs with
            | nil => simp
            | cons c' cs' ihcs =>
              simp only [List.map_cons, List.prod_cons]
              refine mul_le_mul ?_ ihcs ?_ (Nat.cast_nonneg _)
              · exact_mod_cast Finset.card_le_card
                  (Finset.filter_subset_filter _ (Finset.erase_subset e E))
              · refine List.prod_nonneg fun x hx => ?_
                rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.cast_nonneg _
          calc |r| * |MvPolynomial.eval w (listPderiv cs (∏ e' ∈ E.erase e, L e'))|
              ≤ 1 * |MvPolynomial.eval w (listPderiv cs (∏ e' ∈ E.erase e, L e'))| :=
                mul_le_mul_of_nonneg_right hr (abs_nonneg _)
            _ = |MvPolynomial.eval w (listPderiv cs (∏ e' ∈ E.erase e, L e'))| := one_mul _
            _ ≤ (∏ e' ∈ E.erase e, |MvPolynomial.eval w (L e')|) *
                  (cs.map fun c' =>
                    (((E.erase e).filter fun e' => MvPolynomial.pderiv c' (L e') ≠ 0).card : ℝ)).prod := hih
            _ ≤ (∏ e' ∈ E, |MvPolynomial.eval w (L e')|) * rest :=
                mul_le_mul hsub_prod hsub_rest (by
                  refine List.prod_nonneg fun x hx => ?_
                  rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.cast_nonneg _) hprod_nn
      _ = cnt * ((∏ e' ∈ E, |MvPolynomial.eval w (L e')|) * rest) := by
          rw [sum_const, nsmul_eq_mul]
      _ = (∏ e' ∈ E, |MvPolynomial.eval w (L e')|) * (cnt * rest) := by ring

/-- Differentiating a matrix determinant along a single column `col0` when all other columns
have zero `pderiv c`. -/
theorem pderiv_det_single_col {m s : ℕ} (c : Fin s) (col0 : Fin m)
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) ℝ))
    (hconst : ∀ i j : Fin m, j ≠ col0 → MvPolynomial.pderiv c (M i j) = 0) :
    MvPolynomial.pderiv c M.det =
      (Matrix.of fun i j => if j = col0 then MvPolynomial.pderiv c (M i j) else M i j).det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show MvPolynomial.pderiv c ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin s) ℝ) = 0 by
      rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin s) ℝ), MvPolynomial.pderiv_C],
    mul_zero, add_zero, pderiv_prod]
  congr 1
  rw [← Finset.add_sum_erase _ _ (mem_univ col0)]
  have hrest : ∑ j ∈ univ.erase col0,
      MvPolynomial.pderiv c (M (σ j) j) * ∏ j' ∈ univ.erase j, M (σ j') j' = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [hconst (σ j) j (mem_erase.mp hj).1, zero_mul]
  rw [hrest, add_zero, ← Finset.mul_prod_erase univ (fun j =>
      if j = col0 then MvPolynomial.pderiv c (M (σ j) j) else M (σ j) j) (mem_univ col0)]
  simp only [↓reduceIte]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd h (mem_erase.mp hj).1)]

/-! ## 3. General mixed monomial/derivative Vandermonde bound -/

/-- Mixed Vandermonde matrix: column `j` is `(n j)^i` if `b j = false`, else `i (n j)^(i-1)`. -/
def mixedVand {m : ℕ} (n : Fin m → ℕ) (b : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if b j then ((i : ℕ) : ℝ) * (n j : ℝ) ^ ((i : ℕ) - 1)
    else (n j : ℝ) ^ (i : ℕ)

/-- Bound on `|det(mixedVand n b)|` when `j ↦ (n j, b j)` is injective:
`|det(mixedVand n b)| ≤ m^m * ∏_{j < j', n j ≠ n j'} |n j' - n j|`. -/
theorem abs_det_mixedVand_le {m : ℕ} (n : Fin m → ℕ) (b : Fin m → Bool)
    (hinj : Function.Injective fun j : Fin m => (n j, b j)) :
    |(mixedVand n b).det| ≤
      (m : ℝ) ^ m *
        ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)| := by
  let siteSet : Finset ℕ := univ.image n
  let dblSites : Finset ℕ := siteSet.filter fun a =>
    (∃ j, n j = a ∧ b j = false) ∧ (∃ j, n j = a ∧ b j = true)
  let sng0Idx : Finset (Fin m) := univ.filter fun j => n j ∉ dblSites ∧ b j = false
  let sng1Idx : Finset (Fin m) := univ.filter fun j => n j ∉ dblSites ∧ b j = true
  set d := dblSites.card
  set r := sng0Idx.card
  set s := sng1Idx.card
  let uEmb : Fin d ↪ ℕ := (dblSites.orderEmbOfFin rfl).toEmbedding
  let vEmb : Fin r ↪ Fin m := (sng0Idx.orderEmbOfFin rfl).toEmbedding
  let wEmb : Fin s ↪ Fin m := (sng1Idx.orderEmbOfFin rfl).toEmbedding
  have hdbl_idx : ∀ a : Fin d, ∃ j0 j1 : Fin m, n j0 = uEmb a ∧ b j0 = false ∧
      n j1 = uEmb a ∧ b j1 = true := by
    intro a
    have ha : uEmb a ∈ dblSites := Finset.orderEmbOfFin_mem dblSites rfl a
    obtain ⟨⟨j0, h0⟩, ⟨j1, h1⟩⟩ := (mem_filter.mp ha).2
    exact ⟨j0, j1, h0.1, h0.2, h1.1, h1.2⟩
  choose j0 j1 hj0n hj0b hj1n hj1b using hdbl_idx
  let fMap : Fin (2 * d + (r + s)) → Fin m := fun k =>
    if h1 : (k : ℕ) < 2 * d then
      if (k : ℕ) % 2 = 0 then j0 ⟨(k : ℕ) / 2, by omega⟩
      else j1 ⟨(k : ℕ) / 2, by omega⟩
    else if h2 : (k : ℕ) - 2 * d < r then
      vEmb ⟨(k : ℕ) - 2 * d, h2⟩
    else
      wEmb ⟨(k : ℕ) - 2 * d - r, by omega⟩
  have hmem_v : ∀ idx : Fin r, n (vEmb idx) ∉ dblSites ∧ b (vEmb idx) = false :=
    fun idx => (mem_filter.mp (Finset.orderEmbOfFin_mem sng0Idx rfl idx)).2
  have hmem_w : ∀ idx : Fin s, n (wEmb idx) ∉ dblSites ∧ b (wEmb idx) = true :=
    fun idx => (mem_filter.mp (Finset.orderEmbOfFin_mem sng1Idx rfl idx)).2
  have hmem_u : ∀ a : Fin d, uEmb a ∈ dblSites :=
    fun a => Finset.orderEmbOfFin_mem dblSites rfl a
  have hfMap_inj : Function.Injective fMap := by
    intro k₁ k₂ heq
    have hnb1 : n (fMap k₁) = n (fMap k₂) := congrArg n heq
    have hnb2 : b (fMap k₁) = b (fMap k₂) := congrArg b heq
    dsimp only [fMap] at heq hnb1 hnb2
    split_ifs at heq hnb1 hnb2 with h1a h1b h2a h2b h3a h3b h4a h4b
    · rw [hj0n, hj0n] at hnb1
      have hdiv := congrArg Fin.val (uEmb.injective hnb1); dsimp only at hdiv; ext; omega
    · rw [hj0b, hj1b] at hnb2; exact absurd hnb2 Bool.false_ne_true
    · rw [hj0n] at hnb1; exfalso; exact (hmem_v _).1 (hnb1 ▸ hmem_u _)
    · rw [hj0n] at hnb1; exfalso; exact (hmem_w _).1 (hnb1 ▸ hmem_u _)
    · rw [hj1b, hj0b] at hnb2; cases hnb2
    · rw [hj1n, hj1n] at hnb1
      have hdiv := congrArg Fin.val (uEmb.injective hnb1); dsimp only at hdiv; ext; omega
    · rw [hj1n] at hnb1; exfalso; exact (hmem_v _).1 (hnb1 ▸ hmem_u _)
    · rw [hj1n] at hnb1; exfalso; exact (hmem_w _).1 (hnb1 ▸ hmem_u _)
    · rw [hj0n] at hnb1; exfalso; exact (hmem_v _).1 (hnb1.symm ▸ hmem_u _)
    · rw [hj1n] at hnb1; exfalso; exact (hmem_v _).1 (hnb1.symm ▸ hmem_u _)
    · have hv := congrArg Fin.val (vEmb.injective heq); dsimp only at hv; ext; omega
    · rw [(hmem_v _).2, (hmem_w _).2] at hnb2; exact absurd hnb2 Bool.false_ne_true
    · rw [hj0n] at hnb1; exfalso; exact (hmem_w _).1 (hnb1.symm ▸ hmem_u _)
    · rw [hj1n] at hnb1; exfalso; exact (hmem_w _).1 (hnb1.symm ▸ hmem_u _)
    · rw [(hmem_w _).2, (hmem_v _).2] at hnb2; cases hnb2
    · have hw := congrArg Fin.val (wEmb.injective heq); dsimp only at hw; ext; omega
  have hfMap_surj : Function.Surjective fMap := by
    intro j
    by_cases hmem : n j ∈ dblSites
    · let a : Fin d := (dblSites.orderIsoOfFin rfl).symm ⟨n j, hmem⟩
      have ha : uEmb a = n j :=
        congrArg Subtype.val ((dblSites.orderIsoOfFin rfl).apply_symm_apply ⟨n j, hmem⟩)
      cases hbj : b j
      · refine ⟨⟨2 * (a : ℕ), by have := a.2; omega⟩, ?_⟩
        simp only [fMap, show 2 * (a : ℕ) < 2 * d by have := a.2; omega, ↓reduceDIte,
          show 2 * (a : ℕ) % 2 = 0 by omega, ↓reduceIte]
        have heq_a : (⟨2 * (a : ℕ) / 2, by have := a.2; omega⟩ : Fin d) = a := by ext; simp
        rw [heq_a]
        exact hinj (Prod.ext (by dsimp only; rw [hj0n, ha]) (by dsimp only; rw [hj0b, hbj]))
      · refine ⟨⟨2 * (a : ℕ) + 1, by have := a.2; omega⟩, ?_⟩
        simp only [fMap, show 2 * (a : ℕ) + 1 < 2 * d by have := a.2; omega, ↓reduceDIte,
          show (2 * (a : ℕ) + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        have heq_a : (⟨(2 * (a : ℕ) + 1) / 2, by have := a.2; omega⟩ : Fin d) = a := by
          ext; dsimp only; omega
        rw [heq_a]
        exact hinj (Prod.ext (by dsimp only; rw [hj1n, ha]) (by dsimp only; rw [hj1b, hbj]))
    · cases hbj : b j
      · have hjv : j ∈ sng0Idx := mem_filter.mpr ⟨mem_univ j, hmem, hbj⟩
        let idx : Fin r := (sng0Idx.orderIsoOfFin rfl).symm ⟨j, hjv⟩
        refine ⟨⟨2 * d + (idx : ℕ), by have := idx.2; omega⟩, ?_⟩
        simp only [fMap, show ¬(2 * d + (idx : ℕ) < 2 * d) by omega, ↓reduceDIte,
          show 2 * d + (idx : ℕ) - 2 * d < r by have := idx.2; omega]
        have hidx : (⟨2 * d + (idx : ℕ) - 2 * d, by have := idx.2; omega⟩ : Fin r) = idx := by
          ext; dsimp only; omega
        rw [hidx]
        exact congrArg Subtype.val ((sng0Idx.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjv⟩)
      · have hjw : j ∈ sng1Idx := mem_filter.mpr ⟨mem_univ j, hmem, hbj⟩
        let idx : Fin s := (sng1Idx.orderIsoOfFin rfl).symm ⟨j, hjw⟩
        refine ⟨⟨2 * d + r + (idx : ℕ), by have := idx.2; omega⟩, ?_⟩
        simp only [fMap, show ¬(2 * d + r + (idx : ℕ) < 2 * d) by omega, ↓reduceDIte,
          show ¬(2 * d + r + (idx : ℕ) - 2 * d < r) by omega]
        have hidx : (⟨2 * d + r + (idx : ℕ) - 2 * d - r, by have := idx.2; omega⟩ : Fin s) = idx := by
          ext; dsimp only; omega
        rw [hidx]
        exact congrArg Subtype.val ((sng1Idx.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjw⟩)
  let e : Fin (2 * d + (r + s)) ≃ Fin m := Equiv.ofBijective fMap ⟨hfMap_inj, hfMap_surj⟩
  have he_eq : ∀ k : Fin (2 * d + (r + s)), e k = fMap k := fun _ => rfl
  have hm_eq : 2 * d + (r + s) = m := by
    have := Fintype.card_congr e; simpa using this
  let eRow : Fin (2 * d + (r + s)) ≃ Fin m := finCongr hm_eq
  let M' : Matrix (Fin (2 * d + (r + s))) (Fin (2 * d + (r + s))) ℝ :=
    (mixedVand n b).submatrix eRow e
  have hdet_abs : |(mixedVand n b).det| = |M'.det| :=
    (Matrix.abs_det_submatrix_equiv_equiv eRow e (mixedVand n b)).symm
  -- Build polynomial matrix `Mpoly` over `MvPolynomial (Fin s) ℝ`
  let uR : Fin d → MvPolynomial (Fin s) ℝ := fun a => MvPolynomial.C ((uEmb a : ℕ) : ℝ)
  let yR : Fin (r + s) → MvPolynomial (Fin s) ℝ := fun idx =>
    if h : (idx : ℕ) < r then MvPolynomial.C ((n (vEmb ⟨(idx : ℕ), h⟩) : ℕ) : ℝ)
    else MvPolynomial.X ⟨(idx : ℕ) - r, by omega⟩
  let Mpoly : Matrix (Fin (2 * d + (r + s))) (Fin (2 * d + (r + s))) (MvPolynomial (Fin s) ℝ) :=
    confVand uR yR
  let wPt : Fin s → ℝ := fun c => (n (wEmb c) : ℝ)
  have hM'_eq : M'.det = MvPolynomial.eval wPt (listPderiv (List.finRange s) Mpoly.det) := by
    have hstep : ∀ k : ℕ, (hk : k ≤ s) →
        listPderiv ((List.finRange s).take k) Mpoly.det =
          (Matrix.of fun (i j : Fin (2 * d + (r + s))) =>
            if h : 2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < k then
              ((i : ℕ) : MvPolynomial (Fin s) ℝ) *
                MvPolynomial.X ⟨(j : ℕ) - (2 * d + r), by omega⟩ ^ ((i : ℕ) - 1)
            else Mpoly i j).det := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.take_zero, listPderiv, Nat.not_lt_zero, and_false, ↓reduceDIte]
        rfl
      | succ k ih =>
        have htake : (List.finRange s).take (k + 1) =
            (List.finRange s).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp [List.getElem_finRange]
        have happend : ∀ (l1 l2 : List (Fin s)) (g : MvPolynomial (Fin s) ℝ),
            listPderiv (l1 ++ l2) g = listPderiv l2 (listPderiv l1 g) := by
          intro l1 l2 g
          induction l1 generalizing g with
          | nil => rfl
          | cons a l1 ihl => simp [listPderiv, ihl]
        rw [htake, happend, ih (by omega)]
        simp only [listPderiv]
        let col0 : Fin (2 * d + (r + s)) := ⟨2 * d + r + k, by omega⟩
        rw [pderiv_det_single_col ⟨k, by omega⟩ col0]
        · congr 1
          apply Matrix.ext
          intro i j
          simp only [Matrix.of_apply]
          by_cases hjeq : j = col0
          · subst hjeq
            have hcond1 : ¬(2 * d + r ≤ (col0 : ℕ) ∧ (col0 : ℕ) - (2 * d + r) < k) := by
              dsimp [col0]; omega
            have hcond2 : 2 * d + r ≤ (col0 : ℕ) ∧ (col0 : ℕ) - (2 * d + r) < k + 1 := by
              dsimp [col0]; omega
            have hMcol : Mpoly i col0 = MvPolynomial.X ⟨k, by omega⟩ ^ (i : ℕ) := by
              simp only [Mpoly, confVand, Matrix.of_apply, yR, col0,
                show ¬(2 * d + r + k < 2 * d) by omega, ↓reduceDIte,
                show ¬(2 * d + r + k - 2 * d < r) by omega]
              congr 2; ext; dsimp only; omega
            rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), dif_neg hcond1, dif_pos hcond2]
            rw [hMcol, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_same,
              nsmul_eq_mul, smul_eq_mul, mul_one]
            have hidx : (⟨k, by omega⟩ : Fin s) = ⟨(col0 : ℕ) - (2 * d + r), by omega⟩ :=
              Fin.ext (by simp [col0])
            rw [hidx]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hjeq)]
            have hne : (j : ℕ) ≠ 2 * d + r + k := fun h => hjeq (Fin.ext h)
            have hiff : (2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < k) ↔
                (2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < k + 1) := by omega
            by_cases hcond : 2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < k
            · rw [dif_pos hcond, dif_pos (hiff.mp hcond)]
            · rw [dif_neg hcond, dif_neg (fun h => hcond (hiff.mpr h))]
        · intro i j hjne
          simp only [Matrix.of_apply]
          have hne : (j : ℕ) ≠ 2 * d + r + k := fun h => hjne (Fin.ext h)
          split_ifs with hcond
          · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              show MvPolynomial.pderiv ⟨k, by omega⟩ ((i : ℕ) : MvPolynomial (Fin s) ℝ) = 0 by
                rw [← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin s) ℝ), MvPolynomial.pderiv_C],
              mul_zero, add_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
            simp
          · simp only [Mpoly, confVand, Matrix.of_apply, uR, yR]
            split_ifs with ha hb hc
            · rw [← map_pow, MvPolynomial.pderiv_C]
            · rw [← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin s) ℝ), ← map_pow,
                ← map_mul, MvPolynomial.pderiv_C]
            · rw [← map_pow, MvPolynomial.pderiv_C]
            · rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X,
                Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
              simp
    have hfull := hstep s le_rfl
    rw [show (List.finRange s).take s = List.finRange s by rw [List.take_of_length_le (by simp)]] at hfull
    rw [hfull, RingHom.map_det (MvPolynomial.eval wPt)]
    congr 1
    ext i j
    simp only [M', Matrix.submatrix_apply, mixedVand, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, eRow, finCongr_apply, Fin.val_cast]
    rw [he_eq]
    by_cases h1 : (j : ℕ) < 2 * d
    · have hnot : ¬(2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < s) := by omega
      rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]
      simp only [fMap, h1, ↓reduceDIte, Mpoly, confVand, Matrix.of_apply, uR]
      by_cases hev : (j : ℕ) % 2 = 0
      · simp [hev, hj0n, hj0b]
      · simp [hev, hj1n, hj1b]
    · by_cases h2 : (j : ℕ) - 2 * d < r
      · have hnot : ¬(2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < s) := by omega
        have hv : b (vEmb ⟨(j : ℕ) - 2 * d, h2⟩) = false := (hmem_v _).2
        rw [dif_neg hnot]
        simp only [fMap, h1, h2, ↓reduceDIte, Mpoly, confVand, Matrix.of_apply, yR, hv,
          Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_pow, MvPolynomial.eval_C]
      · have hcond : 2 * d + r ≤ (j : ℕ) ∧ (j : ℕ) - (2 * d + r) < s := by
          have := j.2; omega
        have hw : b (wEmb ⟨(j : ℕ) - 2 * d - r, by omega⟩) = true := (hmem_w _).2
        rw [dif_pos hcond]
        simp only [fMap, h1, h2, ↓reduceDIte, hw, ↓reduceIte, map_mul, map_natCast, map_pow,
          MvPolynomial.eval_X, wPt]
        have hidx : (⟨(j : ℕ) - 2 * d - r, by omega⟩ : Fin s) =
            ⟨(j : ℕ) - (2 * d + r), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
  -- Apply `det_confVand_eq_prod` directly: NO 3-part partition needed!
  let zPoly : Fin (2 * d + (r + s)) → MvPolynomial (Fin s) ℝ := fun j =>
    if h : (j : ℕ) < 2 * d then uR ⟨(j : ℕ) / 2, by omega⟩
    else yR ⟨(j : ℕ) - 2 * d, by omega⟩
  let E : Finset (Fin (2 * d + (r + s)) × Fin (2 * d + (r + s))) :=
    (univ ×ˢ univ).filter fun p => p.1 < p.2 ∧ n (e p.1) ≠ n (e p.2)
  have hE_eq : E = ((univ ×ˢ univ).filter fun p : Fin (2 * d + (r + s)) × Fin (2 * d + (r + s)) =>
      p.1 < p.2 ∧ ¬((p.1 : ℕ) < 2 * d ∧ (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1)) := by
    ext ⟨k₁, k₂⟩
    simp only [E, mem_filter, mem_product, mem_univ, true_and, Fin.lt_def]
    refine and_congr_right fun hlt => ?_
    have he_n : ∀ k : Fin (2 * d + (r + s)), n (e k) =
        if h1 : (k : ℕ) < 2 * d then uEmb ⟨(k : ℕ) / 2, by omega⟩
        else if h2 : (k : ℕ) - 2 * d < r then n (vEmb ⟨(k : ℕ) - 2 * d, h2⟩)
        else n (wEmb ⟨(k : ℕ) - 2 * d - r, by omega⟩) := by
      intro k
      rw [he_eq]
      dsimp only [fMap]
      split_ifs <;> simp [hj0n, hj1n]
    constructor
    · rintro hne ⟨h1, h2, h3⟩
      apply hne
      rw [he_n, he_n]
      simp only [h1, show (k₂ : ℕ) < 2 * d by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    · intro hnot heq
      apply hnot
      have hk_ne : e k₁ ≠ e k₂ := e.injective.ne (by intro h; rw [h] at hlt; exact lt_irrefl _ hlt)
      have hb_ne : b (e k₁) ≠ b (e k₂) := fun hb => hk_ne (hinj (Prod.ext heq hb))
      have hmem_dbl : n (e k₁) ∈ dblSites := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨e k₁, mem_univ _, rfl⟩, ?_⟩
        cases hb1 : b (e k₁) <;> cases hb2 : b (e k₂)
        · exact absurd (hb1.trans hb2.symm) hb_ne
        · exact ⟨⟨e k₁, rfl, hb1⟩, ⟨e k₂, heq.symm, hb2⟩⟩
        · exact ⟨⟨e k₂, heq.symm, hb2⟩, ⟨e k₁, rfl, hb1⟩⟩
        · exact absurd (hb1.trans hb2.symm) hb_ne
      have hk1_lt : (k₁ : ℕ) < 2 * d := by
        by_contra hge
        rw [he_eq] at hmem_dbl
        dsimp only [fMap] at hmem_dbl
        rw [dif_neg hge] at hmem_dbl
        split_ifs at hmem_dbl with h2
        · exact (hmem_v _).1 hmem_dbl
        · exact (hmem_w _).1 hmem_dbl
      have hk2_lt : (k₂ : ℕ) < 2 * d := by
        by_contra hge
        rw [heq, he_eq] at hmem_dbl
        dsimp only [fMap] at hmem_dbl
        rw [dif_neg hge] at hmem_dbl
        split_ifs at hmem_dbl with h2
        · exact (hmem_v _).1 hmem_dbl
        · exact (hmem_w _).1 hmem_dbl
      rw [he_n, he_n] at heq
      simp only [hk1_lt, hk2_lt, ↓reduceDIte] at heq
      have hdiv := congrArg Fin.val (uEmb.injective heq); dsimp only at hdiv
      omega
  have hdet_E : Mpoly.det = ∏ p ∈ E, (zPoly p.2 - zPoly p.1) := by
    rw [hE_eq]
    exact det_confVand_eq_prod uR yR
  have hev_zPoly : ∀ k : Fin (2 * d + (r + s)), MvPolynomial.eval wPt (zPoly k) = (n (e k) : ℝ) := by
    intro k
    rw [he_eq]
    dsimp only [zPoly, uR, yR, fMap]
    split_ifs with h1 h2
    · simp [hj0n]
    · simp [hj1n]
    · simp
    · simp [wPt]
  have hpderiv_zPoly : ∀ (c : Fin s) (k : Fin (2 * d + (r + s))),
      MvPolynomial.pderiv c (zPoly k) = if (k : ℕ) = 2 * d + r + (c : ℕ) then 1 else 0 := by
    intro c k
    dsimp only [zPoly, uR, yR]
    split_ifs with h1 h2 h3
    · rw [MvPolynomial.pderiv_C]; omega
    · rw [MvPolynomial.pderiv_C]
    · rw [MvPolynomial.pderiv_C]; omega
    · rw [MvPolynomial.pderiv_C]
    · rw [MvPolynomial.pderiv_X, show (⟨(k : ℕ) - 2 * d - r, by omega⟩ : Fin s) = c by
        ext; dsimp only; omega, Pi.single_eq_same]
    · rw [MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  have hle := abs_eval_listPderiv_prod_le wPt (List.finRange s) E (fun p => zPoly p.2 - zPoly p.1)
    (fun p _ c => by
      rw [map_sub, hpderiv_zPoly, hpderiv_zPoly]
      split_ifs
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨-1, by norm_num, by simp⟩
      · exact ⟨0, by norm_num, by simp⟩)
    (fun p hp => by
      rw [map_sub, hev_zPoly, hev_zPoly]
      have hne : n (e p.1) ≠ n (e p.2) := (mem_filter.mp hp).2.2
      have hneZ : (n (e p.2) : ℤ) - (n (e p.1) : ℤ) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs hneZ)
  rw [hdet_abs, hM'_eq, hdet_E]
  refine hle.trans ?_
  have hcnt : ∀ c : Fin s,
      ((E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0).card : ℝ) ≤ (m : ℝ) := by
    intro c
    let idxC : Fin (2 * d + (r + s)) := ⟨2 * d + r + (c : ℕ), by have := c.2; omega⟩
    have hsub : (E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0) ⊆
        univ.image (fun k : Fin (2 * d + (r + s)) => if k < idxC then (k, idxC) else (idxC, k)) := by
      intro p hp
      have hpE : p ∈ E := (mem_filter.mp hp).1
      have hpne : MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0 := (mem_filter.mp hp).2
      have hlt : p.1 < p.2 := (mem_filter.mp hpE).2.1
      rw [map_sub, hpderiv_zPoly, hpderiv_zPoly] at hpne
      have hor : p.2 = idxC ∨ p.1 = idxC := by
        by_contra hnor
        push Not at hnor
        have h1 : (p.2 : ℕ) ≠ 2 * d + r + (c : ℕ) := fun h => hnor.1 (Fin.ext h)
        have h2 : (p.1 : ℕ) ≠ 2 * d + r + (c : ℕ) := fun h => hnor.2 (Fin.ext h)
        simp [h1, h2] at hpne
      rw [mem_image]
      rcases hor with h2 | h1
      · refine ⟨p.1, mem_univ _, ?_⟩
        rw [if_pos (h2 ▸ hlt)]
        exact Prod.ext rfl h2.symm
      · refine ⟨p.2, mem_univ _, ?_⟩
        rw [if_neg (not_lt.mpr (h1 ▸ hlt.le))]
        exact Prod.ext h1.symm rfl
    have hcard : (E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0).card ≤ m := by
      calc (E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0).card
          ≤ (univ.image (fun k : Fin (2 * d + (r + s)) =>
              if k < idxC then (k, idxC) else (idxC, k))).card := Finset.card_le_card hsub
        _ ≤ (univ : Finset (Fin (2 * d + (r + s)))).card := Finset.card_image_le
        _ = m := by simp [hm_eq]
    exact_mod_cast hcard
  have hprod_cnt : ((List.finRange s).map fun c =>
      ((E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0).card : ℝ)).prod ≤
      (m : ℝ) ^ m := by
    have h1 : ((List.finRange s).map fun c =>
        ((E.filter fun p => MvPolynomial.pderiv c (zPoly p.2 - zPoly p.1) ≠ 0).card : ℝ)).prod ≤
        ((List.finRange s).map fun _ => (m : ℝ)).prod := by
      clear hle hdet_E
      generalize hL : List.finRange s = L
      clear hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_le_mul (hcnt c) ih (List.prod_nonneg fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    have h2 : ((List.finRange s).map fun _ => (m : ℝ)).prod = (m : ℝ) ^ s := by
      simp [List.map_const', List.prod_replicate]
    rw [h2] at h1
    refine h1.trans ?_
    cases m with
    | zero =>
      have : s = 0 := by omega
      simp [this]
    | succ m' =>
      exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos m') (by omega)
  have hprod_eq : ∏ p ∈ E, |MvPolynomial.eval wPt (zPoly p.2 - zPoly p.1)| =
      ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        |(n j' : ℝ) - (n j : ℝ)| := by
    let F : Finset (Fin m × Fin m) := (univ ×ˢ univ).filter fun q => q.1 < q.2 ∧ n q.1 ≠ n q.2
    have hRHS : (∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        |(n j' : ℝ) - (n j : ℝ)|) = ∏ q ∈ F, |(n q.2 : ℝ) - (n q.1 : ℝ)| := by
      simp only [F, Finset.prod_filter, Finset.prod_product]
    rw [hRHS]
    refine prod_bij (fun p _ => if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2.1
      have hne : n (e p.1) ≠ n (e p.2) := (mem_filter.mp hp).2.2
      have hene : e p.1 ≠ e p.2 := e.injective.ne (ne_of_lt hlt)
      simp only [F, mem_filter, mem_product, mem_univ, true_and]
      split_ifs with h
      · exact ⟨h, hne⟩
      · exact ⟨lt_of_le_of_ne (not_lt.mp h) hene.symm, hne.symm⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have hlt1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2.1
      have hlt2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2.1
      split_ifs at h with h1 h2
      · simp only [Prod.ext_iff] at h; exact Prod.ext (e.injective h.1) (e.injective h.2)
      · simp only [Prod.ext_iff] at h
        have e1 := e.injective h.1; have e2 := e.injective h.2
        exfalso; exact lt_asymm hlt1 (e1 ▸ e2 ▸ hlt2)
      · simp only [Prod.ext_iff] at h
        have e1 := e.injective h.1; have e2 := e.injective h.2
        exfalso; exact lt_asymm hlt1 (e1 ▸ e2 ▸ hlt2)
      · simp only [Prod.ext_iff] at h; exact Prod.ext (e.injective h.2) (e.injective h.1)
    · intro q hq
      have hlt : q.1 < q.2 := (mem_filter.mp hq).2.1
      have hne : n q.1 ≠ n q.2 := (mem_filter.mp hq).2.2
      have hne' : e.symm q.1 ≠ e.symm q.2 := e.symm.injective.ne (ne_of_lt hlt)
      by_cases hord : e.symm q.1 < e.symm q.2
      · refine ⟨(e.symm q.1, e.symm q.2), ?_, ?_⟩
        · simp only [E, mem_filter, mem_product, mem_univ, true_and, Equiv.apply_symm_apply]
          exact ⟨hord, hne⟩
        · simp [hlt]
      · refine ⟨(e.symm q.2, e.symm q.1), ?_, ?_⟩
        · simp only [E, mem_filter, mem_product, mem_univ, true_and, Equiv.apply_symm_apply]
          exact ⟨lt_of_le_of_ne (not_lt.mp hord) hne'.symm, hne.symm⟩
        · simp [not_lt.mpr hlt.le]
    · intro p _
      rw [map_sub, hev_zPoly, hev_zPoly]
      split_ifs with h
      · rfl
      · exact abs_sub_comm _ _
  rw [hprod_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right hprod_cnt (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)

/-! ## 4. Submatrix bounds for `Wmat` and `Bmat` -/

/-- Multilinearity of determinant in columns. -/
theorem det_col_linear_comb {m : ℕ} (c0 c1 : Fin m → ℝ) (V0 V1 : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun i j => c0 j * V0 i j + c1 j * V1 i j).det =
      ∑ b : Fin m → Bool, (∏ j : Fin m, if b j then c1 j else c0 j) *
        (Matrix.of fun i j => if b j then V1 i j else V0 i j).det := by
  simp_rw [Matrix.det_apply, Matrix.of_apply, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hterm : ∀ b : Fin m → Bool,
      (∏ j : Fin m, if b j then c1 j else c0 j) *
        (Equiv.Perm.sign σ • ∏ j : Fin m, if b j then V1 (σ j) j else V0 (σ j) j) =
      Equiv.Perm.sign σ • ∏ j : Fin m,
        (if b j then c1 j * V1 (σ j) j else c0 j * V0 (σ j) j) := by
    intro b
    simp only [Units.smul_def, zsmul_eq_mul]
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1; refine prod_congr rfl fun j _ => by cases b j <;> simp
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun j (bit : Bool) => if bit then c1 j * V1 (σ j) j else c0 j * V0 (σ j) j)]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- Submatrix determinant bound for `Wmat m K N`. -/
theorem abs_det_Wmat_submatrix_le {m K N : ℕ} (f : Fin m → Fin N ⊕ Fin N) :
    |((Wmat m K N).submatrix id f).det| ≤
      (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
        (∏ j : Fin m, (Dpoly K (siteIdx (f j) : ℝ))⁻¹) *
        ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ siteIdx (f j) ≠ siteIdx (f j')),
          |((siteIdx (f j') : ℝ)) - ((siteIdx (f j) : ℝ))| := by
  let n : Fin m → ℕ := fun j => siteIdx (f j)
  let H : Fin m → ℝ := fun j => ∑ ℓ ∈ Ico 1 (K + 1), ((n j : ℝ) + (ℓ : ℝ))⁻¹
  let c0 : Fin m → ℝ := fun j => match f j with | Sum.inl _ => 1 | Sum.inr _ => H j
  let c1 : Fin m → ℝ := fun j => match f j with | Sum.inl _ => 0 | Sum.inr _ => -1
  let V0 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (n j : ℝ) ^ (i : ℕ)
  let V1 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ((i : ℕ) : ℝ) * (n j : ℝ) ^ ((i : ℕ) - 1)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => c0 j * V0 i j + c1 j * V1 i j
  have hfac : (Wmat m K N).submatrix id f =
      A * Matrix.diagonal (fun j : Fin m => (Dpoly K (n j : ℝ))⁻¹) := by
    ext i j
    simp only [Matrix.submatrix_apply, id, Matrix.mul_diagonal, Wmat, A, V0, V1, Matrix.of_apply,
      c0, c1]
    cases hfj : f j with
    | inl r =>
      have hnj : n j = (r : ℕ) + 1 := by simp [n, hfj, siteIdx]
      simp [w0, hnj, div_eq_mul_inv]
    | inr r =>
      have hnj : n j = (r : ℕ) + 1 := by simp [n, hfj, siteIdx]
      simp only [w1, hnj, H]
      rw [div_eq_mul_inv]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
    abs_of_nonneg (prod_nonneg fun j _ => (inv_nonneg.mpr (Dpoly_pos (Nat.cast_nonneg _)).le))]
  have hA_le : |A.det| ≤ (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
      ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        |(n j' : ℝ) - (n j : ℝ)| := by
    rw [show A.det = ∑ b : Fin m → Bool, (∏ j : Fin m, if b j then c1 j else c0 j) *
        (mixedVand n b).det by
      simpa [A, mixedVand, V0, V1] using det_col_linear_comb c0 c1 V0 V1]
    have hcoeff : ∀ (b : Fin m → Bool) (j : Fin m), |if b j then c1 j else c0 j| ≤ (K : ℝ) + 1 := by
      intro b j
      have hH_nn : 0 ≤ H j := sum_nonneg fun _ _ => by positivity
      have hH_le : H j ≤ (K : ℝ) := by
        calc H j ≤ ∑ _ℓ ∈ Ico 1 (K + 1), (1 : ℝ) := sum_le_sum fun ℓ hℓ => by
              have h1 : (1 : ℝ) ≤ (n j : ℝ) + (ℓ : ℝ) := by
                have := (mem_Ico.mp hℓ).1; exact_mod_cast (show 1 ≤ n j + ℓ by omega)
              rw [inv_le_one_iff₀]; right; exact h1
          _ = (K : ℝ) := by simp [Nat.card_Ico]
      cases hfj : f j <;> cases b j <;> simp only [c0, c1, hfj, Bool.false_eq_true, ↓reduceIte,
        abs_one, abs_zero, abs_neg]
      · linarith [Nat.cast_nonneg (α := ℝ) K]
      · linarith [Nat.cast_nonneg (α := ℝ) K]
      · rw [abs_of_nonneg hH_nn]; linarith
      · linarith [Nat.cast_nonneg (α := ℝ) K]
    have hterm : ∀ b : Fin m → Bool,
        |(∏ j : Fin m, if b j then c1 j else c0 j) * (mixedVand n b).det| ≤
          ((K : ℝ) + 1) ^ m * ((m : ℝ) ^ m *
            ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
              |(n j' : ℝ) - (n j : ℝ)|) := by
      intro b
      rw [abs_mul, Finset.abs_prod]
      have hpc : (∏ j : Fin m, |if b j then c1 j else c0 j|) ≤ ((K : ℝ) + 1) ^ m := by
        calc ∏ j : Fin m, |if b j then c1 j else c0 j|
            ≤ ∏ _j : Fin m, ((K : ℝ) + 1) := by gcongr with j _; exact hcoeff b j
          _ = ((K : ℝ) + 1) ^ m := by simp
      by_cases hinj : Function.Injective fun j : Fin m => (n j, b j)
      · exact mul_le_mul hpc (abs_det_mixedVand_le n b hinj) (abs_nonneg _) (by positivity)
      · rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨j₁, j₂, hpair, hne⟩ := hinj
        simp only [Prod.ext_iff] at hpair
        have hdet0 : (mixedVand n b).det = 0 :=
          Matrix.det_zero_of_column_eq hne fun i => by simp [mixedVand, hpair.1, hpair.2]
        rw [hdet0, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _))
    calc |∑ b : Fin m → Bool, (∏ j : Fin m, if b j then c1 j else c0 j) * (mixedVand n b).det|
        ≤ ∑ b : Fin m → Bool, |(∏ j : Fin m, if b j then c1 j else c0 j) * (mixedVand n b).det| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin m → Bool, ((K : ℝ) + 1) ^ m * ((m : ℝ) ^ m *
            ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
              |(n j' : ℝ) - (n j : ℝ)|) := sum_le_sum fun b _ => hterm b
      _ = (2 : ℝ) ^ m * (((K : ℝ) + 1) ^ m * ((m : ℝ) ^ m *
            ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
              |(n j' : ℝ) - (n j : ℝ)|)) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; rfl
      _ = (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
            ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
              |(n j' : ℝ) - (n j : ℝ)| := by
          rw [mul_pow, mul_pow]; ring
  calc |A.det| * ∏ j : Fin m, (Dpoly K (n j : ℝ))⁻¹
      ≤ ((2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
          ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            |(n j' : ℝ) - (n j : ℝ)|) * ∏ j : Fin m, (Dpoly K (n j : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hA_le
          (prod_nonneg fun j _ => inv_nonneg.mpr (Dpoly_pos (Nat.cast_nonneg _)).le)
    _ = _ := by ring

/-- Submatrix determinant bound for `Bmat m N`. -/
theorem abs_det_Bmat_submatrix_le {m N : ℕ} (f : Fin m → Fin N ⊕ Fin N)
    (hf : Function.Injective f) :
    |((Bmat m N).submatrix f id).det| ≤
      (m : ℝ) ^ m *
        (∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹)) *
        (∏ j : Fin m, (2 : ℝ)⁻¹ ^ (siteIdx (f j))) *
        ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ siteIdx (f j) ≠ siteIdx (f j')),
          |((siteIdx (f j') : ℝ)) - ((siteIdx (f j) : ℝ))| := by
  let n : Fin m → ℕ := fun j => siteIdx (f j)
  let b : Fin m → Bool := fun j => match f j with | Sum.inl _ => false | Sum.inr _ => true
  have hinj : Function.Injective fun j : Fin m => (n j, b j) := by
    intro j₁ j₂ h
    simp only [Prod.ext_iff, n, b] at h
    apply hf
    cases hf1 : f j₁ <;> cases hf2 : f j₂ <;> simp [hf1, hf2, siteIdx] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let T : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => (binomP (k : ℕ) : ℝ[X]).coeff (i : ℕ)
  have hT_det : T.det = ∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹) := by
    have htri : T.BlockTriangular id := by
      intro i k hik
      have hlt : (k : ℕ) < (i : ℕ) := Fin.lt_def.mp hik
      simp only [T, Matrix.of_apply]
      apply coeff_eq_zero_of_natDegree_lt
      have hdeg : (binomP (k : ℕ) : ℝ[X]).natDegree ≤ (k : ℕ) := by
        rw [binomP]
        exact (natDegree_C_mul_le (((k : ℕ).factorial : ℝ)⁻¹) (descPochhammer ℝ (k : ℕ))).trans
          (by simp)
      omega
    rw [Matrix.det_of_isUpperTriangular htri]
    refine prod_congr rfl fun k _ => ?_
    simp only [T, Matrix.of_apply, binomP, coeff_C_mul]
    have hmon : (descPochhammer ℝ (k : ℕ)).Monic := monic_descPochhammer ℝ (k : ℕ)
    have hdeg : (descPochhammer ℝ (k : ℕ)).natDegree = (k : ℕ) := by simp
    rw [show (descPochhammer ℝ (k : ℕ)).coeff (k : ℕ) = (descPochhammer ℝ (k : ℕ)).leadingCoeff by
      rw [leadingCoeff, hdeg], hmon.leadingCoeff, mul_one]
  have hfac : (Bmat m N).submatrix f id =
      Matrix.diagonal (fun j : Fin m => (2 : ℝ)⁻¹ ^ (n j)) * ((mixedVand n b)ᵀ * T) := by
    ext j k
    rw [Matrix.diagonal_mul]
    simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, Matrix.transpose_apply,
      Bmat, mixedVand, T, Matrix.of_apply]
    have hdeg : (binomP (k : ℕ) : ℝ[X]).natDegree < m := by
      rw [binomP]
      have h1 := (natDegree_C_mul_le (((k : ℕ).factorial : ℝ)⁻¹) (descPochhammer ℝ (k : ℕ))).trans
        (by simp : (descPochhammer ℝ (k : ℕ)).natDegree ≤ (k : ℕ))
      have := k.2; omega
    cases hfj : f j with
    | inl r =>
      have hnj : n j = (r : ℕ) + 1 := by simp [n, hfj, siteIdx]
      have hbj : b j = false := by simp [b, hfj]
      simp only [hnj, hbj, Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by ring
    | inr r =>
      have hnj : n j = (r : ℕ) + 1 := by simp [n, hfj, siteIdx]
      have hbj : b j = true := by simp [b, hfj]
      simp only [hnj, hbj, ↓reduceIte]
      congr 1
      have hderiv_eval : ∀ P : ℝ[X], P.natDegree < m → ∀ t : ℝ,
          (Polynomial.derivative P).eval t =
            ∑ i : Fin m, ((i : ℕ) : ℝ) * t ^ ((i : ℕ) - 1) * P.coeff (i : ℕ) := by
        intro P hP t
        have hPeq : P = ∑ i : Fin m, C (P.coeff (i : ℕ)) * X ^ (i : ℕ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) m]
          exact as_sum_range_C_mul_X_pow' P hP
        conv_lhs => rw [hPeq]
        rw [map_sum, eval_finsetSum]
        refine sum_congr rfl fun i _ => ?_
        rw [derivative_C_mul, derivative_X_pow]
        cases hi : (i : ℕ) with
        | zero => simp
        | succ i' => simp [Nat.cast_add, Nat.cast_one]; ring
      exact hderiv_eval (binomP (k : ℕ)) hdeg _
  have hnn1 : 0 ≤ ∏ j : Fin m, (2 : ℝ)⁻¹ ^ n j := prod_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹) := prod_nonneg fun _ _ => by positivity
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, hT_det,
    abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  have hmv := abs_det_mixedVand_le n b hinj
  calc (∏ j : Fin m, (2 : ℝ)⁻¹ ^ n j) * (|(mixedVand n b).det| *
        ∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹))
      ≤ (∏ j : Fin m, (2 : ℝ)⁻¹ ^ n j) *
        (((m : ℝ) ^ m * ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)|) *
        ∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmv hnn2) hnn1
    _ = _ := by ring

end FourNum.LogGas
