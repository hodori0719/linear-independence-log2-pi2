module

public import HexagonProofs.Zeta3
public import HexagonProofs.B0Cert
public import HexagonProofs.PiSq

@[expose] public section

/-!
# Main theorem: `1, π², ζ(3)` are linearly independent over `ℚ`

* `nonvan_of_lemma4`: Lemma 4 (the mod-`p` congruence for `det(p³ L)`) together with the
  kernel-checked values of `det B⁽⁰⁾(8,1)` and `det B⁽⁰⁾(8,2)` gives property (C).
  This uses `L = E · R` and `𝒩 = P · R`, where `R` is the matrix of the rows `N_{ℓ,k}` and `P` is
  lower triangular with diagonal `±1`.
* `main`: linear independence from (A), (B) and Lemma 4.
-/

open Polynomial Finset Filter

namespace Zeta3

/-! ## `𝒩` and `L` as combinations of the rows `N_{ℓ,k}` -/

/-- The matrix of rows `N_{ℓ,k}(X)`, `ℓ = 1, …, m`. -/
noncomputable def Rmat (c : Coeffs) (N m : ℕ) : Matrix (Fin m) (Fin m) ℚ[X] :=
  Matrix.of fun ℓ k => Nl c N ((ℓ : ℕ) + 1) k

/-- `P_{j,ℓ} = (-1)^ℓ binom(j, ℓ)` for `ℓ ≤ j`: `𝒩 = P · R`. -/
def Pmat (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j ℓ => if (ℓ : ℕ) ≤ j then (-1) ^ (ℓ : ℕ) * (((j : ℕ).choose ℓ : ℕ) : ℚ) else 0

/-- `E_{i,ℓ} = (-1)^ℓ binom(m-1, ℓ) binom(-(ℓ+1), i)`: `L = E · R`. -/
def Emat (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i ℓ =>
    (-1) ^ (ℓ : ℕ) * (((m - 1).choose ℓ : ℕ) : ℚ) * (gbinom (-((ℓ : ℤ) + 1)) i : ℚ)

lemma Nmat_eq (c : Coeffs) (N m : ℕ) : Nmat c N m = (Pmat m).map C * Rmat c N m := by
  refine Matrix.ext fun j k => ?_
  simp only [Nmat, Pmat, Rmat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => C (if ℓ ≤ (j : ℕ) then (-1) ^ ℓ *
      (((j : ℕ).choose ℓ : ℕ) : ℚ) else 0) * Nl c N (ℓ + 1) k) m]
  rw [← Finset.sum_range_add_sum_Ico _ (show (j : ℕ) + 1 ≤ m from j.2)]
  rw [Finset.sum_eq_zero (s := Ico ((j : ℕ) + 1) m), add_zero]
  · apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    rw [if_pos (by omega)]
  · intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    rw [if_neg (by omega)]
    simp

lemma Lmat_eq (c : Coeffs) (N m : ℕ) : Lmat c N m = (Emat m).map C * Rmat c N m := by
  refine Matrix.ext fun i k => ?_
  simp only [Lmat, Emat, Rmat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => C ((-1) ^ ℓ * (((m - 1).choose ℓ : ℕ) : ℚ) *
      (gbinom (-((ℓ : ℤ) + 1)) i : ℚ)) * Nl c N (ℓ + 1) k) m]

lemma Pmat_lower (m : ℕ) : (Pmat m).IsLowerTriangular := by
  intro i j h
  rw [OrderDual.toDual_lt_toDual] at h
  simp only [Pmat, Matrix.of_apply]
  rw [if_neg (by rw [Fin.lt_def] at h; omega)]

lemma det_Pmat_ne_zero (m : ℕ) : (Pmat m).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (Pmat_lower m)]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  simp [Pmat]

lemma det_map_C (A : Matrix (Fin m) (Fin m) ℚ) : (A.map C).det = C A.det :=
  (RingHom.map_det C A).symm

lemma eval_D (c : Coeffs) (N m : ℕ) (x : ℚ) :
    (D c N m).eval x = (Pmat m).det * (Rmat c N m).det.eval x := by
  rw [D, Nmat_eq, Matrix.det_mul, det_map_C, eval_mul, eval_C]

lemma eval_detL (c : Coeffs) (N m : ℕ) (x : ℚ) :
    (Lmat c N m).det.eval x = (Emat m).det * (Rmat c N m).det.eval x := by
  rw [Lmat_eq, Matrix.det_mul, det_map_C, eval_mul, eval_C]

/-- `det L(x) ≠ 0 → det 𝒩(x) ≠ 0`. -/
lemma eval_D_ne_zero_of_L (c : Coeffs) (N m : ℕ) (x : ℚ)
    (h : (Lmat c N m).det.eval x ≠ 0) : (D c N m).eval x ≠ 0 := by
  rw [eval_D]
  rw [eval_detL] at h
  exact mul_ne_zero (det_Pmat_ne_zero m) (right_ne_zero_of_mul h)

/-! ## Lemma 4 and property (C) -/

/-- **Lemma 4** at `(m₀, N₀) = (8, 1)`: for every odd prime `p > 9` and integer `X₀`,
`det(p³ L^{(p, 8p)}(X₀)) ≡ c₃^{8p} det B⁽⁰⁾(8,1)^{p-1} det B⁽⁰⁾(8,2) (mod p)`.
Stated in the weak form "the difference is `0` or has `p`-adic valuation `≥ 1`", which is all
that is used. -/
def Lemma4Statement : Prop :=
  ∀ (c : Coeffs) (p : ℕ), p.Prime → 9 < p → ∀ X0 : ℤ,
    (p : ℚ) ^ (3 * (8 * p)) * (Lmat c p (8 * p)).det.eval (X0 : ℚ) -
        (c.c3 : ℚ) ^ (8 * p) * (B0 8 1).det ^ (p - 1) * (B0 8 2).det = 0 ∨
      1 ≤ padicValRat p ((p : ℚ) ^ (3 * (8 * p)) * (Lmat c p (8 * p)).det.eval (X0 : ℚ) -
        (c.c3 : ℚ) ^ (8 * p) * (B0 8 1).det ^ (p - 1) * (B0 8 2).det)

/-- A nonzero rational has `p`-adic valuation `0` for every prime `p` larger than its numerator
and denominator. -/
lemma padicValRat_eq_zero_of_large (q : ℚ) (hq : q ≠ 0) (p : ℕ) [Fact p.Prime]
    (hp1 : q.num.natAbs < p) (hp2 : q.den < p) : padicValRat p q = 0 := by
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hd
    have h1 := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at h1
    have hpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
    have := Nat.le_of_dvd hpos h1
    omega
  have hden : ¬ p ∣ q.den := by
    intro hd
    have := Nat.le_of_dvd q.pos hd
    omega
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum,
    multiplicity_eq_zero_of_not_dvd hden]
  simp

/-- **Property (C)** from Lemma 4 and the certified block determinants. -/
theorem nonvan_of_lemma4 (h4 : Lemma4Statement) (c : Coeffs) (hc : c.c3 ≠ 0) :
    NonVanishing c := by
  set b1 := (B0 8 1).det with hb1
  set b2 := (B0 8 2).det with hb2
  have hb1z : b1 ≠ 0 := det_B0_8_1_ne_zero
  have hb2z : b2 ≠ 0 := det_B0_8_2_ne_zero
  filter_upwards [eventually_gt_atTop (max (max 9 c.c3.natAbs)
    (max (max b1.num.natAbs b1.den) (max b2.num.natAbs b2.den)))] with p hp hprime X0
  have : Fact p.Prime := ⟨hprime⟩
  simp only [max_lt_iff] at hp
  obtain ⟨⟨hp9, hpc⟩, ⟨hpn1, hpd1⟩, ⟨hpn2, hpd2⟩⟩ := hp
  have hc3q : (c.c3 : ℚ) ≠ 0 := by exact_mod_cast hc
  have vc : padicValRat p (c.c3 : ℚ) = 0 := by
    apply padicValRat_eq_zero_of_large _ hc3q
    · simpa using hpc
    · simpa using hprime.one_lt
  have v1 : padicValRat p b1 = 0 := padicValRat_eq_zero_of_large _ hb1z p hpn1 hpd1
  have v2 : padicValRat p b2 = 0 := padicValRat_eq_zero_of_large _ hb2z p hpn2 hpd2
  set b := (c.c3 : ℚ) ^ (8 * p) * b1 ^ (p - 1) * b2 with hb
  have hbz : b ≠ 0 := by
    rw [hb]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc3q) (pow_ne_zero _ hb1z)) hb2z
  have vb : padicValRat p b = 0 := by
    rw [hb, padicValRat.mul (mul_ne_zero (pow_ne_zero _ hc3q) (pow_ne_zero _ hb1z)) hb2z,
      padicValRat.mul (pow_ne_zero _ hc3q) (pow_ne_zero _ hb1z), padicValRat.pow,
      padicValRat.pow, vc, v1, v2]
    simp
  apply eval_D_ne_zero_of_L
  intro hL
  have h := h4 c p hprime hp9 X0
  rw [hL, mul_zero, zero_sub] at h
  rcases h with h | h
  · exact hbz (neg_eq_zero.mp h)
  · rw [padicValRat.neg, vb] at h
    exact absurd h (by norm_num)

/-! ## Main theorem -/

/-- The inputs of the proof that are not yet formalized. -/
structure Inputs : Prop where
  /-- (A): Lemma 2 (entrywise valuations, clearing integer) with the prime number theorem. -/
  den : ∀ c : Coeffs, DenomBound c
  /-- (B): Lemma 1(1) (contour identity), Lemma 1(2) (`det 𝒩 = ± det M`), Lemma 3
  (Andréief + potential theory) and the certified witness `ρ₉₀`. -/
  anal : ∀ c : Coeffs, AnalyticBound c
  /-- Lemma 4 (mod-`p` block diagonalization of `p³ L`). -/
  lemma4 : Lemma4Statement

/-- **Main theorem.** `1, π², ζ(3)` are linearly independent over `ℚ`. -/
theorem main (H : Inputs) : LinearIndependent ℚ ![(1 : ℝ), Real.pi ^ 2, zeta3] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  have v0 : (![(1 : ℝ), Real.pi ^ 2, zeta3] : Fin 3 → ℝ) 0 = 1 := rfl
  have v1 : (![(1 : ℝ), Real.pi ^ 2, zeta3] : Fin 3 → ℝ) 1 = Real.pi ^ 2 := rfl
  have v2 : (![(1 : ℝ), Real.pi ^ 2, zeta3] : Fin 3 → ℝ) 2 = zeta3 := rfl
  rw [Fin.sum_univ_three, v0, v1, v2] at hg
  simp only [zsmul_eq_mul, mul_one] at hg
  have h2 : g 2 = 0 := by
    by_contra h2
    let c : Coeffs := ⟨6 * g 1, g 2⟩
    have hX : Xtrue c = ((-g 0 : ℤ) : ℝ) := by
      simp only [Xtrue, c]
      push_cast
      linear_combination hg
    exact criterion c (H.den c) (H.anal c) (nonvan_of_lemma4 H.lemma4 c h2) (-g 0) hX
  rw [h2] at hg
  push_cast at hg
  have h1 : g 1 = 0 := by
    by_contra h1
    apply Zeta3.irrational_pi_sq
    refine ⟨(-(g 0 : ℚ)) / (g 1 : ℚ), ?_⟩
    have h1r : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
    linarith
  rw [h1] at hg
  push_cast at hg
  have h0 : g 0 = 0 := by exact_mod_cast (by linarith : (g 0 : ℝ) = 0)
  intro i
  fin_cases i <;> simp [h0, h1, h2]

end Zeta3

#print axioms Zeta3.main
