module

public import Mathlib
public import HexagonProofs.FourNum.NVClosed
public import HexagonProofs.FourNum.NVBlockData

@[expose] public section

/-!
# NonVanishing, part 3: the reduced blocks and their determinants

The two blocks of Lemma 5.1 at `α = 2`:

* `Msmall m₀ K₀ c₂ c₃ = ℳ_{m₀}^{(K₀)}(2; 0, c₂, c₃; 0)`;
* `B1 m₀ K₀ c₂ c₃ = B^{(1)}_{m₀,K₀}(2; c₂, c₃)`.

Both are `∑_{ℓ₁<K₀} (-1)^{ℓ₁} C(K₀-1, ℓ₁) binom(-(ℓ₁+1), i) g(ℓ₁, k)` for row functionals `g`
that are linear in `(c₂, c₃)`. Their determinants are computed exactly: the matrices at
`(c₂,c₃) = (1,0), (0,1)` are identified with explicit rational matrices by kernel evaluation,
and the LU certificates of `NVBlockData` together with interpolation (`det_hom_of_interp`) give
`det = cont · P^{hom}(c₂, c₃)` with the polynomials of `CertA2`.
-/

namespace FourNum.NV

open Finset Matrix FourNum.Certificates.NonVanishingA2

/-- Row functional of `ℳ_{m₀}^{(K₀)}(2; 0, c₂, c₃; 0)`: `N_ℓ((t choose k); 0)` at `c₁ = 0`. -/
noncomputable def g0 (c2 c3 : ℚ) (l k : ℕ) : ℚ := Nclosed (2 : ℚ) 0 c2 c3 0 l k

/-- Row functional of `B^{(1)}`. -/
noncomputable def g1 (c2 c3 : ℚ) (l1 k1 : ℕ) : ℚ :=
  -(2 : ℚ) ^ l1 * (Zeta3.gbinom (-((l1 + 1 : ℕ) : ℤ)) k1 : ℚ) * Tsum (2 : ℚ) 0 c2 c3 l1
    + c3 * (harmonic l1 : ℚ) * ∑ r ∈ range k1, qc (l1 + 1) k1 r
    - c3 * ∑ r ∈ range k1, qc (l1 + 1) k1 r * (harmonic r : ℚ)
    - c2 * ∑ r ∈ range k1, qc (l1 + 1) k1 r * ∑ j ∈ range r, (dcoef r j : ℚ)

/-- `∑_{ℓ₁<K₀} (-1)^{ℓ₁} C(K₀-1, ℓ₁) binom(-(ℓ₁+1), i) g(ℓ₁, k)`. -/
def lagr (K0 : ℕ) (g : ℕ → ℕ → ℚ) (m0 : ℕ) : Matrix (Fin m0) (Fin m0) ℚ :=
  Matrix.of fun i k => ∑ l1 ∈ range K0, (-1 : ℚ) ^ l1 * (((K0 - 1).choose l1 : ℕ) : ℚ) *
    (Zeta3.gbinom (-((l1 + 1 : ℕ) : ℤ)) i : ℚ) * g l1 k

/-- `ℳ_{m₀}^{(K₀)}(2; 0, c₂, c₃; 0)`. -/
noncomputable def Msmall (m0 K0 : ℕ) (c2 c3 : ℚ) : Matrix (Fin m0) (Fin m0) ℚ :=
  lagr K0 (fun l1 k => g0 c2 c3 (l1 + 1) k) m0

/-- `B^{(1)}_{m₀,K₀}(2; c₂, c₃)`. -/
noncomputable def B1 (m0 K0 : ℕ) (c2 c3 : ℚ) : Matrix (Fin m0) (Fin m0) ℚ :=
  lagr K0 (g1 c2 c3) m0

/-! ## Linearity in `(c₂, c₃)` -/

theorem Tsum_lin (c2 c3 : ℚ) (l : ℕ) :
    Tsum (2 : ℚ) 0 c2 c3 l = c2 * Tsum (2 : ℚ) 0 1 0 l + c3 * Tsum (2 : ℚ) 0 0 1 l := by
  simp only [Tsum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

theorem g0_lin (c2 c3 : ℚ) (l k : ℕ) : g0 c2 c3 l k = c2 * g0 1 0 l k + c3 * g0 0 1 l k := by
  simp only [g0, Nclosed]
  rw [Tsum_lin c2 c3 l]
  ring

theorem g1_lin (c2 c3 : ℚ) (l k : ℕ) : g1 c2 c3 l k = c2 * g1 1 0 l k + c3 * g1 0 1 l k := by
  simp only [g1]
  rw [Tsum_lin c2 c3 l]
  ring

theorem lagr_lin (K0 m0 : ℕ) (g h : ℕ → ℕ → ℚ) (a b : ℚ) :
    lagr K0 (fun l k => a * g l k + b * h l k) m0 = a • lagr K0 g m0 + b • lagr K0 h m0 := by
  ext i k
  simp only [lagr, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Msmall_lin (m0 K0 : ℕ) (c2 c3 : ℚ) :
    Msmall m0 K0 c2 c3 = c2 • Msmall m0 K0 1 0 + c3 • Msmall m0 K0 0 1 := by
  rw [Msmall, Msmall, Msmall, ← lagr_lin]
  congr 1
  funext l k
  exact g0_lin c2 c3 _ k

theorem B1_lin (m0 K0 : ℕ) (c2 c3 : ℚ) :
    B1 m0 K0 c2 c3 = c2 • B1 m0 K0 1 0 + c3 • B1 m0 K0 0 1 := by
  rw [B1, B1, B1, ← lagr_lin]
  congr 1
  funext l k
  exact g1_lin c2 c3 l k

/-! ## Identification with the explicit matrices (kernel evaluation) -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Msmall67_2 : Msmall 6 7 1 0 = MS67_2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Msmall67_3 : Msmall 6 7 0 1 = MS67_3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B167_2 : B1 6 7 1 0 = BB67_2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B167_3 : B1 6 7 0 1 = BB67_3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Msmall78_2 : Msmall 7 8 1 0 = MS78_2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Msmall78_3 : Msmall 7 8 0 1 = MS78_3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B178_2 : B1 7 8 1 0 = BB78_2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B178_3 : B1 7 8 0 1 = BB78_3 := by decide +kernel

/-! ## The determinants -/

theorem det_Msmall67 (c2 c3 : ℚ) :
    (Msmall 6 7 c2 c3).det = ((1 : ℚ) / 137168640000) * lhom P_6_7 6 c2 c3 := by
  rw [Msmall_lin, Msmall67_2, Msmall67_3]
  exact det_hom_of_interp _ _ _ cert_lengths.1 _ MS67_dets c2 c3

theorem det_B167 (c2 c3 : ℚ) :
    (B1 6 7 c2 c3).det = ((1 : ℚ) / 37324800) * lhom Q_6_7 6 c2 c3 := by
  rw [B1_lin, B167_2, B167_3]
  exact det_hom_of_interp _ _ _ cert_lengths.2.1 _ BB67_dets c2 c3

theorem det_Msmall78 (c2 c3 : ℚ) :
    (Msmall 7 8 c2 c3).det = ((49 : ℚ) / 217678233600000000) * lhom P_7_8 7 c2 c3 := by
  rw [Msmall_lin, Msmall78_2, Msmall78_3]
  exact det_hom_of_interp _ _ _ cert_lengths.2.2.1 _ MS78_dets c2 c3

theorem det_B178 (c2 c3 : ℚ) :
    (B1 7 8 c2 c3).det = ((2401 : ℚ) / 725594112000000) * lhom Q_7_8 7 c2 c3 := by
  rw [B1_lin, B178_2, B178_3]
  exact det_hom_of_interp _ _ _ cert_lengths.2.2.2 _ BB78_dets c2 c3

/-- **Lemma 5.2(1)**, block form: for `(c₂, c₃) ≠ (0, 0)`, one of the shapes `(6,7)`, `(7,8)` has
both reduced blocks nonsingular. -/
theorem blocks_ne_zero (c2 c3 : ℚ) (hc : c2 ≠ 0 ∨ c3 ≠ 0) :
    ((Msmall 6 7 c2 c3).det ≠ 0 ∧ (B1 6 7 c2 c3).det ≠ 0) ∨
      ((Msmall 7 8 c2 c3).det ≠ 0 ∧ (B1 7 8 c2 c3).det ≠ 0) := by
  rw [det_Msmall67, det_B167, det_Msmall78, det_B178]
  rcases coprime_hom c2 c3 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mul_ne_zero (by norm_num) h1, mul_ne_zero (by norm_num) h2⟩
  · exact Or.inr ⟨mul_ne_zero (by norm_num) h1, mul_ne_zero (by norm_num) h2⟩

end FourNum.NV
