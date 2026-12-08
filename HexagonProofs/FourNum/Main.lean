module

public import HexagonProofs.FourNum.Defs
public import HexagonProofs.FourNum.Landen
public import HexagonProofs.FourNum.Log2Irrational

@[expose] public section

/-!
# Phase 1A: `{1, log 2, (log 2)², π²}` is linearly independent over `ℚ`

This file contains

* the basis reduction at `a = 2` (Section 2.1), using the formally proved Landen identity
  `Li₂(1/2) = π²/12 - (log 2)²/2` (`FourNum.Li2_half`);
* the degenerate case `c₂ = c₃ = 0`, closed by the formally proved irrationality of `log 2`
  (`FourNum.irrational_log_two`);
* the abstract determinant criterion (`shape_contra`, `criterion`), fully proved;
* the main theorem `linearIndependent_one_log2_log2sq_pisq`, **conditional** on the three
  analytic/arithmetic inputs of the blueprint, packaged as the structure `Phase1Inputs`:
  - `DenomBound`   — Lemmas 3.1 + 3.3 (prime clearing with the 2-adic gain, via PNT);
  - `AnalyticBound` — Lemmas 4.1 + 4.2 with the zero-error 1D Frostman certificates;
  - `NonVanishing`  — Lemma 5.1 (mod-`p` Lucas block diagonalisation) + Lemma 5.2(1)
    (`Res(R_{6,7}, R_{7,8}) ≠ 0`).
  These are hypotheses here.  `NonVanishing` is proved in `FourNum/NVMain.lean`
  (`FourNum.nonVanishing`); `AnalyticBound` is derived in `FourNum/FrostMain.lean` from the
  log-gas reduction (Lemmas 4.1 + 4.2, `FourNum.LogGasBound`) and the kernel-checked Frostman
  certificates.  No `sorry` is used anywhere.

The numerical constants: `c_den(7/6) = 1.428457 ≤ 1.42846`, `c_den(8/7) = 1.396380 ≤ 1.39639`
(blueprint values, rounded outward), and the analytic exponents `E(7/6) = -1.448`,
`E(8/7) = -1.417` certified in Lean by the compact Frostman certificates
(`FourNum/FrostCert*.lean`).  Both sums `c_den + E` are negative.
-/

open Filter Topology

namespace FourNum

/-- `det 𝒩^{(K)}_m(2; ξ)` over `ℝ` with integer coefficients `c₁ c₂ c₃`. -/
noncomputable def Ndet (m K : ℕ) (c₁ c₂ c₃ : ℤ) (ξ : ℝ) : ℝ :=
  (Nmat (2 : ℝ) c₁ c₂ c₃ m K ξ).det

/-- `X_true(2) = c₁ Li₁(1/2) + c₂ Li₂(1/2) + c₃ · ½ Li₁(1/2)²`, with `Li₁(1/2) = log 2`. -/
noncomputable def Xtrue (c₁ c₂ c₃ : ℤ) : ℝ :=
  c₁ * Real.log 2 + c₂ * Li2 (1 / 2) + c₃ * (Real.log 2 ^ 2 / 2)

/-- A shape `(m₀, K₀)`; it is used along `m = m₀ p`, `K = K₀ p`, `p` prime. -/
structure Shape where
  m0 : ℕ
  K0 : ℕ

/-- The shape `(6, 7)` (`κ = 7/6`). -/
def shape67 : Shape := ⟨6, 7⟩
/-- The shape `(7, 8)` (`κ = 8/7`). -/
def shape78 : Shape := ⟨7, 8⟩

/-- **Denominator input** (Lemmas 3.1 and 3.3 at `α = 2`): there is a positive real `D`
(the covolume of the primal lattice) with `log D ≤ (c_den + ε) m²` such that
`D · det 𝒩(u) ∈ ℤ` for every integer specialisation `u` and all integer `c`. -/
def DenomBound (s : Shape) (cden : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, Nat.Prime p → ∃ D : ℝ, 0 < D ∧
    Real.log D ≤ (cden + ε) * ((s.m0 * p : ℕ) : ℝ) ^ 2 ∧
    ∀ c₁ c₂ c₃ u : ℤ, ∃ z : ℤ, D * Ndet (s.m0 * p) (s.K0 * p) c₁ c₂ c₃ u = z

/-- **Analytic input** (Lemmas 4.1 and 4.2 with the 1D Frostman certificate):
`|det 𝒩(X_true)| ≤ exp((E + ε) m²)` for all large primes `p`. -/
def AnalyticBound (s : Shape) (E : ℝ) : Prop :=
  ∀ c₁ c₂ c₃ : ℤ, ∀ ε > 0, ∀ᶠ p in atTop, Nat.Prime p →
    |Ndet (s.m0 * p) (s.K0 * p) c₁ c₂ c₃ (Xtrue c₁ c₂ c₃)|
      ≤ Real.exp ((E + ε) * ((s.m0 * p : ℕ) : ℝ) ^ 2)

/-- **Non-vanishing input** (Lemma 5.1 and the resultant certificate of Lemma 5.2(1)):
for `(c₂, c₃) ≠ (0, 0)` and every integer `u`, one of the shapes `(6,7)`, `(7,8)` has
`det 𝒩(u) ≠ 0` for all large primes `p`. -/
def NonVanishing : Prop :=
  ∀ c₁ c₂ c₃ u : ℤ, (c₂ ≠ 0 ∨ c₃ ≠ 0) →
    ∃ s ∈ ({shape67, shape78} : Set Shape),
      ∀ᶠ p in atTop, Nat.Prime p → Ndet (s.m0 * p) (s.K0 * p) c₁ c₂ c₃ u ≠ 0

/-- The three Phase-1A inputs with the blueprint's certified constants. -/
structure Phase1Inputs : Prop where
  denom67 : DenomBound shape67 (142846 / 100000)
  denom78 : DenomBound shape78 (139639 / 100000)
  analytic67 : AnalyticBound shape67 (-1448 / 1000)
  analytic78 : AnalyticBound shape78 (-1417 / 1000)
  nonvanishing : NonVanishing

/-- **Determinant criterion for one shape.** If `c_den + E < 0`, the denominator and analytic
inputs hold, and `det 𝒩(u) ≠ 0` for all large `p`, then `X_true ≠ u`. -/
theorem shape_contra (s : Shape) (hs : 0 < s.m0) (cden E : ℝ) (hneg : cden + E < 0)
    (hD : DenomBound s cden) (hA : AnalyticBound s E) (c₁ c₂ c₃ u : ℤ)
    (hnv : ∀ᶠ p in atTop, Nat.Prime p → Ndet (s.m0 * p) (s.K0 * p) c₁ c₂ c₃ u ≠ 0) :
    Xtrue c₁ c₂ c₃ ≠ u := by
  intro hX
  set ε : ℝ := -(cden + E) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨N, hN⟩ := ((hD ε hεpos).and ((hA c₁ c₂ c₃ ε hεpos).and hnv)).exists_forall_of_atTop
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  obtain ⟨hDp, hAp, hnvp⟩ := hN p (le_trans (le_max_left _ _) hpN)
  obtain ⟨D, hDpos, hlogD, hint⟩ := hDp hp
  have hAp' := hAp hp
  have hne := hnvp hp
  rw [hX] at hAp'
  obtain ⟨z, hz⟩ := hint c₁ c₂ c₃ u
  set d := Ndet (s.m0 * p) (s.K0 * p) c₁ c₂ c₃ u with hd
  set M : ℝ := ((s.m0 * p : ℕ) : ℝ) ^ 2 with hM
  have hMpos : 0 < M := by
    have : 0 < s.m0 * p := Nat.mul_pos hs (by have := hp.two_le; omega)
    rw [hM]; positivity
  -- |D d| ≥ 1
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    exact hne (by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hDpos.ne'
      · exact h)
  have h1 : (1 : ℝ) ≤ |D * d| := by
    rw [hz]
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast this
  -- |d| ≥ exp(-log D)
  have h2 : Real.exp (-Real.log D) ≤ |d| := by
    rw [Real.exp_neg, Real.exp_log hDpos, abs_mul, abs_of_pos hDpos] at *
    rw [inv_eq_one_div, div_le_iff₀ hDpos]
    linarith
  have h3 : Real.exp (-((cden + ε) * M)) ≤ Real.exp ((E + ε) * M) := by
    calc Real.exp (-((cden + ε) * M)) ≤ Real.exp (-Real.log D) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ |d| := h2
      _ ≤ Real.exp ((E + ε) * M) := hAp'
  rw [Real.exp_le_exp] at h3
  have : (cden + E + 2 * ε) * M ≥ 0 := by nlinarith
  have hneg' : cden + E + 2 * ε < 0 := by rw [hε]; linarith
  nlinarith

/-- **Phase-1A criterion**: under the inputs, `q₀ + X_true(c) ≠ 0` whenever
`(c₂, c₃) ≠ (0, 0)`. -/
theorem criterion (h : Phase1Inputs) (c₁ c₂ c₃ q₀ : ℤ) (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    (q₀ : ℝ) + Xtrue c₁ c₂ c₃ ≠ 0 := by
  intro h0
  have hX : Xtrue c₁ c₂ c₃ = ((-q₀ : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨s, hs, hnv⟩ := h.nonvanishing c₁ c₂ c₃ (-q₀) hc
  rcases hs with rfl | rfl
  · exact shape_contra shape67 (by decide) _ _ (by norm_num) h.denom67 h.analytic67
      c₁ c₂ c₃ (-q₀) hnv hX
  · exact shape_contra shape78 (by decide) _ _ (by norm_num) h.denom78 h.analytic78
      c₁ c₂ c₃ (-q₀) hnv hX

/-- **Basis reduction (Section 2.1).** With `(c₁, c₂, c₃) = (q₁, 12 q₃, 2 q₂ + 12 q₃)`,
`q₁ log 2 + q₂ (log 2)² + q₃ π² = X_true(2)`. -/
theorem basis_reduction (q₁ q₂ q₃ : ℤ) :
    (q₁ : ℝ) * Real.log 2 + q₂ * Real.log 2 ^ 2 + q₃ * Real.pi ^ 2
      = Xtrue q₁ (12 * q₃) (2 * q₂ + 12 * q₃) := by
  unfold Xtrue
  rw [Li2_half]
  push_cast
  ring

/-- Integer version of the main theorem. -/
theorem int_relation (h : Phase1Inputs) (q₀ q₁ q₂ q₃ : ℤ)
    (hrel : (q₀ : ℝ) + q₁ * Real.log 2 + q₂ * Real.log 2 ^ 2 + q₃ * Real.pi ^ 2 = 0) :
    q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 := by
  by_cases h23 : q₂ = 0 ∧ q₃ = 0
  · obtain ⟨rfl, rfl⟩ := h23
    simp only [Int.cast_zero, zero_mul, add_zero] at hrel
    have hq1 : q₁ = 0 := by
      by_contra hq1
      have hq1' : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1
      apply irrational_log_two
      refine ⟨(-q₀ / q₁ : ℚ), ?_⟩
      push_cast
      field_simp
      linarith
    subst hq1
    simp only [Int.cast_zero, zero_mul, add_zero] at hrel
    exact ⟨by exact_mod_cast hrel, rfl, rfl, rfl⟩
  · exfalso
    have hc : (12 * q₃ ≠ 0 ∨ 2 * q₂ + 12 * q₃ ≠ 0) := by
      by_contra hcon
      push Not at hcon
      apply h23
      constructor <;> omega
    apply criterion h q₁ (12 * q₃) (2 * q₂ + 12 * q₃) q₀ hc
    rw [← basis_reduction]
    linarith

/-- **Theorem A(1), qualitative part (Phase 1A), conditional on `Phase1Inputs`:**
`1, log 2, (log 2)², π²` are linearly independent over `ℚ`. -/
theorem linearIndependent_one_log2_log2sq_pisq (h : Phase1Inputs) :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- clear denominators
  set d : ℕ := (g 0).den * (g 1).den * (g 2).den * (g 3).den with hd
  have hdpos : 0 < d := by
    rw [hd]; have := (g 0).den_pos; have := (g 1).den_pos; have := (g 2).den_pos
    have := (g 3).den_pos; positivity
  have hint : ∀ i, ∃ n : ℤ, g i * d = n := by
    intro i
    have hdv : (g i).den ∣ d := by
      rw [hd]
      fin_cases i
      · exact Dvd.intro ((g 1).den * (g 2).den * (g 3).den) (by simp; ring)
      · exact Dvd.intro ((g 0).den * (g 2).den * (g 3).den) (by simp; ring)
      · exact Dvd.intro ((g 0).den * (g 1).den * (g 3).den) (by simp; ring)
      · exact Dvd.intro ((g 0).den * (g 1).den * (g 2).den) (by simp; ring)
    obtain ⟨e, he⟩ := hdv
    refine ⟨(g i).num * e, ?_⟩
    rw [he]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose n hn using hint
  have hsum : (g 0 : ℝ) + g 1 * Real.log 2 + g 2 * Real.log 2 ^ 2 + g 3 * Real.pi ^ 2 = 0 := by
    simpa [Fin.sum_univ_four, Rat.smul_def] using hg
  have hrel : (n 0 : ℝ) + n 1 * Real.log 2 + n 2 * Real.log 2 ^ 2 + n 3 * Real.pi ^ 2 = 0 := by
    have hn' : ∀ i, ((n i : ℤ) : ℝ) = (g i : ℝ) * d := by
      intro i
      have := congrArg (fun q : ℚ => (q : ℝ)) (hn i)
      push_cast at this
      linarith
    rw [hn' 0, hn' 1, hn' 2, hn' 3]
    linear_combination (d : ℝ) * hsum
  obtain ⟨h0, h1, h2, h3⟩ := int_relation h _ _ _ _ hrel
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  intro i
  fin_cases i
  · have := hn 0; rw [h0, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hd0
  · have := hn 1; rw [h1, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hd0
  · have := hn 2; rw [h2, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hd0
  · have := hn 3; rw [h3, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hd0

end FourNum
