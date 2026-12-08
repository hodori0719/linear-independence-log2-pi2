module

public import HexagonProofs.FourNum.NVMain
public import HexagonProofs.FourNum.FrostCertB
public import HexagonProofs.FourNum.FrostCertW76
public import HexagonProofs.FourNum.FrostCertW87

@[expose] public section

/-!
# `AnalyticBound` from the log-gas reduction and the Frostman certificates

`LogGasBound s` is Lemmas 4.1 + 4.2 of the paper (W–K–B factorisation, Cauchy–Binet, cap-2
log-gas reduction), stated for the class of test densities the certificates use: for every pair of
probability step densities `ρ_W, ρ_B` on `[0, ∞)` and multipliers `μ_W, μ_B` (with integrable
penalty, i.e. finite `𝒟₂`),

`limsup log|det 𝒩(X_true)| / m² ≤ s_N(κ) + 𝒟₂(V_W; ρ_W, μ_W) + 3/4 + 𝒟₂(V_B; ρ_B, μ_B)`

along `m = m₀p`, `K = K₀p`, `κ = K₀/m₀`. The paper's lemma is stated for all compactly supported
probability measures of finite energy, so `LogGasBound` is a special case of it.

Everything else in this file is proved: the bounds `𝒟₂ ≤ …` for the three certificates are
kernel-checked (`FourNum/FrostCert*.lean`), giving `AnalyticBound shape67 (-1.448)` and
`AnalyticBound shape78 (-1.417)`.
-/

open Filter

namespace FourNum

open Frost Frost.Certs

/-- **Lemmas 4.1 + 4.2** (hypothesis), for step densities. -/
def LogGasBound (s : Shape) : Prop :=
  ∀ (ρW ρB : StepDensity) (μW μB : ℝ), ρW.IsProb → ρB.IsProb →
    MeasureTheory.IntegrableOn (ρW.penFn (VW ((s.K0 : ℝ) / s.m0)) μW) (Set.Ioi 0) →
    MeasureTheory.IntegrableOn (ρB.penFn VB μB) (Set.Ioi 0) →
    AnalyticBound s (Gq ((s.K0 : ℝ) / s.m0) - Gq ((s.K0 : ℝ) / s.m0 - 1) +
      ρW.D2 (VW ((s.K0 : ℝ) / s.m0)) μW + 3 / 4 + ρB.D2 VB μB)

theorem AnalyticBound.mono {s : Shape} {E E' : ℝ} (h : AnalyticBound s E) (hE : E ≤ E') :
    AnalyticBound s E' := by
  intro c₁ c₂ c₃ ε hε
  filter_upwards [h c₁ c₂ c₃ ε hε] with p hp hprime
  refine (hp hprime).trans (Real.exp_le_exp.mpr ?_)
  have : (0 : ℝ) ≤ ((s.m0 * p : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

/-- `AnalyticBound` for the shape `(6, 7)` from `LogGasBound` and the certificates
`certW76`, `certB`: `E = s_N(7/6) + 𝒟₂(V_W) + 3/4 + 𝒟₂(V_B) ≤ -1.2865 + 0.75 - 0.9117 ≤ -1.448`. -/
theorem analytic67_of_logGas (h : LogGasBound shape67) : AnalyticBound shape67 (-1448 / 1000) := by
  have hκ : ((shape67.K0 : ℝ) / shape67.m0) = ((7 / 6 : ℚ) : ℝ) := by
    simp only [shape67]; push_cast; ring
  obtain ⟨iW, hW⟩ := certW76_D2
  obtain ⟨iB, hB⟩ := certB_D2
  have := h certW76.toSD certB.toSD certW76.mu certB.mu certW76_prob certB_prob
    (by rw [hκ]; exact iW) iB
  refine this.mono ?_
  rw [hκ]
  push_cast at hW hB ⊢
  linarith

/-- `AnalyticBound` for the shape `(7, 8)`: `-1.2557 + 0.75 - 0.9117 ≤ -1.417`. -/
theorem analytic78_of_logGas (h : LogGasBound shape78) : AnalyticBound shape78 (-1417 / 1000) := by
  have hκ : ((shape78.K0 : ℝ) / shape78.m0) = ((8 / 7 : ℚ) : ℝ) := by
    simp only [shape78]; push_cast; ring
  obtain ⟨iW, hW⟩ := certW87_D2
  obtain ⟨iB, hB⟩ := certB_D2
  have := h certW87.toSD certB.toSD certW87.mu certB.mu certW87_prob certB_prob
    (by rw [hκ]; exact iW) iB
  refine this.mono ?_
  rw [hκ]
  push_cast at hW hB ⊢
  linarith

/-- The inputs that remain hypotheses: the denominator bounds (Lemmas 3.1 + 3.3) and the
log-gas reduction (Lemmas 4.1 + 4.2). -/
structure Phase1InputsDL : Prop where
  denom67 : DenomBound shape67 (142846 / 100000)
  denom78 : DenomBound shape78 (139639 / 100000)
  logGas67 : LogGasBound shape67
  logGas78 : LogGasBound shape78

/-- **Theorem A(1), qualitative part**, with `NonVanishing` and the Frostman certificates
discharged: `1, log 2, (log 2)², π²` are linearly independent over `ℚ`, conditional on
`DenomBound` and `LogGasBound`. -/
theorem linearIndependent_of_DL (h : Phase1InputsDL) :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] :=
  linearIndependent_of_AB ⟨h.denom67, h.denom78, analytic67_of_logGas h.logGas67,
    analytic78_of_logGas h.logGas78⟩

end FourNum
