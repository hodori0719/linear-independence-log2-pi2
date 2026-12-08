module

public import Mathlib

@[expose] public section

/-!
# Frostman verifier, part 4: the two confining potentials

`V_B(y) = y log 2` (the `B`-block) and `V_W(y) = (y+κ) log(y+κ) - y log y - κ` (the `W`-block,
`κ = K₀/m₀`): continuity, concavity on `[0, ∞)`, and the tail estimate
`log y - V(y) - μ ≤ 0` for `y ≥ R`, reduced to a single numerical inequality at `y = R`.
-/

namespace FourNum.Frost

open Real Set

noncomputable def VB (y : ℝ) : ℝ := y * log 2

noncomputable def VW (κ : ℝ) (y : ℝ) : ℝ := (y + κ) * log (y + κ) - y * log y - κ

theorem continuous_VB : Continuous VB := by
  unfold VB; fun_prop

theorem concave_VB : ConcaveOn ℝ (Ici 0) VB :=
  ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by unfold VB; simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩

theorem VB_tail {R μ : ℝ} (hR : 0 < R) (hR2 : 1 ≤ R * log 2) (hc : log R - R * log 2 - μ ≤ 0) :
    ∀ y, R ≤ y → log y - VB y - μ ≤ 0 := by
  intro y hy
  have hy0 : 0 < y := by linarith
  have h1 : log (y / R) ≤ y / R - 1 := log_le_sub_one_of_pos (div_pos hy0 hR)
  have h2 : log (y / R) = log y - log R := log_div hy0.ne' hR.ne'
  have h3 : y / R - 1 ≤ (y - R) * log 2 := by
    rw [div_sub_one hR.ne', div_le_iff₀ hR]
    nlinarith
  unfold VB
  linarith

theorem continuous_VW (κ : ℝ) : Continuous (VW κ) := by
  unfold VW
  exact ((continuous_mul_log.comp (continuous_id.add continuous_const)).sub continuous_mul_log).sub
    continuous_const

theorem hasDerivAt_VW {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) :
    HasDerivAt (VW κ) (log (y + κ) - log y) y := by
  have h1 : HasDerivAt (fun t => t * log t) (log (y + κ) + 1) (y + κ) :=
    hasDerivAt_mul_log (by linarith)
  have h1' := HasDerivAt.comp_add_const y κ h1
  have h2 := hasDerivAt_mul_log hy.ne'
  have := (h1'.sub h2).sub_const κ
  unfold VW
  convert this using 1
  ring

theorem concave_VW {κ : ℝ} (hκ : 0 < κ) : ConcaveOn ℝ (Ici 0) (VW κ) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuous_VW κ).continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun y hy => (hasDerivAt_VW hκ hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    rw [(hasDerivAt_VW hκ hx0).deriv, (hasDerivAt_VW hκ hy0).deriv,
      ← log_div (by linarith) hy0.ne', ← log_div (by linarith) hx0.ne']
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ hy0 hx0]
    nlinarith

theorem VW_tail {κ R μ : ℝ} (hκ : 1 ≤ κ) (hR : 0 < R)
    (hc : (1 - κ) * log R + κ ^ 2 / (R + κ) - μ ≤ 0) :
    ∀ y, R ≤ y → log y - VW κ y - μ ≤ 0 := by
  intro y hy
  have hy0 : 0 < y := by linarith
  set u := y + κ with hu
  have hu0 : 0 < u := by linarith
  have hlu : log y ≤ log u := log_le_log hy0 (by linarith)
  have hA : κ * log y ≤ κ * log u := mul_le_mul_of_nonneg_left hlu (by linarith)
  have hB : (1 - κ) * log y ≤ (1 - κ) * log R :=
    mul_le_mul_of_nonpos_left (log_le_log hR hy) (by linarith)
  have hC : κ ^ 2 / u ≤ κ ^ 2 / (R + κ) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hl := one_sub_inv_le_log_of_pos (div_pos hu0 hy0)
  rw [log_div hu0.ne' hy0.ne', inv_div] at hl
  have hD : y * (1 - y / u) ≤ y * (log u - log y) := mul_le_mul_of_nonneg_left hl hy0.le
  have hE : y * (1 - y / u) = κ - κ ^ 2 / u := by rw [hu]; field_simp; ring
  unfold VW
  rw [← hu]
  nlinarith

end FourNum.Frost
