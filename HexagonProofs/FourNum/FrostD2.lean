module

public import Mathlib
public import HexagonProofs.FourNum.FrostAnalytic

@[expose] public section

/-!
# Frostman verifier, part 3: step densities and the bound for `𝒟₂`

A step density `ρ` has grid `0 = x₀ < x₁ < … < x_N` and density `d_i ≥ 0` on `[x_i, x_{i+1}]`.
For a confining potential `V` and a multiplier `μ`,

`𝒟₂(V; ρ, μ) = -½ I(ρ) + μ + 2 ∫_0^∞ (U_ρ(y) - V(y) - μ)_+ dy`,

`U_ρ(y) = ∫ log|y - t| ρ(t) dt`, `I(ρ) = ∫ U_ρ dρ` (Lemma 4.2 of the paper). This file proves the
upper bound for `𝒟₂` used by the certificates: on each of the `n` equal subcells `[a, b]` of every
bin, `U_ρ - V - μ` lies below an explicit affine function (chord for the local convex part, tangent
at the midpoint for the concave far part, chord for the concave `V`), and on `[x_N, ∞)` the
integrand vanishes.
-/

namespace FourNum.Frost

open Real Set intervalIntegral MeasureTheory Finset

/-- A step density on `[0, x_N]`. -/
structure StepDensity where
  N : ℕ
  x : ℕ → ℝ
  d : ℕ → ℝ

namespace StepDensity

variable (ρ : StepDensity)

/-- `ρ` is a probability density: `x₀ = 0`, increasing grid, `d ≥ 0`, total mass `1`. -/
def IsProb : Prop :=
  ρ.x 0 = 0 ∧ (∀ i < ρ.N, ρ.x i < ρ.x (i + 1)) ∧ (∀ i < ρ.N, 0 ≤ ρ.d i) ∧
    ∑ i ∈ range ρ.N, ρ.d i * (ρ.x (i + 1) - ρ.x i) = 1

/-- The logarithmic potential `U_ρ(y) = ∫ log|y - t| ρ(t) dt`. -/
noncomputable def pot (y : ℝ) : ℝ :=
  ∑ j ∈ range ρ.N, ρ.d j * ∫ t in ρ.x j..ρ.x (j + 1), log |y - t|

/-- The logarithmic energy `I(ρ) = ∫ U_ρ dρ`. -/
noncomputable def energy : ℝ :=
  ∑ i ∈ range ρ.N, ρ.d i * ∫ y in ρ.x i..ρ.x (i + 1), ρ.pot y

/-- The integrand of the penalty term. -/
noncomputable def penFn (V : ℝ → ℝ) (μ : ℝ) (y : ℝ) : ℝ := max (ρ.pot y - V y - μ) 0

/-- `𝒟₂(V; ρ, μ)`. -/
noncomputable def D2 (V : ℝ → ℝ) (μ : ℝ) : ℝ :=
  -ρ.energy / 2 + μ + 2 * ∫ y in Ioi 0, ρ.penFn V μ y

/-- Jumps of the density at the grid points: `δ_l = d_{l-1} - d_l` (`d_{-1} = d_N = 0`). -/
def δ (l : ℕ) : ℝ := (if l = 0 then 0 else ρ.d (l - 1)) - (if l < ρ.N then ρ.d l else 0)

end StepDensity

/-- Summation by parts. -/
theorem abel_sum (N : ℕ) (d φ : ℕ → ℝ) :
    ∑ j ∈ range N, d j * (φ (j + 1) - φ j) =
      ∑ l ∈ range (N + 1), ((if l = 0 then 0 else d (l - 1)) - (if l < N then d l else 0)) * φ l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (N + 1)]
    have h : ∀ l ∈ range (N + 1),
        ((if l = 0 then 0 else d (l - 1)) - (if l < N then d l else 0)) * φ l =
          ((if l = 0 then 0 else d (l - 1)) - (if l < N + 1 then d l else 0)) * φ l +
            (if l = N then d N * φ N else 0) := by
      intro l hl
      rw [Finset.mem_range] at hl
      by_cases hlN : l = N
      · subst hlN; split_ifs <;> first | omega | ring
      · have : l < N := by omega
        simp [this, hlN, show l < N + 1 by omega]
    rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq' (range (N + 1)) N, if_pos (Finset.mem_range.mpr (by omega))]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, lt_irrefl, if_false, sub_zero]
    ring

namespace StepDensity

variable {ρ : StepDensity}

theorem x_mono (hinc : ∀ i < ρ.N, ρ.x i < ρ.x (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ρ.N) :
    ρ.x i ≤ ρ.x j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hinc j (by omega)).le
    · rw [le_antisymm hij h]

variable (ρ)

theorem pot_eq (y : ℝ) : ρ.pot y = ∑ j ∈ range ρ.N, ρ.d j * (Fq (ρ.x (j + 1) - y) - Fq (ρ.x j - y)) := by
  unfold pot
  exact sum_congr rfl fun j _ => by rw [integral_log_abs_sub]

theorem pot_abel (y : ℝ) : ρ.pot y = ∑ l ∈ range (ρ.N + 1), ρ.δ l * Fq (ρ.x l - y) := by
  rw [pot_eq, abel_sum ρ.N ρ.d (fun l => Fq (ρ.x l - y))]
  rfl

theorem continuous_pot : Continuous ρ.pot := by
  have h : ρ.pot = fun y => ∑ l ∈ range (ρ.N + 1), ρ.δ l * Fq (ρ.x l - y) := funext ρ.pot_abel
  rw [h]
  exact continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_Fq.comp (continuous_const.sub continuous_id))

/-- Closed form of the energy: `I(ρ) = -∑_{k,l} δ_k δ_l G(x_l - x_k)`. -/
theorem energy_eq : ρ.energy =
    -∑ k ∈ range (ρ.N + 1), ∑ l ∈ range (ρ.N + 1), ρ.δ k * ρ.δ l * Gq (ρ.x l - ρ.x k) := by
  unfold energy
  have h1 : ∀ i ∈ range ρ.N, ρ.d i * ∫ y in ρ.x i..ρ.x (i + 1), ρ.pot y =
      -(ρ.d i * ((∑ l ∈ range (ρ.N + 1), ρ.δ l * Gq (ρ.x l - ρ.x (i + 1))) -
        ∑ l ∈ range (ρ.N + 1), ρ.δ l * Gq (ρ.x l - ρ.x i))) := by
    intro i _
    have : (fun y => ρ.pot y) = fun y => ∑ l ∈ range (ρ.N + 1), ρ.δ l * Fq (ρ.x l - y) :=
      funext ρ.pot_abel
    rw [this, intervalIntegral.integral_finsetSum]
    · rw [← sum_sub_distrib, ← mul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_Fq_sub]
      ring
    · intro l _
      exact (continuous_const.mul (continuous_Fq.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [sum_congr rfl h1, sum_neg_distrib,
    abel_sum ρ.N ρ.d (fun k => ∑ l ∈ range (ρ.N + 1), ρ.δ l * Gq (ρ.x l - ρ.x k))]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by unfold δ; ring

/-! ## The bound on one subcell -/

/-- The subcell `[a, b] = [x_i + s h, x_i + (s+1) h]`, `h = (x_{i+1} - x_i)/n`. -/
noncomputable def hc (n i : ℕ) : ℝ := (ρ.x (i + 1) - ρ.x i) / n
noncomputable def ca (n i s : ℕ) : ℝ := ρ.x i + s * ρ.hc n i
noncomputable def cm (n i s : ℕ) : ℝ := ρ.ca n i s + ρ.hc n i / 2

/-- The affine majorant's slope and value at the midpoint. -/
noncomputable def cellMid (n i s : ℕ) : ℝ :=
  ρ.d i * (Fq (ρ.hc n i) - 2 * Fq (ρ.hc n i / 2)) +
    ∑ l ∈ range (ρ.N + 1), ρ.δ l * Fq (ρ.x l - ρ.cm n i s)
noncomputable def cellSlope (n i s : ℕ) : ℝ :=
  -∑ l ∈ range (ρ.N + 1), ρ.δ l * log (ρ.x l - ρ.cm n i s)

variable {ρ}

theorem pot_le_cell (hρ : ρ.IsProb) {n i s : ℕ} (hn : 0 < n) (hi : i < ρ.N) (hs : s < n) {y : ℝ}
    (hay : ρ.ca n i s ≤ y) (hyb : y ≤ ρ.ca n i s + ρ.hc n i) :
    ρ.pot y ≤ ρ.cellMid n i s + (y - ρ.cm n i s) * ρ.cellSlope n i s := by
  obtain ⟨_, hinc, hd, _⟩ := hρ
  set h := ρ.hc n i with hh
  set a := ρ.ca n i s with ha
  set m := ρ.cm n i s with hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi := hinc i hi
  have hpos : 0 < h := by rw [hh, hc]; exact div_pos (by linarith) hn'
  have hxa : ρ.x i ≤ a := by
    rw [ha, ca]; have : (0 : ℝ) ≤ s * h := by positivity
    rw [← hh]; linarith
  have hbx : a + h ≤ ρ.x (i + 1) := by
    rw [ha, ca, ← hh]
    have hs' : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs
    have : (s : ℝ) * h + h ≤ n * h := by nlinarith
    have hnh : (n : ℝ) * h = ρ.x (i + 1) - ρ.x i := by rw [hh, hc]; field_simp
    linarith
  have hma : m = a + h / 2 := by rw [hm, cm]
  have ham : a < m := by rw [hma]; linarith
  have hmb : m < a + h := by rw [hma]; linarith
  -- termwise bound
  have hterm : ∀ j ∈ range ρ.N, ρ.d j * (Fq (ρ.x (j + 1) - y) - Fq (ρ.x j - y)) ≤
      ρ.d j * (Fq (ρ.x (j + 1) - m) - Fq (ρ.x j - m) +
        (y - m) * (log (m - ρ.x j) - log (m - ρ.x (j + 1)))) +
      (if j = i then ρ.d i * (Fq h - 2 * Fq (h / 2)) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdj := hd j hj
    have hxj := hinc j hj
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      have t1 := P_tangent (a := a) (b := a + h) (c := ρ.x j) (e := a) (y := y) (m := m) hxa
        (Or.inl le_rfl) hay hyb ham hmb
      have t2 := P_tangent (a := a) (b := a + h) (c := a + h) (e := ρ.x (j + 1)) (y := y) (m := m) hbx
        (Or.inr le_rfl) hay hyb ham hmb
      have t3 := P_loc_le (a := a) (b := a + h) (y := y) hay hyb
      rw [log_abs, log_abs] at t1 t2
      have e1 : a - m = -(h / 2) := by rw [hma]; ring
      have e2 : a + h - m = h / 2 := by rw [hma]; ring
      have e3 : m - a = h / 2 := by rw [hma]; ring
      have e4 : m - (a + h) = -(h / 2) := by rw [hma]; ring
      have e5 : a + h - a = h := by ring
      rw [e1, Fq_neg, e3] at t1
      rw [e2, e4, log_neg_eq_log] at t2
      rw [e5] at t3
      have key : Fq (ρ.x (j + 1) - y) - Fq (ρ.x j - y) ≤
          Fq (ρ.x (j + 1) - m) - Fq (ρ.x j - m) + (y - m) * (log (m - ρ.x j) - log (m - ρ.x (j + 1))) +
            (Fq h - 2 * Fq (h / 2)) := by
        have : Fq (ρ.x (j + 1) - y) - Fq (ρ.x j - y) =
            (Fq (a - y) - Fq (ρ.x j - y)) + (Fq (a + h - y) - Fq (a - y)) +
              (Fq (ρ.x (j + 1) - y) - Fq (a + h - y)) := by ring
        rw [this]
        linarith
      have := mul_le_mul_of_nonneg_left key hdj
      linarith
    · rw [if_neg hji, add_zero]
      have hout : ρ.x (j + 1) ≤ a ∨ a + h ≤ ρ.x j := by
        rcases Nat.lt_or_gt_of_ne hji with h' | h'
        · left; exact (x_mono hinc (by omega : j + 1 ≤ i) (by omega)).trans hxa
        · right; exact hbx.trans (x_mono hinc (by omega : i + 1 ≤ j) (by omega))
      have t := P_tangent hxj.le hout hay hyb ham hmb
      rw [log_abs, log_abs] at t
      exact mul_le_mul_of_nonneg_left t hdj
  calc ρ.pot y = ∑ j ∈ range ρ.N, ρ.d j * (Fq (ρ.x (j + 1) - y) - Fq (ρ.x j - y)) := ρ.pot_eq y
    _ ≤ ∑ j ∈ range ρ.N, (ρ.d j * (Fq (ρ.x (j + 1) - m) - Fq (ρ.x j - m) +
        (y - m) * (log (m - ρ.x j) - log (m - ρ.x (j + 1)))) +
      (if j = i then ρ.d i * (Fq h - 2 * Fq (h / 2)) else 0)) := sum_le_sum hterm
    _ = ρ.cellMid n i s + (y - m) * ρ.cellSlope n i s := by
      rw [sum_add_distrib, sum_ite_eq' (range ρ.N) i, if_pos (Finset.mem_range.mpr hi)]
      have hA := abel_sum ρ.N ρ.d (fun l => Fq (ρ.x l - m))
      have hB := abel_sum ρ.N ρ.d (fun l => log (m - ρ.x l))
      have hsplit : ∑ j ∈ range ρ.N, ρ.d j * (Fq (ρ.x (j + 1) - m) - Fq (ρ.x j - m) +
          (y - m) * (log (m - ρ.x j) - log (m - ρ.x (j + 1)))) =
          ∑ j ∈ range ρ.N, ρ.d j * (Fq (ρ.x (j + 1) - m) - Fq (ρ.x j - m)) -
            (y - m) * ∑ j ∈ range ρ.N, ρ.d j * (log (m - ρ.x (j + 1)) - log (m - ρ.x j)) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [hsplit, hA, hB, cellMid, cellSlope, ← hm, ← hh]
      have hlog : ∀ l, log (m - ρ.x l) = log (ρ.x l - m) := fun l => by
        rw [← log_neg_eq_log]; ring_nf
      simp only [hlog]
      unfold δ
      ring

/-! ## The penalty integral -/

variable (ρ)

/-- The affine majorant of `U_ρ - V - μ` at the two ends of the subcell. -/
noncomputable def cellLa (V : ℝ → ℝ) (μ : ℝ) (n i s : ℕ) : ℝ :=
  ρ.cellMid n i s - ρ.hc n i / 2 * ρ.cellSlope n i s - V (ρ.ca n i s) - μ
noncomputable def cellLb (V : ℝ → ℝ) (μ : ℝ) (n i s : ℕ) : ℝ :=
  ρ.cellMid n i s + ρ.hc n i / 2 * ρ.cellSlope n i s - V (ρ.ca n i s + ρ.hc n i) - μ

variable {ρ}

theorem x_nonneg (hρ : ρ.IsProb) {i : ℕ} (hi : i ≤ ρ.N) : 0 ≤ ρ.x i := by
  have := x_mono hρ.2.1 (Nat.zero_le i) hi
  rwa [hρ.1] at this

theorem hc_pos (hρ : ρ.IsProb) {n i : ℕ} (hn : 0 < n) (hi : i < ρ.N) : 0 < ρ.hc n i := by
  unfold hc
  exact div_pos (by linarith [hρ.2.1 i hi]) (by exact_mod_cast hn)

theorem ca_succ (n i s : ℕ) : ρ.ca n i (s + 1) = ρ.ca n i s + ρ.hc n i := by
  unfold ca; push_cast; ring

theorem ca_zero (n i : ℕ) : ρ.ca n i 0 = ρ.x i := by
  unfold ca; simp

theorem ca_n {n i : ℕ} (hn : 0 < n) : ρ.ca n i n = ρ.x (i + 1) := by
  unfold ca hc
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * ((ρ.x (i + 1) - ρ.x i) / n) = ρ.x (i + 1) - ρ.x i by field_simp]
  ring

theorem continuous_penFn {V : ℝ → ℝ} (hV : Continuous V) (μ : ℝ) : Continuous (ρ.penFn V μ) := by
  unfold penFn
  exact ((ρ.continuous_pot.sub hV).sub continuous_const).max continuous_const

theorem cell_pen (hρ : ρ.IsProb) {V : ℝ → ℝ} (hV : Continuous V) (hconc : ConcaveOn ℝ (Ici 0) V)
    (μ : ℝ) {n i s : ℕ} (hn : 0 < n) (hi : i < ρ.N) (hs : s < n) :
    ∫ y in ρ.ca n i s..ρ.ca n i s + ρ.hc n i, ρ.penFn V μ y ≤
      ρ.hc n i / 2 * (max (ρ.cellLa V μ n i s) 0 + max (ρ.cellLb V μ n i s) 0) := by
  have hpos : 0 < ρ.hc n i := hc_pos hρ hn hi
  have ha0 : 0 ≤ ρ.ca n i s := by
    have h1 := x_nonneg hρ hi.le
    have h2 : 0 ≤ (s : ℝ) * ρ.hc n i := by positivity
    unfold ca; linarith
  have hm : ρ.cm n i s = ρ.ca n i s + ρ.hc n i / 2 := rfl
  have hcell := fun y => pot_le_cell hρ (y := y) hn hi hs
  unfold cellLa cellLb
  set a := ρ.ca n i s
  set h := ρ.hc n i
  set M := ρ.cellMid n i s
  set S := ρ.cellSlope n i s
  set La := M - h / 2 * S - V a - μ with hLa
  set Lb := M + h / 2 * S - V (a + h) - μ with hLb
  set A := max La 0
  set B := max Lb 0
  have hh0 : h ≠ 0 := hpos.ne'
  have hpt : ∀ y ∈ Icc a (a + h), ρ.penFn V μ y ≤ (1 - (y - a) / h) * A + (y - a) / h * B := by
    intro y hy
    set t := (y - a) / h with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hy.1]) hpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith [hy.2]
    have hth : t * h = y - a := by rw [ht]; field_simp
    have hU := hcell y hy.1 hy.2
    rw [hm] at hU
    have hch := hconc.2 (mem_Ici.mpr ha0) (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ a + h))
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring : 1 - t + t = 1)
    simp only [smul_eq_mul] at hch
    rw [show (1 - t) * a + t * (a + h) = y by linarith] at hch
    have key : (1 - t) * La + t * Lb = M + (y - (a + h / 2)) * S - ((1 - t) * V a + t * V (a + h)) - μ := by
      rw [hLa, hLb, show y - (a + h / 2) = t * h - h / 2 by linarith]; ring
    have hL : ρ.pot y - V y - μ ≤ (1 - t) * La + t * Lb := by linarith
    unfold penFn
    have h1t : 0 ≤ 1 - t := by linarith
    exact max_le (hL.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)))
      (add_nonneg (mul_nonneg h1t (le_max_right _ _)) (mul_nonneg ht0 (le_max_right _ _)))
  have hg : Continuous fun y => (1 - (y - a) / h) * A + (y - a) / h * B := by fun_prop
  refine (intervalIntegral.integral_mono_on (by linarith) ((continuous_penFn hV μ).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) hpt).trans (le_of_eq ?_)
  have e : (fun y => (1 - (y - a) / h) * A + (y - a) / h * B) =
      fun y => (A - (B - A) / h * a) + (B - A) / h * y := by funext y; ring
  rw [e, intervalIntegral.integral_add (f := fun _ => A - (B - A) / h * a) (g := fun y => (B - A) / h * y)
    ((by fun_prop : Continuous fun _ : ℝ => A - (B - A) / h * a).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ => (B - A) / h * y).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem integral_cells (hρ : ρ.IsProb) {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ y in (0 : ℝ)..ρ.x ρ.N, f y =
      ∑ i ∈ range ρ.N, ∑ s ∈ range n, ∫ y in ρ.ca n i s..ρ.ca n i s + ρ.hc n i, f y := by
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := ρ.x) (n := ρ.N) (μ := volume)
    (f := f) (fun k _ => hf.intervalIntegrable _ _)
  rw [hρ.1] at h1
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := ρ.ca n i) (n := n) (μ := volume)
    (f := f) (fun k _ => hf.intervalIntegrable _ _)
  rw [ca_zero, ca_n hn] at h2
  rw [← h2]
  exact sum_congr rfl fun s _ => by rw [ca_succ]

/-- Beyond the support, `U_ρ(y) ≤ log y`. -/
theorem pot_le_log (hρ : ρ.IsProb) {y : ℝ} (hy : ρ.x ρ.N ≤ y) (hy1 : 1 ≤ y) : ρ.pot y ≤ log y := by
  obtain ⟨h0, hinc, hd, hmass⟩ := hρ
  unfold pot
  calc ∑ j ∈ range ρ.N, ρ.d j * ∫ t in ρ.x j..ρ.x (j + 1), log |y - t|
      ≤ ∑ j ∈ range ρ.N, ρ.d j * ((ρ.x (j + 1) - ρ.x j) * log y) := by
        refine sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        refine mul_le_mul_of_nonneg_left ?_ (hd j hj)
        have hle := intervalIntegral.integral_mono_on (hinc j hj).le (intervalIntegrable_log_abs_sub y _ _)
          (continuous_const.intervalIntegrable (ρ.x j) (ρ.x (j + 1)) :
            IntervalIntegrable (fun _ => log y) volume _ _) (fun t ht => by
            have hxN : ρ.x (j + 1) ≤ ρ.x ρ.N := x_mono hinc (by omega) le_rfl
            have h1 : 0 ≤ y - t := by linarith [ht.2]
            have h2 : y - t ≤ y := by
              have := x_mono hinc (Nat.zero_le j) (by omega); rw [h0] at this; linarith [ht.1]
            rw [abs_of_nonneg h1]
            rcases h1.eq_or_lt with h | h
            · rw [← h, log_zero]; exact log_nonneg hy1
            · exact log_le_log h h2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        exact hle
    _ = log y := by
        simp_rw [← mul_assoc]
        rw [← sum_mul, hmass, one_mul]

/-- The penalty integral is finite and bounded by the cell sum. -/
theorem integral_penFn_le (hρ : ρ.IsProb) {V : ℝ → ℝ} (hV : Continuous V)
    (hconc : ConcaveOn ℝ (Ici 0) V) {μ : ℝ} (hN1 : 1 ≤ ρ.x ρ.N)
    (htail : ∀ y, ρ.x ρ.N ≤ y → log y - V y - μ ≤ 0) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (ρ.penFn V μ) (Ioi 0) ∧
    ∫ y in Ioi 0, ρ.penFn V μ y ≤ ∑ i ∈ range ρ.N, ∑ s ∈ range n,
      ρ.hc n i / 2 * (max (ρ.cellLa V μ n i s) 0 + max (ρ.cellLb V μ n i s) 0) := by
  have hc := continuous_penFn (ρ := ρ) hV μ
  have hz : ∀ y ∈ Ioi (ρ.x ρ.N), ρ.penFn V μ y = 0 := by
    intro y hy
    have hy' : ρ.x ρ.N ≤ y := le_of_lt hy
    unfold penFn
    exact max_eq_right (by linarith [pot_le_log hρ hy' (hN1.trans hy'), htail y hy'])
  have hIoi : IntegrableOn (ρ.penFn V μ) (Ioi (ρ.x ρ.N)) :=
    (integrableOn_zero).congr_fun (fun y hy => (hz y hy).symm) measurableSet_Ioi
  have hsplit := intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable 0 (ρ.x ρ.N)) hIoi
  rw [setIntegral_eq_zero_of_forall_eq_zero hz, add_zero] at hsplit
  have hN0 : (0 : ℝ) ≤ ρ.x ρ.N := by linarith
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hN0]
    exact IntegrableOn.union ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).1
      (hc.intervalIntegrable _ _)) hIoi
  · rw [← hsplit, integral_cells hρ hn hc]
    exact sum_le_sum fun i hi => sum_le_sum fun s hs =>
      cell_pen hρ hV hconc μ hn (Finset.mem_range.1 hi) (Finset.mem_range.1 hs)

/-- **The bound for `𝒟₂`.** -/
theorem D2_le (hρ : ρ.IsProb) {V : ℝ → ℝ} (hV : Continuous V) (hconc : ConcaveOn ℝ (Ici 0) V)
    {μ : ℝ} (hN1 : 1 ≤ ρ.x ρ.N) (htail : ∀ y, ρ.x ρ.N ≤ y → log y - V y - μ ≤ 0) {n : ℕ}
    (hn : 0 < n) :
    ρ.D2 V μ ≤ -ρ.energy / 2 + μ + 2 * ∑ i ∈ range ρ.N, ∑ s ∈ range n,
      ρ.hc n i / 2 * (max (ρ.cellLa V μ n i s) 0 + max (ρ.cellLb V μ n i s) 0) := by
  unfold D2
  linarith [(integral_penFn_le hρ hV hconc hN1 htail hn).2]

end StepDensity

end FourNum.Frost
