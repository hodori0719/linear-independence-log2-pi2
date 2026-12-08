module

public import Mathlib
public import HexagonProofs.FourNum.FrostD2
public import HexagonProofs.FourNum.FrostPot
public import HexagonProofs.FourNum.LogGasSeries

@[expose] public section

/-!
# Log-gas reduction, part 4: Stirling asymptotics, smearing, negative definiteness, and `𝒟₂`

This file proves the continuous potential-theoretic half of Lemma 4.2:
* Exact one-sided Stirling / factorial bounds (`log_fact_le_Fq`, `Fq_le_log_fact`,
  `sum_log_fact_shift_le`, `neg_sum_log_fact_le`) and the exact potential bound
  `neg_log_Dpoly_le`.
* Negative definiteness of the logarithmic kernel (`neg_definite_log`) for bounded compactly
  supported mean-zero measurable functions `τ`, via the Frullani kernel
  `K_{ε, M}(u) = (1/2) ∫_ε^M (e^{-t} - e^{-t u²}) / t dt`, the Gaussian cosine integral, and
  two applications of 1D dominated convergence.
* Smearing of cap-2 integer configurations into a bounded density `σ` with `0 ≤ σ ≤ 2`,
  discrete-to-continuous energy comparison (`log d - Φ(d) ≤ 1/d²`), midpoint concavity
  potential comparison, and the master dual bound `discrete_logGas_le_D2`.
-/

open Real Set MeasureTheory Filter intervalIntegral Finset
open scoped Topology
open FourNum.Frost

namespace FourNum.LogGas

/-! ## 1. Elementary `Fq` / `Gq` and factorial asymptotics -/

lemma Fq_ge_neg_one {t : ℝ} (ht : 0 ≤ t) : -1 ≤ Fq t := by
  unfold Fq
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have h := one_sub_inv_le_log_of_pos hpos
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at hmul
    linarith

lemma Fq_mono_on_Ici_one : MonotoneOn Fq (Ici 1) := by
  intro a ha b hb hab
  have ha1 : (1 : ℝ) ≤ a := ha
  have hlog : ∀ t ∈ Icc a b, 0 ≤ log t := fun t ht =>
    log_nonneg (ha1.trans ht.1)
  have hint : ∫ t in a..b, log t = Fq b - Fq a := by
    rw [integral_log]; unfold Fq; ring
  have hnn : 0 ≤ ∫ t in a..b, log t := by
    refine intervalIntegral.integral_nonneg hab fun t ht => hlog t ht
  linarith

lemma log_fact_le_Fq (n : ℕ) :
    log (n.factorial : ℝ) ≤ Fq (n : ℝ) + log ((n : ℝ) + 1) + 1 := by
  cases n with
  | zero =>
    simp [Fq]
  | succ n =>
    have hsum : log ((n + 1).factorial : ℝ) = ∑ k ∈ range (n + 1), log ((k : ℝ) + 1) := by
      clear * -
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
          sum_range_succ, ← ih]
        push_cast; ring
    have hstep : ∀ k ∈ range (n + 1),
        log ((k : ℝ) + 1) ≤ ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), log t := by
      intro k _
      have hconst : log ((k : ℝ) + 1) = ∫ _t in ((k : ℝ) + 1)..((k : ℝ) + 2), log ((k : ℝ) + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        (intervalIntegrable_log' (a := (k : ℝ) + 1) (b := (k : ℝ) + 2)) fun t ht => ?_
      exact log_le_log (by positivity) ht.1
    have hle1 : log ((n + 1).factorial : ℝ) ≤
        ∫ t in (1 : ℝ)..((n : ℝ) + 2), log t := by
      rw [hsum]
      calc ∑ k ∈ range (n + 1), log ((k : ℝ) + 1)
          ≤ ∑ k ∈ range (n + 1), ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), log t := sum_le_sum hstep
        _ = ∫ t in ((0 : ℕ) : ℝ) + 1..(((n + 1 : ℕ) : ℝ) + 1), log t := by
            have := intervalIntegral.sum_integral_adjacent_intervals
              (a := fun k : ℕ => (k : ℝ) + 1) (n := n + 1) (μ := volume) (f := log)
              (fun k _ => intervalIntegrable_log' (a := (k : ℝ) + 1) (b := ((k + 1 : ℕ) : ℝ) + 1))
            convert this using 1
            refine sum_congr rfl fun k _ => ?_
            push_cast; congr 1; ring
        _ = ∫ t in (1 : ℝ)..((n : ℝ) + 2), log t := by push_cast; congr 1 <;> ring
    rw [integral_log] at hle1
    have hdiv : ((n : ℝ) + 1) * (log ((n : ℝ) + 2) - log ((n : ℝ) + 1)) ≤ 1 := by
      rw [← log_div (by positivity) (by positivity)]
      have h1 := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 2) / ((n : ℝ) + 1) by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      have h3 : ((n : ℝ) + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1) - 1) = 1 := by
        field_simp; ring
      linarith
    unfold Fq
    push_cast
    simp only [log_one, mul_zero, sub_zero] at hle1
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

lemma Fq_le_log_fact (n : ℕ) : Fq (n : ℝ) ≤ log (n.factorial : ℝ) := by
  have hsum : log (n.factorial : ℝ) = ∑ k ∈ range n, log ((k : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
        sum_range_succ, ← ih]
      push_cast; ring
  have hstep : ∀ k ∈ range n, ∫ t in (k : ℝ)..((k : ℝ) + 1), log t ≤ log ((k : ℝ) + 1) := by
    intro k _
    have hconst : log ((k : ℝ) + 1) = ∫ _t in (k : ℝ)..((k : ℝ) + 1), log ((k : ℝ) + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_log' (a := (k : ℝ)) (b := (k : ℝ) + 1))
      (continuous_const.intervalIntegrable _ _) fun t ht => ?_
    rcases (show (0 : ℝ) ≤ t by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]).eq_or_lt with rfl | hpos
    · rw [log_zero]; exact log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · exact log_le_log hpos ht.2
  have hle : ∫ t in (0 : ℝ)..(n : ℝ), log t ≤ log (n.factorial : ℝ) := by
    rw [hsum]
    calc ∫ t in (0 : ℝ)..(n : ℝ), log t
        = ∑ k ∈ range n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), log t := by
          simpa using (intervalIntegral.sum_integral_adjacent_intervals
            (a := fun k : ℕ => (k : ℝ)) (n := n) (μ := volume) (f := log)
            (fun k _ => intervalIntegrable_log')).symm
      _ = ∑ k ∈ range n, ∫ t in (k : ℝ)..((k : ℝ) + 1), log t := by
          refine sum_congr rfl fun k _ => by push_cast; rfl
      _ ≤ ∑ k ∈ range n, log ((k : ℝ) + 1) := sum_le_sum hstep
  rw [integral_log] at hle
  unfold Fq
  simp only [log_zero, mul_zero, sub_zero] at hle
  linarith

lemma Gq_mul {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    Gq (m * t) = m ^ 2 * (t ^ 2 / 2 * log m + Gq t) := by
  unfold Gq
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [log_mul hm.ne' hpos.ne']; ring

/-- Upper bound for `∑_{j < m} log ((j + K - m)!)` in terms of `s_N(κ) = G(κ) - G(κ - 1)`. -/
theorem sum_log_fact_shift_le {m K : ℕ} (hm : 0 < m) (hmK : m < K) :
    ∑ j ∈ range m, log (((j + (K - m)).factorial : ℝ)) ≤
      ((K : ℝ) / m - 1 / 2) * (m : ℝ) ^ 2 * log m +
        (Gq ((K : ℝ) / m) - Gq ((K : ℝ) / m - 1)) * (m : ℝ) ^ 2 +
        (m : ℝ) * (log ((K : ℝ) + 1) + 1) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : ∀ j ∈ range m,
      log (((j + (K - m)).factorial : ℝ)) ≤
        Fq ((j + (K - m) : ℕ) : ℝ) + log ((K : ℝ) + 1) + 1 := by
    intro j hj
    have hjlt := mem_range.mp hj
    refine (log_fact_le_Fq (j + (K - m))).trans ?_
    have hle : ((j + (K - m) : ℕ) : ℝ) + 1 ≤ (K : ℝ) + 1 := by
      exact_mod_cast (show j + (K - m) + 1 ≤ K + 1 by omega)
    linarith [log_le_log (by positivity) hle]
  have h2 : ∑ j ∈ range m, Fq ((j + (K - m) : ℕ) : ℝ) ≤
      Gq (K : ℝ) - Gq ((K - m : ℕ) : ℝ) := by
    have hstep : ∀ j ∈ range m,
        Fq ((j + (K - m) : ℕ) : ℝ) ≤
          ∫ t in ((j + (K - m) : ℕ) : ℝ)..(((j + 1 + (K - m) : ℕ) : ℝ)), Fq t := by
      intro j _
      have hge1 : (1 : ℝ) ≤ ((j + (K - m) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ j + (K - m) by omega)
      have hconst : Fq ((j + (K - m) : ℕ) : ℝ) =
          ∫ _t in ((j + (K - m) : ℕ) : ℝ)..(((j + 1 + (K - m) : ℕ) : ℝ)),
            Fq ((j + (K - m) : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith)
        (continuous_const.intervalIntegrable _ _) (continuous_Fq.intervalIntegrable _ _)
        fun t ht => Fq_mono_on_Ici_one hge1 (hge1.trans ht.1) ht.1
    calc ∑ j ∈ range m, Fq ((j + (K - m) : ℕ) : ℝ)
        ≤ ∑ j ∈ range m,
            ∫ t in ((j + (K - m) : ℕ) : ℝ)..(((j + 1 + (K - m) : ℕ) : ℝ)), Fq t :=
          sum_le_sum hstep
      _ = ∫ t in ((K - m : ℕ) : ℝ)..(K : ℝ), Fq t := by
          have := intervalIntegral.sum_integral_adjacent_intervals
            (a := fun j : ℕ => ((j + (K - m) : ℕ) : ℝ)) (n := m) (μ := volume) (f := Fq)
            (fun j _ => continuous_Fq.intervalIntegrable _ _)
          rw [show (0 + (K - m) : ℕ) = K - m by omega,
            show (m + (K - m) : ℕ) = K by omega] at this
          exact this
      _ = Gq (K : ℝ) - Gq ((K - m : ℕ) : ℝ) := integral_Fq _ _
  set κ : ℝ := (K : ℝ) / m with hκ_def
  have hK_eq : (K : ℝ) = (m : ℝ) * κ := by rw [hκ_def]; field_simp
  have hKm_eq : ((K - m : ℕ) : ℝ) = (m : ℝ) * (κ - 1) := by
    rw [Nat.cast_sub hmK.le, hκ_def]; field_simp
  have hκ1 : 0 ≤ κ - 1 := by
    rw [hκ_def, sub_nonneg, one_le_div hmR]; exact_mod_cast hmK.le
  have hGq_eq : Gq (K : ℝ) - Gq ((K - m : ℕ) : ℝ) =
      (κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 := by
    rw [hK_eq, hKm_eq, Gq_mul hmR (by positivity), Gq_mul hmR hκ1]
    ring
  calc ∑ j ∈ range m, log (((j + (K - m)).factorial : ℝ))
      ≤ ∑ j ∈ range m, (Fq ((j + (K - m) : ℕ) : ℝ) + (log ((K : ℝ) + 1) + 1)) := by
        refine sum_le_sum fun j hj => ?_; linarith [h1 j hj]
    _ = (∑ j ∈ range m, Fq ((j + (K - m) : ℕ) : ℝ)) + (m : ℝ) * (log ((K : ℝ) + 1) + 1) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by linarith [h2, hGq_eq]

/-- Upper bound for `-∑_{k < m} log (k!)` in terms of `-(1/2) m² log m + (3/4) m²`. -/
theorem neg_sum_log_fact_le {m : ℕ} (hm : 0 < m) :
    -(∑ k ∈ range m, log (k.factorial : ℝ)) ≤
      -(1 / 2) * (m : ℝ) ^ 2 * log m + (3 / 4) * (m : ℝ) ^ 2 + (m : ℝ) * log m + 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : ∑ k ∈ range m, Fq (k : ℝ) ≤ ∑ k ∈ range m, log (k.factorial : ℝ) :=
    sum_le_sum fun k _ => Fq_le_log_fact k
  -- Show `Gq m - Fq m - 1 ≤ ∑_{k < m} Fq k`
  have h2 : Gq (m : ℝ) - Fq (m : ℝ) - 1 ≤ ∑ k ∈ range m, Fq (k : ℝ) := by
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, range_one, sum_singleton]
        unfold Gq Fq
        simp only [log_one, log_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]
        norm_num
      | succ m'' =>
        set n := m'' + 1
        have hsplit : ∑ k ∈ range (n + 1), Fq (k : ℝ) =
            Fq 0 + ∑ k ∈ range n, Fq ((k + 1 : ℕ) : ℝ) := by
          rw [sum_range_succ']
          simp [add_comm]
        have hstep : ∀ k ∈ range n,
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Fq t ≤ Fq ((k + 1 : ℕ) : ℝ) + if k = 0 then 1 else 0 := by
          intro k _
          by_cases hk0 : k = 0
          · subst hk0
            simp only [Nat.cast_zero, Nat.cast_one, zero_add, ↓reduceIte]
            rw [integral_Fq]
            unfold Gq Fq
            simp only [log_one, log_zero, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
            norm_num
          · simp only [hk0, ↓reduceIte, add_zero]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            have hconst : Fq ((k + 1 : ℕ) : ℝ) =
                ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Fq ((k + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
            rw [hconst]
            refine intervalIntegral.integral_mono_on (by push_cast; linarith)
              (continuous_Fq.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
              fun t ht => Fq_mono_on_Ici_one (hk1.trans ht.1)
                (Set.mem_Ici.mpr (by exact_mod_cast (show 1 ≤ k + 1 by omega))) ht.2
        have hsum_int : Gq (n : ℝ) ≤ (∑ k ∈ range n, Fq ((k + 1 : ℕ) : ℝ)) + 1 := by
          have hadj : ∫ t in (0 : ℝ)..(n : ℝ), Fq t =
              ∑ k ∈ range n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Fq t := by
            simpa using (intervalIntegral.sum_integral_adjacent_intervals
              (a := fun k : ℕ => (k : ℝ)) (n := n) (μ := volume) (f := Fq)
              (fun k _ => continuous_Fq.intervalIntegrable _ _)).symm
          rw [integral_Fq, show Gq 0 = 0 by simp [Gq], sub_zero] at hadj
          have hite : ∑ k ∈ range n, (if k = 0 then (1 : ℝ) else 0) ≤ 1 := by
            by_cases hn0 : 0 ∈ range n
            · rw [sum_ite_eq' (range n) 0, if_pos hn0]
            · rw [sum_ite_eq' (range n) 0, if_neg hn0]; norm_num
          calc Gq (n : ℝ)
              = ∑ k ∈ range n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Fq t := hadj
            _ ≤ ∑ k ∈ range n, (Fq ((k + 1 : ℕ) : ℝ) + if k = 0 then 1 else 0) :=
                sum_le_sum hstep
            _ = (∑ k ∈ range n, Fq ((k + 1 : ℕ) : ℝ)) +
                  ∑ k ∈ range n, (if k = 0 then (1 : ℝ) else 0) := sum_add_distrib
            _ ≤ (∑ k ∈ range n, Fq ((k + 1 : ℕ) : ℝ)) + 1 := by linarith
        have hlast : Gq ((n + 1 : ℕ) : ℝ) - Gq (n : ℝ) ≤ Fq ((n + 1 : ℕ) : ℝ) := by
          rw [← integral_Fq (n : ℝ) ((n + 1 : ℕ) : ℝ)]
          have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hconst : Fq ((n + 1 : ℕ) : ℝ) =
              ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Fq ((n + 1 : ℕ) : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          rw [hconst]
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            (continuous_Fq.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            fun t ht => Fq_mono_on_Ici_one (hge1.trans ht.1)
              (Set.mem_Ici.mpr (by exact_mod_cast (show 1 ≤ n + 1 by omega))) ht.2
        rw [hsplit, show Fq 0 = 0 by simp [Fq], zero_add]
        linarith
  have hGq : Gq (m : ℝ) = (1 / 2) * (m : ℝ) ^ 2 * log m - (3 / 4) * (m : ℝ) ^ 2 := by
    unfold Gq; ring
  have hFq : Fq (m : ℝ) ≤ (m : ℝ) * log m := by unfold Fq; linarith
  linarith

/-- Exact one-sided potential bound: `-log D_K(n) ≤ -K log m - m V_W^{(K/m)}(n/m)`. -/
theorem neg_log_Dpoly_le {m K n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) :
    -log (Dpoly K (n : ℝ)) ≤ -(K : ℝ) * log m - (m : ℝ) * VW ((K : ℝ) / m) ((n : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogD : log (Dpoly K (n : ℝ)) = ∑ ℓ ∈ range K, log ((n : ℝ) + (ℓ : ℝ) + 1) := by
    unfold Dpoly
    rw [log_prod (fun ℓ hℓ => by
      have := (mem_Ico.mp hℓ).1; positivity)]
    refine sum_bij (fun ℓ _ => ℓ - 1) (fun ℓ hℓ => mem_range.mpr (by have := mem_Ico.mp hℓ; omega))
      (fun a ha b hb h => by have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
      (fun k hk => ⟨k + 1, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩)
      (fun ℓ hℓ => by
        have h1 : 1 ≤ ℓ := (mem_Ico.mp hℓ).1
        congr 1; rw [Nat.cast_sub h1]; push_cast; ring)
  have hstep : ∀ ℓ ∈ range K,
      ∫ t in (ℓ : ℝ)..((ℓ : ℝ) + 1), log ((n : ℝ) + t) ≤ log ((n : ℝ) + (ℓ : ℝ) + 1) := by
    intro ℓ _
    have hconst : log ((n : ℝ) + (ℓ : ℝ) + 1) =
        ∫ _t in (ℓ : ℝ)..((ℓ : ℝ) + 1), log ((n : ℝ) + (ℓ : ℝ) + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    have hcont : ContinuousOn (fun t : ℝ => log ((n : ℝ) + t)) (uIcc (ℓ : ℝ) ((ℓ : ℝ) + 1)) := by
      refine ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      linarith [ht.1]
    refine intervalIntegral.integral_mono_on (by linarith)
      hcont.intervalIntegrable (continuous_const.intervalIntegrable _ _) fun t ht =>
        log_le_log (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) ℓ]) (by linarith [ht.2])
  have hint_le : ∫ t in (0 : ℝ)..(K : ℝ), log ((n : ℝ) + t) ≤ log (Dpoly K (n : ℝ)) := by
    rw [hlogD]
    have hadj := (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun ℓ : ℕ => (ℓ : ℝ)) (n := K) (μ := volume) (f := fun t => log ((n : ℝ) + t))
      (fun ℓ _ => by
        refine (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (by linarith [ht.1, hnR, Nat.cast_nonneg (α := ℝ) ℓ]))).symm
    simp only [Nat.cast_zero] at hadj
    rw [hadj]
    calc ∑ ℓ ∈ range K, ∫ t in (ℓ : ℝ)..((ℓ + 1 : ℕ) : ℝ), log ((n : ℝ) + t)
        = ∑ ℓ ∈ range K, ∫ t in (ℓ : ℝ)..((ℓ : ℝ) + 1), log ((n : ℝ) + t) :=
          sum_congr rfl fun ℓ _ => by push_cast; rfl
      _ ≤ ∑ ℓ ∈ range K, log ((n : ℝ) + (ℓ : ℝ) + 1) := sum_le_sum hstep
  have hint_eq : ∫ t in (0 : ℝ)..(K : ℝ), log ((n : ℝ) + t) =
      (K : ℝ) * log m + (m : ℝ) * VW ((K : ℝ) / m) ((n : ℝ) / m) := by
    rw [intervalIntegral.integral_comp_add_left log (n : ℝ), integral_log]
    rw [add_zero]
    unfold VW
    have h1 : (n : ℝ) + (K : ℝ) = (m : ℝ) * ((n : ℝ) / m + (K : ℝ) / m) := by field_simp
    have h2 : (n : ℝ) = (m : ℝ) * ((n : ℝ) / m) := by field_simp
    have hpos1 : (0 : ℝ) < (n : ℝ) / m + (K : ℝ) / m := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) / m := by positivity
    rw [h1, log_mul hmR.ne' hpos1.ne']
    conv_lhs => rw [h2, log_mul hmR.ne' hpos2.ne']
    field_simp
    ring
  linarith

/-! ## 2. Negative definiteness of the logarithmic kernel (Frullani + Gaussian cosine) -/

/-- Real Gaussian cosine transform, deduced from Mathlib's `fourierIntegral_gaussian`. -/
lemma integral_exp_neg_mul_sq_mul_cos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ∫ ξ : ℝ, exp (-(1 / (4 * t)) * ξ ^ 2) * cos (z * ξ) =
      Real.sqrt (4 * Real.pi * t) * exp (-t * z ^ 2) := by
  let b : ℂ := ((1 / (4 * t) : ℝ) : ℂ)
  have hb : 0 < b.re := by simp [b]; positivity
  have hfg := fourierIntegral_gaussian hb (z : ℂ)
  have hint : Integrable (fun ξ : ℝ => Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
      Complex.exp (-b * (ξ : ℂ) ^ 2)) := by
    have h := integrable_cexp_quadratic hb (Complex.I * (z : ℂ)) 0
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← Complex.exp_add]; congr 1; ring
  have hre := congrArg Complex.re hfg
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at hre
  have hlhs : (fun ξ : ℝ => Complex.reCLM (Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
      Complex.exp (-b * (ξ : ℂ) ^ 2))) =
      fun ξ : ℝ => exp (-(1 / (4 * t)) * ξ ^ 2) * cos (z * ξ) := by
    funext ξ
    rw [Complex.reCLM_apply]
    have h1 : Complex.I * (z : ℂ) * (ξ : ℂ) = ((z * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -b * (ξ : ℂ) ^ 2 = ((-(1 / (4 * t)) * ξ ^ 2 : ℝ) : ℂ) := by
      simp [b]
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hrhs : ((Real.pi / b) ^ (1 / 2 : ℂ) * Complex.exp (-(z : ℂ) ^ 2 / (4 * b))).re =
      Real.sqrt (4 * Real.pi * t) * exp (-t * z ^ 2) := by
    have hpi : (Real.pi : ℂ) / b = ((4 * Real.pi * t : ℝ) : ℂ) := by
      simp only [b]; push_cast; field_simp [ht.ne']
    have harg : -(z : ℂ) ^ 2 / (4 * b) = ((-t * z ^ 2 : ℝ) : ℂ) := by
      simp only [b]; push_cast; field_simp [ht.ne']
    rw [hpi, harg, ← Complex.ofReal_exp]
    have hcpow : ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * t),
        ← Real.sqrt_eq_rpow]
    rw [hcpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

/-- Positive definiteness of the Gaussian kernel `e^{-t (x - y)²}` for `t > 0`. -/
lemma gaussian_kernel_nonneg {t R B : ℝ} (ht : 0 < t) (hR : 0 < R) (hB : 0 ≤ B)
    {τ : ℝ → ℝ} (hmeas : Measurable τ) (hsupp : ∀ x, x ∉ Icc 0 R → τ x = 0)
    (hbd : ∀ x, |τ x| ≤ B) :
    0 ≤ ∫ x, (∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x := by
  have hτ_int : Integrable τ := by
    have h1 : Integrable (fun x : ℝ => (Icc 0 R).indicator (fun _ => B) x) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine h1.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · simp only [indicator_of_mem hx, Real.norm_eq_abs]; exact hbd x
    · simp only [indicator_of_notMem hx, hsupp x hx, norm_zero, le_rfl]
  have hτ_abs_int : Integrable (fun x => |τ x|) := hτ_int.abs
  have ha : 0 < 1 / (4 * t) := by positivity
  have hg_int : Integrable (fun ξ : ℝ => exp (-(1 / (4 * t)) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hfactor : ∀ x y : ℝ, exp (-t * (x - y) ^ 2) =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∫ ξ : ℝ, exp (-(1 / (4 * t)) * ξ ^ 2) * cos ((x - y) * ξ) := by
    intro x y
    rw [integral_exp_neg_mul_sq_mul_cos ht (x - y)]
    field_simp [hsqrt_pos.ne']
  have hinner : ∀ x : ℝ,
      ∫ y, exp (-t * (x - y) ^ 2) * τ y =
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
          ∫ ξ : ℝ, exp (-(1 / (4 * t)) * ξ ^ 2) * ∫ y, cos ((x - y) * ξ) * τ y := by
    intro x
    have hrew : (fun y => exp (-t * (x - y) ^ 2) * τ y) =
        fun y => (Real.sqrt (4 * Real.pi * t))⁻¹ *
          ∫ ξ : ℝ, (exp (-(1 / (4 * t)) * ξ ^ 2) * cos ((x - y) * ξ)) * τ y := by
      funext y
      rw [hfactor x y, mul_assoc, ← MeasureTheory.integral_mul_const]
    rw [hrew, MeasureTheory.integral_const_mul]
    congr 1
    have hfub : Integrable (Function.uncurry fun y ξ : ℝ =>
        (exp (-(1 / (4 * t)) * ξ ^ 2) * cos ((x - y) * ξ)) * τ y) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => |τ p.1| * exp (-(1 / (4 * t)) * p.2 ^ 2))
          (volume.prod volume) := hτ_abs_int.mul_prod hg_int
      have hmeas2 : Measurable (Function.uncurry fun y ξ : ℝ =>
          (exp (-(1 / (4 * t)) * ξ ^ 2) * cos ((x - y) * ξ)) * τ y) := by
        unfold Function.uncurry
        exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))).measurable.mul
          (Real.continuous_cos.comp ((continuous_const.sub continuous_fst).mul continuous_snd)).measurable).mul
          (hmeas.comp measurable_fst)
      refine hdom.mono' hmeas2.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hcos : |cos ((x - p.1) * p.2)| ≤ 1 := abs_cos_le_one _
      have h1 := mul_le_of_le_one_right (exp_pos (-(1 / (4 * t)) * p.2 ^ 2)).le hcos
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (τ p.1))
      linarith
    rw [integral_integral_swap hfub]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have houter :
      ∫ x, (∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x =
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
          ∫ ξ : ℝ, exp (-(1 / (4 * t)) * ξ ^ 2) *
            ((∫ x, cos (x * ξ) * τ x) ^ 2 + (∫ x, sin (x * ξ) * τ x) ^ 2) := by
    have hrew : (fun x => (∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x) =
        fun x => (Real.sqrt (4 * Real.pi * t))⁻¹ *
          ∫ ξ : ℝ, (exp (-(1 / (4 * t)) * ξ ^ 2) * (∫ y, cos ((x - y) * ξ) * τ y)) * τ x := by
      funext x
      rw [hinner x, mul_assoc, ← MeasureTheory.integral_mul_const]
    rw [hrew, MeasureTheory.integral_const_mul]
    congr 1
    have hM : 0 ≤ ∫ y, |τ y| := integral_nonneg fun _ => abs_nonneg _
    have hfub2 : Integrable (Function.uncurry fun x ξ : ℝ =>
        (exp (-(1 / (4 * t)) * ξ ^ 2) * (∫ y, cos ((x - y) * ξ) * τ y)) * τ x)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          ((∫ y, |τ y|) * |τ p.1|) * exp (-(1 / (4 * t)) * p.2 ^ 2)) (volume.prod volume) :=
        (hτ_abs_int.const_mul _).mul_prod hg_int
      have hmeas_inner : Measurable (fun p : ℝ × ℝ => ∫ y, cos ((p.1 - y) * p.2) * τ y) := by
        have h1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) =>
            cos ((p.1 - y) * p.2) * τ y) := by
          unfold Function.uncurry
          exact (Real.continuous_cos.comp
            (((continuous_fst.comp continuous_fst).sub continuous_snd).mul
              (continuous_snd.comp continuous_fst))).measurable.mul (hmeas.comp measurable_snd)
        exact h1.stronglyMeasurable.integral_prod_right.measurable
      have hmeas2 : Measurable (Function.uncurry fun x ξ : ℝ =>
          (exp (-(1 / (4 * t)) * ξ ^ 2) * (∫ y, cos ((x - y) * ξ) * τ y)) * τ x) := by
        unfold Function.uncurry
        exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))).measurable.mul
          hmeas_inner).mul (hmeas.comp measurable_fst)
      refine hdom.mono' hmeas2.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hbd_in : |∫ y, cos ((p.1 - y) * p.2) * τ y| ≤ ∫ y, |τ y| := by
        calc |∫ y, cos ((p.1 - y) * p.2) * τ y|
            ≤ ∫ y, |cos ((p.1 - y) * p.2) * τ y| := by
              have h := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
                (fun y => cos ((p.1 - y) * p.2) * τ y)
              simp only [Real.norm_eq_abs] at h
              exact h
          _ ≤ ∫ y, |τ y| := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hτ_abs_int
                (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      have h1 := mul_le_mul_of_nonneg_left hbd_in (exp_pos (-(1 / (4 * t)) * p.2 ^ 2)).le
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (τ p.1))
      linarith
    rw [integral_integral_swap hfub2]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hcos_int : Integrable (fun y => cos (y * ξ) * τ y) :=
      hτ_abs_int.mono'
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).measurable.mul hmeas).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    have hsin_int : Integrable (fun y => sin (y * ξ) * τ y) :=
      hτ_abs_int.mono'
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).measurable.mul hmeas).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    have hcs : ∀ x : ℝ, ∫ y, cos ((x - y) * ξ) * τ y =
        cos (x * ξ) * (∫ y, cos (y * ξ) * τ y) + sin (x * ξ) * (∫ y, sin (y * ξ) * τ y) := by
      intro x
      have hpt : (fun y => cos ((x - y) * ξ) * τ y) =
          fun y => cos (x * ξ) * (cos (y * ξ) * τ y) + sin (x * ξ) * (sin (y * ξ) * τ y) := by
        funext y
        rw [sub_mul, Real.cos_sub]; ring
      rw [hpt, integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    simp_rw [hcs]
    have hexp : (fun x => (exp (-(1 / (4 * t)) * ξ ^ 2) *
          (cos (x * ξ) * (∫ y, cos (y * ξ) * τ y) + sin (x * ξ) * (∫ y, sin (y * ξ) * τ y))) * τ x) =
        fun x => exp (-(1 / (4 * t)) * ξ ^ 2) *
          ((∫ y, cos (y * ξ) * τ y) * (cos (x * ξ) * τ x) +
           (∫ y, sin (y * ξ) * τ y) * (sin (x * ξ) * τ x)) := by
      funext x; ring
    rw [hexp, MeasureTheory.integral_const_mul, integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  rw [houter]
  refine mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (integral_nonneg fun ξ => ?_)
  exact mul_nonneg (exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The Frullani-regularized logarithmic kernel `K_{ε, M}(u) = (1/2) ∫_ε^M (e^{-t} - e^{-t u²})/t dt`. -/
noncomputable def frullaniK (ε M u : ℝ) : ℝ :=
  (1 / 2) * ∫ t in ε..M, (exp (-t) - exp (-t * u ^ 2)) / t

lemma frullaniK_eq_sub {ε M u : ℝ} (hε : 0 < ε) (hM : ε ≤ M) (hu : u ≠ 0) :
    frullaniK ε M u =
      (1 / 2) * ((∫ t in ε..(ε * u ^ 2), exp (-t) / t) -
        ∫ t in M..(M * u ^ 2), exp (-t) / t) := by
  unfold frullaniK
  congr 1
  have ha : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hcont1 : ContinuousOn (fun t : ℝ => exp (-t) / t) (uIcc ε M) := by
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht; linarith [ht.1]
  have hcont2 : ContinuousOn (fun t : ℝ => exp (-t * u ^ 2) / t) (uIcc ε M) := by
    refine (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn.div
      continuousOn_id fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht; linarith [ht.1]
  have hsub : ∫ t in ε..M, (exp (-t) - exp (-t * u ^ 2)) / t =
      (∫ t in ε..M, exp (-t) / t) - ∫ t in ε..M, exp (-t * u ^ 2) / t := by
    simp_rw [sub_div]
    exact intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable
  have hchg : ∫ t in ε..M, exp (-t * u ^ 2) / t = ∫ s in (ε * u ^ 2)..(M * u ^ 2), exp (-s) / s := by
    have h1 := intervalIntegral.integral_comp_mul_right (fun s : ℝ => exp (-s) / s) (a := ε) (b := M) ha.ne'
    have h2 : (fun t : ℝ => exp (-t * u ^ 2) / t) =
        fun t => u ^ 2 * (exp (-(t * u ^ 2)) / (t * u ^ 2)) := by
      funext t
      by_cases ht0 : t = 0
      · subst ht0; simp
      · field_simp [ha.ne', ht0]
    rw [h2, intervalIntegral.integral_const_mul, h1, smul_eq_mul]
    field_simp [ha.ne']
  have hcont_all : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun t : ℝ => exp (-t) / t) volume a b := by
    intro a b ha' hb'
    refine (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
      fun t ht => ?_).intervalIntegrable
    rw [Set.mem_uIcc] at ht
    dsimp only [id_eq]
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ne_of_gt (by linarith)
  have hMpos : 0 < M := lt_of_lt_of_le hε hM
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_all ε (ε * u ^ 2) hε (mul_pos hε ha))
    (hcont_all (ε * u ^ 2) M (mul_pos hε ha) hMpos)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_all (ε * u ^ 2) M (mul_pos hε ha) hMpos)
    (hcont_all M (M * u ^ 2) hMpos (mul_pos hMpos ha))
  rw [hsub, hchg, ← hsplit1, ← hsplit2]
  ring

lemma abs_frullaniK_le {ε M u : ℝ} (hε : 0 < ε) (hM : ε ≤ M) (hu : u ≠ 0) :
    |frullaniK ε M u| ≤ |log (|u|)| := by
  have ha : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hlog_eq : (1 / 2) * |log (u ^ 2)| = |log (|u|)| := by
    rw [← sq_abs u, log_pow]; push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← hlog_eq, frullaniK_eq_sub hε hM hu]
  have hint_pos : ∀ a b : ℝ, 0 < a → a ≤ b →
      0 ≤ ∫ t in a..b, exp (-t) / t ∧ ∫ t in a..b, exp (-t) / t ≤ log (b / a) := by
    intro a b ha' hab
    have hcont : ContinuousOn (fun t : ℝ => exp (-t) / t) (uIcc a b) := by
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht; exact ne_of_gt (by linarith [ht.1])
    have hcont_inv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc a b) := by
      refine continuousOn_inv₀.mono fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht; exact ne_of_gt (by linarith [ht.1])
    constructor
    · exact intervalIntegral.integral_nonneg hab fun t ht =>
        div_nonneg (exp_pos _).le (by linarith [ht.1])
    · calc ∫ t in a..b, exp (-t) / t
          ≤ ∫ t in a..b, t⁻¹ := by
            refine intervalIntegral.integral_mono_on hab hcont.intervalIntegrable
              hcont_inv.intervalIntegrable fun t ht => ?_
            rw [div_eq_mul_inv]
            refine mul_le_of_le_one_left (inv_nonneg.mpr (by linarith [ht.1])) ?_
            rw [exp_le_one_iff]; linarith [ht.1]
        _ = log (b / a) := integral_inv (by rw [Set.uIcc_of_le hab]; intro h; linarith [h.1])
  rcases le_total 1 (u ^ 2) with hge1 | hle1
  · have h1 := hint_pos ε (ε * u ^ 2) hε (by nlinarith)
    have h2 := hint_pos M (M * u ^ 2) (by linarith) (by nlinarith)
    have hdiv1 : ε * u ^ 2 / ε = u ^ 2 := by field_simp [hε.ne']
    rw [hdiv1] at h1
    have hnn : 0 ≤ frullaniK ε M u := by
      unfold frullaniK
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hM fun t ht => ?_)
      refine div_nonneg ?_ (by linarith [ht.1])
      rw [sub_nonneg, exp_le_exp]; nlinarith [ht.1]
    rw [frullaniK_eq_sub hε hM hu] at hnn
    rw [abs_of_nonneg hnn, abs_of_nonneg (log_nonneg hge1)]
    linarith [h1.2, h2.1]
  · have h1 := hint_pos (ε * u ^ 2) ε (mul_pos hε ha) (by nlinarith)
    have h2 := hint_pos (M * u ^ 2) M (mul_pos (lt_of_lt_of_le hε hM) ha) (by nlinarith)
    have hdiv1 : ε / (ε * u ^ 2) = (u ^ 2)⁻¹ := by field_simp [hε.ne', ha.ne']
    rw [hdiv1, log_inv] at h1
    have hnp : frullaniK ε M u ≤ 0 := by
      unfold frullaniK
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
      have h := intervalIntegral.integral_nonneg (μ := volume) hM
        (f := fun t => (exp (-t * u ^ 2) - exp (-t)) / t)
        fun t ht => div_nonneg (by rw [sub_nonneg, exp_le_exp]; nlinarith [ht.1]) (by linarith [ht.1])
      have hneg : ∫ t in ε..M, (exp (-t) - exp (-t * u ^ 2)) / t =
          -(∫ t in ε..M, (exp (-t * u ^ 2) - exp (-t)) / t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => by ring
      linarith
    rw [frullaniK_eq_sub hε hM hu] at hnp
    rw [abs_of_nonpos hnp, abs_of_nonpos (log_nonpos ha.le hle1)]
    rw [intervalIntegral.integral_symm (ε * u ^ 2) ε, intervalIntegral.integral_symm (M * u ^ 2) M]
    linarith [h1.2, h2.1]

lemma tendsto_frullaniK {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun n : ℕ => frullaniK (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) u) atTop (𝓝 (log |u|)) := by
  have ha : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hlog_eq : (1 / 2) * log (u ^ 2) = log |u| := by
    rw [← sq_abs u, log_pow]; push_cast; ring
  have hbound : ∀ n : ℕ,
      |frullaniK (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) u - log (|u|)| ≤
        (1 / 2) * (1 / ((n : ℝ) + 1) * |u ^ 2 - 1| +
          exp (-((n : ℝ) + 1) * min 1 (u ^ 2)) * |log (u ^ 2)|) := by
    intro n
    set ε := 1 / ((n : ℝ) + 1) with hε_def
    set M := (n : ℝ) + 1 with hM_def
    have hε : 0 < ε := by positivity
    have hM : ε ≤ M := by
      rw [hε_def, hM_def, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [frullaniK_eq_sub hε hM hu, ← hlog_eq]
    have hpart1 : |(∫ t in ε..(ε * u ^ 2), exp (-t) / t) - log (u ^ 2)| ≤ ε * |u ^ 2 - 1| := by
      have h0not : (0 : ℝ) ∉ uIcc ε (ε * u ^ 2) := by
        rw [Set.mem_uIcc]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith [mul_pos hε ha]
      have hlog_int : ∫ t in ε..(ε * u ^ 2), t⁻¹ = log (u ^ 2) := by
        rw [integral_inv h0not, show ε * u ^ 2 / ε = u ^ 2 by field_simp [hε.ne']]
      have hf_int : IntervalIntegrable (fun t : ℝ => exp (-t) / t) volume ε (ε * u ^ 2) := by
        refine (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
          fun t ht => ?_).intervalIntegrable
        rw [Set.mem_uIcc] at ht; dsimp only [id_eq]
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ne_of_gt (by linarith [mul_pos hε ha])
      have hg_int : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε (ε * u ^ 2) := by
        refine (continuousOn_inv₀.mono fun t ht => ?_).intervalIntegrable
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ne_of_gt (by linarith [mul_pos hε ha])
      rw [← hlog_int, ← intervalIntegral.integral_sub hf_int hg_int]
      have hnorm : ∀ t ∈ uIoc ε (ε * u ^ 2), ‖exp (-t) / t - t⁻¹‖ ≤ 1 := by
        intro t ht
        have htpos : 0 < t := by
          have := uIoc_subset_uIcc ht
          rw [Set.mem_uIcc] at this
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [mul_pos hε ha]
        rw [Real.norm_eq_abs, show exp (-t) / t - t⁻¹ = -(1 - exp (-t)) / t by field_simp; ring,
          abs_div, abs_neg, abs_of_pos htpos]
        have h1 : 0 ≤ 1 - exp (-t) := by rw [sub_nonneg, exp_le_one_iff]; linarith
        have h2 : 1 - exp (-t) ≤ t := by
          have := Real.add_one_le_exp (-t); linarith
        rw [abs_of_nonneg h1, div_le_one htpos]; exact h2
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs] at hle
      refine hle.trans (le_of_eq ?_)
      rw [one_mul, show ε * u ^ 2 - ε = ε * (u ^ 2 - 1) by ring, abs_mul, abs_of_pos hε]
    have hpart2 : |∫ t in M..(M * u ^ 2), exp (-t) / t| ≤
        exp (-M * min 1 (u ^ 2)) * |log (u ^ 2)| := by
      have hMpos : 0 < M := by positivity
      have hmin : ∀ t ∈ uIcc M (M * u ^ 2), exp (-t) ≤ exp (-M * min 1 (u ^ 2)) := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rw [exp_le_exp]
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · have : M * min 1 (u ^ 2) ≤ M := mul_le_of_le_one_right hMpos.le (min_le_left _ _)
          linarith
        · have : M * min 1 (u ^ 2) ≤ M * u ^ 2 := mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le
          linarith
      have h0not : (0 : ℝ) ∉ uIcc M (M * u ^ 2) := by
        rw [Set.mem_uIcc]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith [mul_pos hMpos ha]
      rcases le_total 1 (u ^ 2) with hge1 | hle1
      · have hleM : M ≤ M * u ^ 2 := by nlinarith
        have hnn : 0 ≤ ∫ t in M..(M * u ^ 2), exp (-t) / t :=
          intervalIntegral.integral_nonneg hleM fun t ht =>
            div_nonneg (exp_pos _).le (by linarith [ht.1])
        rw [abs_of_nonneg hnn, abs_of_nonneg (log_nonneg hge1)]
        calc ∫ t in M..(M * u ^ 2), exp (-t) / t
            ≤ ∫ t in M..(M * u ^ 2), exp (-M * min 1 (u ^ 2)) * t⁻¹ := by
              refine intervalIntegral.integral_mono_on hleM
                ((ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
                  fun t ht => by
                    rw [Set.uIcc_of_le hleM] at ht; dsimp only [id_eq]
                    exact ne_of_gt (by linarith [ht.1])).intervalIntegrable)
                ((continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => by
                  rw [Set.uIcc_of_le hleM] at ht; exact ne_of_gt (by linarith [ht.1]))).intervalIntegrable)
                fun t ht => by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_right (hmin t (by rw [Set.uIcc_of_le hleM]; exact ht))
                    (inv_nonneg.mpr (by linarith [ht.1]))
          _ = exp (-M * min 1 (u ^ 2)) * log (u ^ 2) := by
              rw [intervalIntegral.integral_const_mul, integral_inv h0not,
                show M * u ^ 2 / M = u ^ 2 by field_simp [hMpos.ne']]
      · have hleM : M * u ^ 2 ≤ M := by nlinarith
        rw [intervalIntegral.integral_symm (M * u ^ 2) M, abs_neg,
          abs_of_nonpos (log_nonpos ha.le hle1)]
        have hnn : 0 ≤ ∫ t in (M * u ^ 2)..M, exp (-t) / t :=
          intervalIntegral.integral_nonneg hleM fun t ht =>
            div_nonneg (exp_pos _).le (by linarith [ht.1, mul_pos hMpos ha])
        rw [abs_of_nonneg hnn]
        calc ∫ t in (M * u ^ 2)..M, exp (-t) / t
            ≤ ∫ t in (M * u ^ 2)..M, exp (-M * min 1 (u ^ 2)) * t⁻¹ := by
              refine intervalIntegral.integral_mono_on hleM
                ((ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
                  fun t ht => by
                    rw [Set.uIcc_of_le hleM] at ht; dsimp only [id_eq]
                    exact ne_of_gt (by linarith [ht.1, mul_pos hMpos ha])).intervalIntegrable)
                ((continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => by
                  rw [Set.uIcc_of_le hleM] at ht
                  exact ne_of_gt (by linarith [ht.1, mul_pos hMpos ha]))).intervalIntegrable)
                fun t ht => by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_right (hmin t (by rw [Set.uIcc_comm, Set.uIcc_of_le hleM]; exact ht))
                    (inv_nonneg.mpr (by linarith [ht.1, mul_pos hMpos ha]))
          _ = exp (-M * min 1 (u ^ 2)) * (-log (u ^ 2)) := by
              rw [intervalIntegral.integral_const_mul,
                integral_inv (by rw [Set.uIcc_comm]; exact h0not),
                show M / (M * u ^ 2) = (u ^ 2)⁻¹ by field_simp [hMpos.ne', ha.ne'], log_inv]
    have hdiff : (1 / 2) * ((∫ t in ε..(ε * u ^ 2), exp (-t) / t) -
        ∫ t in M..(M * u ^ 2), exp (-t) / t) - (1 / 2) * log (u ^ 2) =
        (1 / 2) * (((∫ t in ε..(ε * u ^ 2), exp (-t) / t) - log (u ^ 2)) -
          ∫ t in M..(M * u ^ 2), exp (-t) / t) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hpart1 hpart2)) (by norm_num)
  rw [Metric.tendsto_atTop]
  have ht1 : Tendsto (fun n : ℕ => (1 / 2) * (1 / ((n : ℝ) + 1) * |u ^ 2 - 1| +
      exp (-((n : ℝ) + 1) * min 1 (u ^ 2)) * |log (u ^ 2)|)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * |u ^ 2 - 1|) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |u ^ 2 - 1|
    have hB : Tendsto (fun n : ℕ => exp (-((n : ℝ) + 1) * min 1 (u ^ 2)) * |log (u ^ 2)|) atTop (𝓝 0) := by
      have hc : 0 < min 1 (u ^ 2) := lt_min zero_lt_one ha
      have hlin : Tendsto (fun n : ℕ => -((n : ℝ) + 1) * min 1 (u ^ 2)) atTop atBot := by
        have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * min 1 (u ^ 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hc
        exact (tendsto_neg_atTop_atBot.comp hnat).congr fun n => by dsimp; ring
      have hexp := (Real.tendsto_exp_atBot.comp hlin).mul_const |log (u ^ 2)|
      rw [zero_mul] at hexp
      exact hexp
    simpa using (hA.add hB).const_mul (1 / 2 : ℝ)
  intro δ hδ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht1) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
  rw [Real.dist_eq]
  exact (hbound n).trans_lt hNn

lemma integral_abs_log_sub_le {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ∈ Icc 0 R) :
    IntegrableOn (fun y => |log (|x - y|)|) (Icc 0 R) ∧
      ∫ y in Icc 0 R, |log (|x - y|)| ≤ 2 + 2 * R * max (log R) 0 := by
  have hint_log : IntegrableOn (fun y => log |x - y|) (Icc 0 R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegrable_log_abs_sub x 0 R)
  have hdom : ∀ y ∈ Icc 0 R, |log (|x - y|)| ≤ -log |x - y| + 2 * max (log R) 0 := by
    intro y hy
    have hxy : |x - y| ≤ R := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rcases le_total |x - y| 1 with h1 | h1
    · rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
      · rw [← h0, log_zero, abs_zero, neg_zero, zero_add]; exact mul_nonneg (by norm_num) (le_max_right _ _)
      · rw [abs_of_nonpos (log_nonpos hpos.le h1)]
        linarith [le_max_right (log R) 0]
    · have hlog_nn : 0 ≤ log |x - y| := log_nonneg h1
      have hlog_le : log |x - y| ≤ log R := log_le_log (by linarith) hxy
      rw [abs_of_nonneg hlog_nn]
      linarith [le_max_left (log R) 0]
  have hint_neg : IntegrableOn (fun y => -log |x - y|) (Icc 0 R) := hint_log.neg
  have hint_rhs : IntegrableOn (fun y => -log |x - y| + 2 * max (log R) 0) (Icc 0 R) :=
    hint_neg.add (integrableOn_const (by simp))
  have hint_abs : IntegrableOn (fun y => |log (|x - y|)|) (Icc 0 R) := hint_log.abs
  refine ⟨hint_abs, ?_⟩
  calc ∫ y in Icc 0 R, |log (|x - y|)|
      ≤ ∫ y in Icc 0 R, (-log |x - y| + 2 * max (log R) 0) :=
        setIntegral_mono_on hint_abs hint_rhs measurableSet_Icc hdom
    _ = -(∫ y in Icc 0 R, log |x - y|) + 2 * R * max (log R) 0 := by
        rw [integral_add hint_neg (integrableOn_const (by simp)), MeasureTheory.integral_neg,
          setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hR.le]
        ring
    _ = -(Fq (R - x) - Fq (0 - x)) + 2 * R * max (log R) 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le,
          integral_log_abs_sub]
    _ ≤ 2 + 2 * R * max (log R) 0 := by
        rw [zero_sub, Fq_neg]
        linarith [Fq_ge_neg_one (show 0 ≤ R - x by linarith [hx.2]), Fq_ge_neg_one hx.1]

/-- **Negative definiteness of the logarithmic kernel**: for any bounded compactly supported
measurable `τ : ℝ → ℝ` with `∫ τ = 0`, `∬ log |x - y| τ(x) τ(y) dy dx ≤ 0`. -/
theorem neg_definite_log {τ : ℝ → ℝ} (hmeas : Measurable τ) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hsupp : ∀ x, x ∉ Icc 0 R → τ x = 0) (hbd : ∀ x, |τ x| ≤ B) (hzero : ∫ x, τ x = 0) :
    ∫ x, (∫ y, log |x - y| * τ y) * τ x ≤ 0 := by
  have hτ_int : Integrable τ := by
    have h1 : Integrable (fun x : ℝ => (Icc 0 R).indicator (fun _ => B) x) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine h1.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · simp only [indicator_of_mem hx, Real.norm_eq_abs]; exact hbd x
    · simp only [indicator_of_notMem hx, hsupp x hx, norm_zero, le_rfl]
  have hτ_abs_int : Integrable (fun x => |τ x|) := hτ_int.abs
  -- Step 1: For every `0 < ε ≤ M`, `∫ x, (∫ y, frullaniK ε M (x - y) * τ y) * τ x ≤ 0`.
  have hK_nonpos : ∀ ε M : ℝ, 0 < ε → ε ≤ M →
      ∫ x, (∫ y, frullaniK ε M (x - y) * τ y) * τ x ≤ 0 := by
    intro ε M hε hM
    -- Express `frullaniK ε M u` as a set integral over `Ioc ε M`
    have hK_eq : ∀ u : ℝ, frullaniK ε M u =
        (1 / 2) * ∫ t in Ioc ε M, (exp (-t) - exp (-t * u ^ 2)) / t := fun u => by
      unfold frullaniK; rw [intervalIntegral.integral_of_le hM]
    -- Bound on integrand `(exp (-t) - exp (-t u²)) / t` for `t ∈ Ioc ε M`: `≤ 2 / ε`
    have hkern_bd : ∀ t ∈ Ioc ε M, ∀ u : ℝ, |(exp (-t) - exp (-t * u ^ 2)) / t| ≤ 2 / ε := by
      intro t ht u
      have htpos : 0 < t := lt_trans hε ht.1
      rw [abs_div, abs_of_pos htpos]
      have hnum : |exp (-t) - exp (-t * u ^ 2)| ≤ 2 := by
        have h1 : |exp (-t)| ≤ 1 := by rw [abs_of_pos (exp_pos _), exp_le_one_iff]; linarith
        have h2 : |exp (-t * u ^ 2)| ≤ 1 := by
          rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg u]
        linarith [abs_sub (exp (-t)) (exp (-t * u ^ 2))]
      exact (div_le_div_of_nonneg_right hnum htpos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hε ht.1.le)
    have hinner : ∀ x : ℝ, ∫ y, frullaniK ε M (x - y) * τ y =
        (1 / 2) * ∫ t in Ioc ε M, t⁻¹ * (exp (-t) * (∫ y, τ y) -
          ∫ y, exp (-t * (x - y) ^ 2) * τ y) := by
      intro x
      have hrew : (fun y => frullaniK ε M (x - y) * τ y) =
          fun y => (1 / 2) * ∫ t, (Ioc ε M).indicator
            (fun t => ((exp (-t) - exp (-t * (x - y) ^ 2)) / t) * τ y) t := by
        funext y
        rw [hK_eq, mul_assoc, ← MeasureTheory.integral_mul_const,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
      rw [hrew, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      have hfub : Integrable (Function.uncurry fun y t : ℝ =>
          (Ioc ε M).indicator (fun t => ((exp (-t) - exp (-t * (x - y) ^ 2)) / t) * τ y) t)
          (volume.prod volume) := by
        have hdom : Integrable (fun p : ℝ × ℝ => |τ p.1| * (Ioc ε M).indicator (fun _ => 2 / ε) p.2)
            (volume.prod volume) :=
          hτ_abs_int.mul_prod ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc)
        have hmeas2 : Measurable (Function.uncurry fun y t : ℝ =>
            (Ioc ε M).indicator (fun t => ((exp (-t) - exp (-t * (x - y) ^ 2)) / t) * τ y) t) := by
          have h1 : (Function.uncurry fun y t : ℝ =>
              (Ioc ε M).indicator (fun t => ((exp (-t) - exp (-t * (x - y) ^ 2)) / t) * τ y) t) =
              (Set.univ ×ˢ Ioc ε M).indicator (fun p : ℝ × ℝ =>
                ((exp (-p.2) - exp (-p.2 * (x - p.1) ^ 2)) / p.2) * τ p.1) := by
            ext ⟨y, t⟩
            by_cases ht : t ∈ Ioc ε M <;> simp [Function.uncurry, ht]
          rw [h1]
          exact ((((Real.continuous_exp.comp continuous_snd.neg).measurable.sub
            (Real.continuous_exp.comp (continuous_snd.neg.mul ((continuous_const.sub continuous_fst).pow 2))).measurable).div
            measurable_snd).mul (hmeas.comp measurable_fst)).indicator
            (MeasurableSet.univ.prod measurableSet_Ioc)
        refine hdom.mono' hmeas2.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        dsimp only [Function.uncurry]
        by_cases hp : p.2 ∈ Ioc ε M
        · rw [indicator_of_mem hp, indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
          have := mul_le_mul_of_nonneg_right (hkern_bd p.2 hp (x - p.1)) (abs_nonneg (τ p.1))
          linarith
        · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero, mul_zero]
      rw [integral_integral_swap hfub]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Ioc ε M
      · simp_rw [indicator_of_mem ht]
        have h1 : (fun y => ((exp (-t) - exp (-t * (x - y) ^ 2)) / t) * τ y) =
            fun y => t⁻¹ * (exp (-t) * τ y - exp (-t * (x - y) ^ 2) * τ y) := by
          funext y; ring
        have hint_g : Integrable (fun y => exp (-t * (x - y) ^ 2) * τ y) := by
          refine hτ_abs_int.mono'
            ((Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).measurable.mul hmeas).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          rw [exp_le_one_iff]; nlinarith [lt_trans hε ht.1, sq_nonneg (x - y)]
        rw [h1, MeasureTheory.integral_const_mul, integral_sub (hτ_int.const_mul _) hint_g,
          MeasureTheory.integral_const_mul]
      · simp_rw [indicator_of_notMem ht, integral_zero]
    simp_rw [hinner, hzero, mul_zero, zero_sub]
    have hrew2 : (fun x => ((1 / 2) * ∫ t in Ioc ε M,
          t⁻¹ * -(∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) =
        fun x => -(1 / 2) * ∫ t, (Ioc ε M).indicator
          (fun t => (t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) t := by
      funext x
      have : (fun t => t⁻¹ * -(∫ y, exp (-t * (x - y) ^ 2) * τ y)) =
          fun t => -(t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) := by funext t; ring
      rw [this, MeasureTheory.integral_neg]
      rw [show (1 / 2 * -∫ t in Ioc ε M, t⁻¹ * ∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x =
          -(1 / 2) * ((∫ t in Ioc ε M, t⁻¹ * ∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x) by ring,
        ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hrew2, MeasureTheory.integral_const_mul]
    have hfub2 : Integrable (Function.uncurry fun x t : ℝ =>
        (Ioc ε M).indicator (fun t => (t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) t)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          ((∫ y, |τ y|) * |τ p.1|) * (Ioc ε M).indicator (fun _ => ε⁻¹) p.2)
          (volume.prod volume) :=
        (hτ_abs_int.const_mul _).mul_prod
          ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc)
      have hmeas_in : Measurable (fun p : ℝ × ℝ => ∫ y, exp (-p.2 * (p.1 - y) ^ 2) * τ y) := by
        have h1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) =>
            exp (-p.2 * (p.1 - y) ^ 2) * τ y) := by
          unfold Function.uncurry
          exact (Real.continuous_exp.comp
            ((continuous_snd.comp continuous_fst).neg.mul
              (((continuous_fst.comp continuous_fst).sub continuous_snd).pow 2))).measurable.mul
            (hmeas.comp measurable_snd)
        exact h1.stronglyMeasurable.integral_prod_right.measurable
      have hmeas2 : Measurable (Function.uncurry fun x t : ℝ =>
          (Ioc ε M).indicator (fun t => (t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) t) := by
        have h1 : (Function.uncurry fun x t : ℝ =>
            (Ioc ε M).indicator (fun t => (t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) t) =
            (Set.univ ×ˢ Ioc ε M).indicator (fun p : ℝ × ℝ =>
              (p.2⁻¹ * (∫ y, exp (-p.2 * (p.1 - y) ^ 2) * τ y)) * τ p.1) := by
          ext ⟨x, t⟩
          by_cases ht : t ∈ Ioc ε M <;> simp [Function.uncurry, ht]
        rw [h1]
        exact ((measurable_snd.inv.mul hmeas_in).mul (hmeas.comp measurable_fst)).indicator
          (MeasurableSet.univ.prod measurableSet_Ioc)
      refine hdom.mono' hmeas2.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      by_cases hp : p.2 ∈ Ioc ε M
      · rw [indicator_of_mem hp, indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        have htpos : 0 < p.2 := lt_trans hε hp.1
        have hbd_in : |∫ y, exp (-p.2 * (p.1 - y) ^ 2) * τ y| ≤ ∫ y, |τ y| := by
          calc |∫ y, exp (-p.2 * (p.1 - y) ^ 2) * τ y|
              ≤ ∫ y, |exp (-p.2 * (p.1 - y) ^ 2) * τ y| := by
                have h := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
                  (fun y => exp (-p.2 * (p.1 - y) ^ 2) * τ y)
                simp only [Real.norm_eq_abs] at h
                exact h
            _ ≤ ∫ y, |τ y| := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hτ_abs_int
                  (Eventually.of_forall fun y => ?_)
                dsimp only
                rw [abs_mul, abs_of_pos (exp_pos _)]
                refine mul_le_of_le_one_left (abs_nonneg _) ?_
                rw [exp_le_one_iff]; nlinarith [sq_nonneg (p.1 - y)]
        have hinv : |p.2⁻¹| ≤ ε⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr htpos)]; exact inv_anti₀ hε hp.1.le
        have h1 := mul_le_mul hinv hbd_in (abs_nonneg _) (inv_pos.mpr hε).le
        have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (τ p.1))
        rw [abs_mul]
        linarith
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero, mul_zero]
    rw [integral_integral_swap hfub2]
    refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) ?_
    refine integral_nonneg fun t => ?_
    dsimp only
    by_cases ht : t ∈ Ioc ε M
    · simp_rw [indicator_of_mem ht]
      have htpos : 0 < t := lt_trans hε ht.1
      have hpull : (fun x => (t⁻¹ * (∫ y, exp (-t * (x - y) ^ 2) * τ y)) * τ x) =
          fun x => t⁻¹ * ((∫ y, exp (-t * (x - y) ^ 2) * τ y) * τ x) := by funext x; ring
      rw [hpull, MeasureTheory.integral_const_mul]
      exact mul_nonneg (inv_nonneg.mpr htpos.le) (gaussian_kernel_nonneg htpos hR hB hmeas hsupp hbd)
    · simp only [indicator_of_notMem ht]; rw [MeasureTheory.integral_zero]
      exact le_rfl
  -- Step 2: Take `ε_n = 1/(n+1)`, `M_n = n+1` and apply 1D dominated convergence twice.
  let Kn : ℕ → ℝ → ℝ := fun n u => frullaniK (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) u
  have hKn_le : ∀ n : ℕ, ∀ u : ℝ, u ≠ 0 → |Kn n u| ≤ |log (|u|)| := fun n u hu => by
    refine abs_frullaniK_le (by positivity) ?_ hu
    rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hKn_cont : ∀ n : ℕ, Continuous (Kn n) := by
    intro n
    have hM : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrew_int : Kn n = fun u : ℝ => (1 / 2) * ∫ t in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
          (exp (-t) - exp (-t * u ^ 2)) / t := by
      funext u; unfold Kn frullaniK; rw [intervalIntegral.integral_of_le hM]
    rw [hrew_int]
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := fun _ : ℝ => 2 / (1 / ((n : ℝ) + 1))) ?_ ?_ ?_ ?_
    · intro u
      have h1 : ContinuousOn (fun t : ℝ => (exp (-t) - exp (-t * u ^ 2)) / t)
          (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) :=
        ((Real.continuous_exp.comp continuous_neg).continuousOn.sub
          (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn).div
          continuousOn_id fun t ht =>
            ne_of_gt (by linarith [ht.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      exact h1.aestronglyMeasurable measurableSet_Ioc
    · intro u
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have htpos : 0 < t := lt_trans hε ht.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
      have hnum : |exp (-t) - exp (-t * u ^ 2)| ≤ 2 := by
        have h1 : |exp (-t)| ≤ 1 := by rw [abs_of_pos (exp_pos _), exp_le_one_iff]; linarith
        have h2 : |exp (-t * u ^ 2)| ≤ 1 := by
          rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg u]
        linarith [abs_sub (exp (-t)) (exp (-t * u ^ 2))]
      exact (div_le_div_of_nonneg_right hnum htpos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hε ht.1.le)
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).div_const t)
  have hinner_lim : ∀ x ∈ Icc 0 R,
      Tendsto (fun n : ℕ => ∫ y, Kn n (x - y) * τ y) atTop (𝓝 (∫ y, log |x - y| * τ y)) := by
    intro x hx
    have hbound_int : Integrable (fun y => (Icc 0 R).indicator (fun y => |log (|x - y|)| * B) y) :=
      IntegrableOn.integrable_indicator ((integral_abs_log_sub_le hR hx).1.mul_const B) measurableSet_Icc
    have hae : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbound_int (fun n => ?_) ?_
    · exact (((hKn_cont n).comp (continuous_const.sub continuous_id)).measurable.mul hmeas).aestronglyMeasurable
    · filter_upwards [hae] with y hy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hyR : y ∈ Icc 0 R
      · rw [indicator_of_mem hyR]
        exact mul_le_mul (hKn_le n (x - y) hne) (hbd y) (abs_nonneg _) (abs_nonneg _)
      · rw [indicator_of_notMem hyR, hsupp y hyR, abs_zero, mul_zero]
    · filter_upwards [hae] with y hy
      exact (tendsto_frullaniK (sub_ne_zero.mpr (Ne.symm hy))).mul_const (τ y)
  have houter_lim :
      Tendsto (fun n : ℕ => ∫ x, (∫ y, Kn n (x - y) * τ y) * τ x) atTop
        (𝓝 (∫ x, (∫ y, log |x - y| * τ y) * τ x)) := by
    let C : ℝ := (2 + 2 * R * max (log R) 0) * B
    have hC_nn : 0 ≤ C := mul_nonneg (by linarith [mul_nonneg hR.le (le_max_right (log R) 0)]) hB
    refine tendsto_integral_of_dominated_convergence (fun x => C * |τ x|) (fun n => ?_)
      (hτ_abs_int.const_mul C) (fun n => ?_) ?_
    · have hmeas_in : Measurable (fun x => ∫ y, Kn n (x - y) * τ y) := by
        have h1 : Measurable (Function.uncurry fun x y : ℝ => Kn n (x - y) * τ y) := by
          unfold Function.uncurry
          exact ((hKn_cont n).comp (continuous_fst.sub continuous_snd)).measurable.mul
            (hmeas.comp measurable_snd)
        exact h1.stronglyMeasurable.integral_prod_right.measurable
      exact (hmeas_in.mul hmeas).aestronglyMeasurable
    · filter_upwards with x
      by_cases hx : x ∈ Icc 0 R
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hdom_y : Integrable (fun y => (Icc 0 R).indicator (fun y => |log (|x - y|)| * B) y) :=
          IntegrableOn.integrable_indicator ((integral_abs_log_sub_le hR hx).1.mul_const B) measurableSet_Icc
        have hae : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
        calc |∫ y, Kn n (x - y) * τ y|
            ≤ ∫ y, |Kn n (x - y) * τ y| := by
              have h := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
                (fun y => Kn n (x - y) * τ y)
              simp only [Real.norm_eq_abs] at h
              exact h
          _ ≤ ∫ y, (Icc 0 R).indicator (fun y => |log (|x - y|)| * B) y := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_y ?_
              filter_upwards [hae] with y hy
              rw [abs_mul]
              by_cases hyR : y ∈ Icc 0 R
              · rw [indicator_of_mem hyR]
                exact mul_le_mul (hKn_le n (x - y) (sub_ne_zero.mpr (Ne.symm hy))) (hbd y)
                  (abs_nonneg _) (abs_nonneg _)
              · rw [indicator_of_notMem hyR, hsupp y hyR, abs_zero, mul_zero]
          _ = (∫ y in Icc 0 R, |log (|x - y|)|) * B := by
              rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_mul_const]
          _ ≤ C := mul_le_mul_of_nonneg_right (integral_abs_log_sub_le hR hx).2 hB
      · rw [hsupp x hx, mul_zero, norm_zero, abs_zero, mul_zero]
    · filter_upwards with x
      by_cases hx : x ∈ Icc 0 R
      · exact (hinner_lim x hx).mul_const (τ x)
      · simp [hsupp x hx]
  refine le_of_tendsto houter_lim (Eventually.of_forall fun n => ?_)
  exact hK_nonpos _ _ (by positivity) (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-! ## 3. Smeared energy comparison `log d - Φ(d) ≤ 1/d²` -/

/-- Exact double integral `Φ(r) = ∫_{-1/2}^{1/2} ∫_{-1/2}^{1/2} log |r + u - v| dv du`. -/
noncomputable def smearPhi (r : ℝ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log |r + u - v|

lemma smearPhi_eq (r : ℝ) : smearPhi r = Gq (r + 1) - 2 * Gq r + Gq (r - 1) := by
  unfold smearPhi
  have h1 : (fun u => ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log |r + u - v|) =
      fun u => Fq ((1 / 2 - r) - u) - Fq ((-1 / 2 - r) - u) := by
    funext u
    rw [integral_log_abs_sub]
    congr 1 <;> congr 1 <;> ring
  have hci1 : IntervalIntegrable (fun u : ℝ => Fq (1 / 2 - r - u)) volume (-1 / 2) (1 / 2) :=
    (continuous_Fq.comp (by fun_prop : Continuous fun u : ℝ => 1 / 2 - r - u)).intervalIntegrable _ _
  have hci2 : IntervalIntegrable (fun u : ℝ => Fq (-1 / 2 - r - u)) volume (-1 / 2) (1 / 2) :=
    (continuous_Fq.comp (by fun_prop : Continuous fun u : ℝ => -1 / 2 - r - u)).intervalIntegrable _ _
  rw [h1, intervalIntegral.integral_sub hci1 hci2, integral_Fq_sub, integral_Fq_sub]
  have e1 : 1 / 2 - r - (-1 / 2) = -(r - 1) := by ring
  have e2 : 1 / 2 - r - 1 / 2 = -r := by ring
  have e3 : -1 / 2 - r - (-1 / 2) = -r := by ring
  have e4 : -1 / 2 - r - 1 / 2 = -(r + 1) := by ring
  rw [e1, e2, e3, e4, Gq_neg, Gq_neg, Gq_neg]
  ring

lemma smearPhi_zero : smearPhi 0 = -3 / 2 := by
  rw [smearPhi_eq, zero_add, zero_sub, Gq_neg]
  unfold Gq
  simp only [log_one, log_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
    one_pow]
  ring

lemma smearPhi_neg (r : ℝ) : smearPhi (-r) = smearPhi r := by
  rw [smearPhi_eq, smearPhi_eq, show -r + 1 = -(r - 1) by ring, show -r - 1 = -(r + 1) by ring,
    Gq_neg, Gq_neg, Gq_neg]
  ring

lemma log_sub_smearPhi_le {d : ℕ} (hd : 1 ≤ d) :
    log (d : ℝ) - smearPhi (d : ℝ) ≤ 1 / ((d : ℝ) ^ 2) := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [smearPhi_eq]
    unfold Gq
    simp only [Nat.cast_one, one_add_one_eq_two, sub_self, log_one, log_zero, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, one_pow]
    have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hsym : smearPhi (d : ℝ) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v))) / 2 := by
      have hneg : smearPhi (d : ℝ) =
          ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            log ((d : ℝ) - (u - v)) := by
        unfold smearPhi
        have houter := intervalIntegral.integral_comp_neg
          (fun u => ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log |(d : ℝ) + u - v|)
          (a := -1 / 2) (b := 1 / 2)
        have hhalf : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
        have hnhalf : -(1 / 2 : ℝ) = -1 / 2 := by ring
        rw [hhalf, hnhalf] at houter
        rw [← houter]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hu
        have hinner := intervalIntegral.integral_comp_neg
          (fun v => log |(d : ℝ) - u - v|) (a := -1 / 2) (b := 1 / 2)
        rw [hhalf, hnhalf] at hinner
        have heq : (fun v => log |(d : ℝ) + -u - v|) = fun v => log |(d : ℝ) - u - v| := by
          funext v; simp only [sub_eq_add_neg]
        rw [heq, ← hinner]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hv
        rw [show (d : ℝ) - u - -v = (d : ℝ) - (u - v) by ring,
          abs_of_pos (by linarith [hu.1, hu.2, hv.1, hv.2])]
      have hpos : smearPhi (d : ℝ) =
          ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            log ((d : ℝ) + (u - v)) := by
        unfold smearPhi
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hu
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hv
        rw [show (d : ℝ) + u - v = (d : ℝ) + (u - v) by ring,
          abs_of_pos (by linarith [hu.1, hu.2, hv.1, hv.2])]
      have hcont_p : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ContinuousOn (fun v : ℝ => log ((d : ℝ) + (u - v))) (Icc (-1 / 2) (1 / 2)) := fun u hu =>
        ContinuousOn.log (by fun_prop) fun v hv => by linarith [hu.1, hu.2, hv.1, hv.2]
      have hcont_m : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ContinuousOn (fun v : ℝ => log ((d : ℝ) - (u - v))) (Icc (-1 / 2) (1 / 2)) := fun u hu =>
        ContinuousOn.log (by fun_prop) fun v hv => by linarith [hu.1, hu.2, hv.1, hv.2]
      have hcont_out_p : ContinuousOn (fun u => ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log ((d : ℝ) + (u - v)))
          (Icc (-1 / 2) (1 / 2)) := by
        have : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            (∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log ((d : ℝ) + (u - v))) =
              Fq (1 / 2 - ((d : ℝ) + u)) - Fq (-1 / 2 - ((d : ℝ) + u)) := by
          intro u hu
          rw [← integral_log_abs_sub]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hv
          rw [show (d : ℝ) + (u - v) = (d : ℝ) + u - v by ring,
            abs_of_pos (by linarith [hu.1, hu.2, hv.1, hv.2])]
        exact ContinuousOn.congr (((continuous_Fq.comp (by fun_prop : Continuous fun u => 1 / 2 - ((d : ℝ) + u))).sub
          (continuous_Fq.comp (by fun_prop : Continuous fun u => -1 / 2 - ((d : ℝ) + u)))).continuousOn) this
      have hcont_out_m : ContinuousOn (fun u => ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log ((d : ℝ) - (u - v)))
          (Icc (-1 / 2) (1 / 2)) := by
        have : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            (∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), log ((d : ℝ) - (u - v))) =
              Fq (1 / 2 - (u - (d : ℝ))) - Fq (-1 / 2 - (u - (d : ℝ))) := by
          intro u hu
          rw [← integral_log_abs_sub]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hv
          rw [show (d : ℝ) - (u - v) = -(u - (d : ℝ) - v) by ring,
            ← abs_of_neg (by linarith [hu.1, hu.2, hv.1, hv.2])]
        exact ContinuousOn.congr (((continuous_Fq.comp (by fun_prop : Continuous fun u => 1 / 2 - (u - (d : ℝ)))).sub
          (continuous_Fq.comp (by fun_prop : Continuous fun u => -1 / 2 - (u - (d : ℝ))))).continuousOn) this
      have havg : smearPhi (d : ℝ) = (smearPhi (d : ℝ) + smearPhi (d : ℝ)) / 2 := by ring
      rw [havg]
      nth_rw 1 [hpos]
      rw [hneg]
      rw [← intervalIntegral.integral_add
        (hcont_out_p.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
        (hcont_out_m.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable,
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [← intervalIntegral.integral_add
        ((hcont_p u hu).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
        ((hcont_m u hu).mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable,
        ← intervalIntegral.integral_div]
    -- Pointwise lower bound: `log d - 1/d² ≤ (log(d + u - v) + log(d - u + v)) / 2`
    have hpt : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        log (d : ℝ) - 1 / ((d : ℝ) ^ 2) ≤
          (log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v))) / 2 := by
      intro u hu v hv
      have h1 : 0 < (d : ℝ) + (u - v) := by linarith [hu.1, hu.2, hv.1, hv.2]
      have h2 : 0 < (d : ℝ) - (u - v) := by linarith [hu.1, hu.2, hv.1, hv.2]
      have huv : (u - v) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hmul : ((d : ℝ) + (u - v)) * ((d : ℝ) - (u - v)) =
          (d : ℝ) ^ 2 * (1 - (u - v) ^ 2 / (d : ℝ) ^ 2) := by
        field_simp [(show (0 : ℝ) < d by linarith).ne']; ring
      have hpos_r : 0 < 1 - (u - v) ^ 2 / (d : ℝ) ^ 2 := by
        have : (u - v) ^ 2 / (d : ℝ) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hlog_prod : log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v)) =
          2 * log (d : ℝ) + log (1 - (u - v) ^ 2 / (d : ℝ) ^ 2) := by
        rw [← log_mul h1.ne' h2.ne', hmul, log_mul (by positivity) hpos_r.ne', log_pow]
        push_cast; ring
      have hlog_neg : -log (1 - (u - v) ^ 2 / (d : ℝ) ^ 2) ≤ 2 / ((d : ℝ) ^ 2) := by
        rw [← log_inv]
        have hinv := log_le_sub_one_of_pos (inv_pos.mpr hpos_r)
        have hq : (u - v) ^ 2 / (d : ℝ) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hle1 : (1 - (u - v) ^ 2 / (d : ℝ) ^ 2)⁻¹ - 1 ≤
            (4 / 3) * ((u - v) ^ 2 / (d : ℝ) ^ 2) := by
          set q := (u - v) ^ 2 / (d : ℝ) ^ 2
          have hq1 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [hpos_r.ne']; ring
          rw [hq1, div_le_iff₀ hpos_r]
          nlinarith [div_nonneg (sq_nonneg (u - v)) (sq_nonneg (d : ℝ))]
        have hle2 : (4 / 3) * ((u - v) ^ 2 / (d : ℝ) ^ 2) ≤ 2 / ((d : ℝ) ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith
      have h2d : 2 / (d : ℝ) ^ 2 = 2 * (1 / (d : ℝ) ^ 2) := by ring
      linarith [hlog_prod, hlog_neg, h2d]
    have hconst_le : log (d : ℝ) - 1 / ((d : ℝ) ^ 2) ≤ smearPhi (d : ℝ) := by
      rw [hsym]
      have hconst_out : log (d : ℝ) - 1 / ((d : ℝ) ^ 2) =
          ∫ _u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (log (d : ℝ) - 1 / ((d : ℝ) ^ 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst_out]
      refine intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
        ?_ fun u hu => ?_
      · have hcont : ContinuousOn (fun u => ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v))) / 2) (uIcc (-1 / 2) (1 / 2)) := by
          rw [Set.uIcc_of_le (by norm_num)]
          have heq : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
              (∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v))) / 2) =
              ((Fq (1 / 2 - ((d : ℝ) + u)) - Fq (-1 / 2 - ((d : ℝ) + u))) +
               (Fq (1 / 2 - (u - (d : ℝ))) - Fq (-1 / 2 - (u - (d : ℝ))))) / 2 := by
            intro u hu
            have hcp : ContinuousOn (fun v => log ((d : ℝ) + (u - v))) (uIcc (-1 / 2) (1 / 2)) :=
              ContinuousOn.log (by fun_prop) fun v hv => by
                rw [Set.uIcc_of_le (by norm_num)] at hv; linarith [hu.1, hu.2, hv.1, hv.2]
            have hcm : ContinuousOn (fun v => log ((d : ℝ) - (u - v))) (uIcc (-1 / 2) (1 / 2)) :=
              ContinuousOn.log (by fun_prop) fun v hv => by
                rw [Set.uIcc_of_le (by norm_num)] at hv; linarith [hu.1, hu.2, hv.1, hv.2]
            rw [intervalIntegral.integral_div,
              intervalIntegral.integral_add hcp.intervalIntegrable hcm.intervalIntegrable]
            congr 1; congr 1
            · rw [← integral_log_abs_sub]
              refine intervalIntegral.integral_congr fun v hv => ?_
              rw [Set.uIcc_of_le (by norm_num)] at hv
              rw [show (d : ℝ) + (u - v) = (d : ℝ) + u - v by ring,
                abs_of_pos (by linarith [hu.1, hu.2, hv.1, hv.2])]
            · rw [← integral_log_abs_sub]
              refine intervalIntegral.integral_congr fun v hv => ?_
              rw [Set.uIcc_of_le (by norm_num)] at hv
              rw [show (d : ℝ) - (u - v) = -(u - (d : ℝ) - v) by ring,
                ← abs_of_neg (by linarith [hu.1, hu.2, hv.1, hv.2])]
          have hcf : Continuous fun u : ℝ =>
              ((Fq (1 / 2 - ((d : ℝ) + u)) - Fq (-1 / 2 - ((d : ℝ) + u))) +
               (Fq (1 / 2 - (u - (d : ℝ))) - Fq (-1 / 2 - (u - (d : ℝ))))) / 2 :=
            (((continuous_Fq.comp (by fun_prop)).sub (continuous_Fq.comp (by fun_prop))).add
             ((continuous_Fq.comp (by fun_prop)).sub (continuous_Fq.comp (by fun_prop)))).div_const 2
          exact ContinuousOn.congr hcf.continuousOn heq
        exact hcont.intervalIntegrable
      · have hconst_in : log (d : ℝ) - 1 / ((d : ℝ) ^ 2) =
            ∫ _v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (log (d : ℝ) - 1 / ((d : ℝ) ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst_in]
        have hcont_v : ContinuousOn (fun v =>
            (log ((d : ℝ) + (u - v)) + log ((d : ℝ) - (u - v))) / 2) (uIcc (-1 / 2) (1 / 2)) := by
          rw [Set.uIcc_of_le (by norm_num)]
          exact ((ContinuousOn.log (by fun_prop) fun v hv => by linarith [hu.1, hu.2, hv.1, hv.2]).add
            (ContinuousOn.log (by fun_prop) fun v hv => by linarith [hu.1, hu.2, hv.1, hv.2])).div_const 2
        exact intervalIntegral.integral_mono_on (by norm_num)
          (continuous_const.intervalIntegrable _ _) hcont_v.intervalIntegrable fun v hv => hpt u hu v hv
    linarith

lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      have h1 : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 - 1 / ((k : ℝ) + 1) := by
        intro k
        induction k with
        | zero => simp; norm_num
        | succ k ihk =>
          rw [show Finset.Icc 1 (k + 1 + 1) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor <;> intro h <;> omega,
            sum_insert (by simp)]
          have hstep : 1 / (((k + 2 : ℕ) : ℝ) ^ 2) ≤
              1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
            push_cast
            rw [div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          push_cast at hstep ⊢
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
          linarith
      have := h1 (N + 1)
      have hpos : (0 : ℝ) < 1 / (((N + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith

/-! ## 4. Smearing of a cap-2 configuration and the master `𝒟₂` bound -/

/-- Indicator density `ρFun` of a `StepDensity` `ρ`. -/
noncomputable def stepFun (ρ : StepDensity) (t : ℝ) : ℝ :=
  ∑ i ∈ range ρ.N, (Ico (ρ.x i) (ρ.x (i + 1))).indicator (fun _ => ρ.d i) t

/-- Smeared indicator density `σFun m n` of a tuple `n : Fin m → ℕ`. -/
noncomputable def smearFun (m : ℕ) (n : Fin m → ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)).indicator (fun _ => (1 : ℝ)) t

lemma measurable_stepFun (ρ : StepDensity) : Measurable (stepFun ρ) := by
  unfold stepFun
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ico

lemma measurable_smearFun (m : ℕ) (n : Fin m → ℕ) : Measurable (smearFun m n) := by
  unfold smearFun
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_Ico

lemma integral_stepFun_mul (ρ : StepDensity) (hρ : ρ.IsProb) {f : ℝ → ℝ}
    (hf : ∀ i < ρ.N, IntervalIntegrable f volume (ρ.x i) (ρ.x (i + 1))) :
    ∫ t, f t * stepFun ρ t = ∑ i ∈ range ρ.N, ρ.d i * ∫ t in ρ.x i..ρ.x (i + 1), f t := by
  have hrew : (fun t => f t * stepFun ρ t) =
      fun t => ∑ i ∈ range ρ.N, (Ico (ρ.x i) (ρ.x (i + 1))).indicator (fun t => ρ.d i * f t) t := by
    funext t
    unfold stepFun
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : t ∈ Ico (ρ.x i) (ρ.x (i + 1))
    · simp [indicator_of_mem ht, mul_comm]
    · simp [indicator_of_notMem ht]
  rw [hrew, MeasureTheory.integral_finsetSum]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.integral_const_mul,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hρ.2.1 i hi').le]
  · intro i hi
    have hi' := mem_range.mp hi
    have hint : IntegrableOn (fun t => ρ.d i * f t) (Ico (ρ.x i) (ρ.x (i + 1))) :=
      IntegrableOn.congr_set_ae
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (hρ.2.1 i hi').le).mp (hf i hi')).const_mul _)
        Ico_ae_eq_Ioc
    exact hint.integrable_indicator measurableSet_Ico

lemma integral_smearFun_mul {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) {f : ℝ → ℝ}
    (hf : ∀ j : Fin m, IntervalIntegrable f volume
      (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)) :
    ∫ t, f t * smearFun m n t =
      ∑ j : Fin m, ∫ t in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), f t := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : ∀ j : Fin m, ((n j : ℝ) - 1 / 2) / m ≤ ((n j : ℝ) + 1 / 2) / m := fun j =>
    div_le_div_of_nonneg_right (by linarith) hmR.le
  have hrew : (fun t => f t * smearFun m n t) =
      fun t => ∑ j : Fin m,
        (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)).indicator f t := by
    funext t
    unfold smearFun
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : t ∈ Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)
    · rw [indicator_of_mem ht, indicator_of_mem ht, mul_one]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  rw [hrew, MeasureTheory.integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle j)]
  · intro j _
    have hint : IntegrableOn f (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hle j)).mp (hf j)).congr_set_ae Ico_ae_eq_Ioc
    exact hint.integrable_indicator measurableSet_Ico

lemma smearFun_nonneg (m : ℕ) (n : Fin m → ℕ) (t : ℝ) : 0 ≤ smearFun m n t := by
  unfold smearFun
  exact sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) t

lemma smearFun_le_two {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ)
    (hcap2 : ∀ a : ℕ, (univ.filter fun j : Fin m => n j = a).card ≤ 2) (t : ℝ) :
    smearFun m n t ≤ 2 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold smearFun
  by_cases hex : ∃ j₀ : Fin m, t ∈ Ico (((n j₀ : ℝ) - 1 / 2) / m) (((n j₀ : ℝ) + 1 / 2) / m)
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsub : ∀ j : Fin m,
        (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)).indicator (fun _ => (1 : ℝ)) t ≤
          if n j = n j₀ then 1 else 0 := by
      intro j
      by_cases hj : t ∈ Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)
      · have h1 : (n j : ℝ) - 1 / 2 ≤ t * m := (div_le_iff₀ hmR).mp hj.1
        have h2 : t * m < (n j : ℝ) + 1 / 2 := (lt_div_iff₀ hmR).mp hj.2
        have h3 : (n j₀ : ℝ) - 1 / 2 ≤ t * m := (div_le_iff₀ hmR).mp hj₀.1
        have h4 : t * m < (n j₀ : ℝ) + 1 / 2 := (lt_div_iff₀ hmR).mp hj₀.2
        have heqZ : (n j : ℤ) = (n j₀ : ℤ) := by
          have hlt1 : ((n j : ℤ) : ℝ) < ((n j₀ : ℤ) : ℝ) + 1 := by push_cast; linarith
          have hlt2 : ((n j₀ : ℤ) : ℝ) < ((n j : ℤ) : ℝ) + 1 := by push_cast; linarith
          have hi1 : (n j : ℤ) < (n j₀ : ℤ) + 1 := by exact_mod_cast hlt1
          have hi2 : (n j₀ : ℤ) < (n j : ℤ) + 1 := by exact_mod_cast hlt2
          omega
        have heq : n j = n j₀ := Int.ofNat.inj heqZ
        rw [indicator_of_mem hj, if_pos heq]
      · rw [indicator_of_notMem hj]; split_ifs <;> norm_num
    calc ∑ j : Fin m, (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)).indicator (fun _ => (1 : ℝ)) t
        ≤ ∑ j : Fin m, (if n j = n j₀ then (1 : ℝ) else 0) := sum_le_sum fun j _ => hsub j
      _ = ((univ.filter fun j : Fin m => n j = n j₀).card : ℝ) := by
          rw [sum_boole]
      _ ≤ 2 := by exact_mod_cast hcap2 (n j₀)
  · push Not at hex
    have h0 : ∑ j : Fin m,
        (Ico (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m)).indicator (fun _ => (1 : ℝ)) t = 0 :=
      sum_eq_zero fun j _ => indicator_of_notMem (hex j) _
    linarith

set_option maxHeartbeats 400000 in
private lemma discrete_energy_le_smearSum {m : ℕ} (hm : 0 < m)
    (n : Fin m → ℕ) (hcap2 : ∀ a : ℕ, (univ.filter fun j : Fin m => n j = a).card ≤ 2) :
    (1 / ((m : ℝ) ^ 2)) *
      ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        log (|(n j' : ℝ) - (n j : ℝ)| / m) ≤
    (1 / 2) * ((1 / ((m : ℝ) ^ 2)) *
      ∑ j : Fin m, ∑ k : Fin m, (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m)) +
      (log m + 11 / 2) / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let nMax : ℕ := ((Finset.univ : Finset (Fin m)).image n).sup id
  have hsplit : ∑ j : Fin m, ∑ k : Fin m, (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) =
      (∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => n k = n j), (-3 / 2 - log m)) +
      2 * ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m) := by
    have h1 : ∀ j : Fin m, ∑ k : Fin m, (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) =
        (∑ k ∈ univ.filter (fun k : Fin m => n k = n j), (-3 / 2 - log m)) +
        ∑ k ∈ univ.filter (fun k : Fin m => n k ≠ n j), (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) := by
      intro j
      rw [← sum_filter_add_sum_filter_not univ (fun k : Fin m => n k = n j)]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2, sub_self, smearPhi_zero]
    simp_rw [h1, sum_add_distrib]
    congr 1
    have hne_split : ∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => n k ≠ n j),
          (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) =
        (∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => j < k ∧ n j ≠ n k),
            (smearPhi ((n k : ℝ) - (n j : ℝ)) - log m)) +
        (∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => k < j ∧ n j ≠ n k),
            (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hun : univ.filter (fun k : Fin m => n k ≠ n j) =
          univ.filter (fun k : Fin m => j < k ∧ n j ≠ n k) ∪
          univ.filter (fun k : Fin m => k < j ∧ n j ≠ n k) := by
        ext k
        simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hne
          have hjk : j ≠ k := fun h => hne (by rw [h])
          rcases lt_or_gt_of_ne hjk with h | h
          · exact Or.inl ⟨h, hne.symm⟩
          · exact Or.inr ⟨h, hne.symm⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h.symm
      have hdisj : Disjoint (univ.filter fun k : Fin m => j < k ∧ n j ≠ n k)
          (univ.filter fun k : Fin m => k < j ∧ n j ≠ n k) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; exact lt_asymm h1.1 h2.1
      rw [hun, sum_union hdisj]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [show (n j : ℝ) - (n k : ℝ) = -((n k : ℝ) - (n j : ℝ)) by ring, smearPhi_neg]
    have hswap : ∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => k < j ∧ n j ≠ n k),
          (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) =
        ∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => j < k ∧ n j ≠ n k),
          (smearPhi ((n k : ℝ) - (n j : ℝ)) - log m) := by
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      by_cases h : j < k ∧ n j ≠ n k
      · rw [if_pos ⟨h.1, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩), if_neg h]
    rw [hne_split, hswap]; ring
  have hdiag : -(∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => n k = n j), (-3 / 2 - log m)) ≤
      2 * (m : ℝ) * (log m + 3 / 2) := by
    have hlog_nn : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
    calc -(∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => n k = n j), (-3 / 2 - log m))
        = ∑ j : Fin m, ((univ.filter fun k : Fin m => n k = n j).card : ℝ) * (log m + 3 / 2) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ _j : Fin m, 2 * (log m + 3 / 2) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast hcap2 (n j)
      _ = 2 * (m : ℝ) * (log m + 3 / 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hoff : ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        (log (|(n j' : ℝ) - (n j : ℝ)| / m) - (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m)) ≤
      4 * (m : ℝ) := by
    have hpair_le : ∀ j j' : Fin m, n j ≠ n j' →
        log (|(n j' : ℝ) - (n j : ℝ)| / m) - (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m) ≤
          1 / (((n j' : ℝ) - (n j : ℝ)) ^ 2) := by
      intro j j' hne
      let d : ℕ := if n j ≤ n j' then n j' - n j else n j - n j'
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have habs : |(n j' : ℝ) - (n j : ℝ)| = (d : ℝ) := by
        dsimp [d]
        split_ifs with hle
        · have hsub : (0 : ℝ) ≤ (n j' : ℝ) - (n j : ℝ) := by
            have : (n j : ℝ) ≤ (n j' : ℝ) := by exact_mod_cast hle
            linarith
          rw [abs_of_nonneg hsub, Nat.cast_sub hle]
        · have hlt : n j' ≤ n j := by omega
          have hsub : (n j' : ℝ) - (n j : ℝ) ≤ 0 := by
            have : (n j' : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hlt
            linarith
          rw [abs_of_nonpos hsub, Nat.cast_sub hlt]; ring
      have hphi : smearPhi ((n j' : ℝ) - (n j : ℝ)) = smearPhi (d : ℝ) := by
        dsimp [d]
        split_ifs with hle
        · rw [Nat.cast_sub hle]
        · have hlt : n j' ≤ n j := by omega
          rw [Nat.cast_sub hlt, ← smearPhi_neg]; congr 1; ring
      have hsq : ((n j' : ℝ) - (n j : ℝ)) ^ 2 = (d : ℝ) ^ 2 := by
        rw [← sq_abs, habs]
      rw [habs, hphi, hsq, log_div (by exact_mod_cast (show d ≠ 0 by omega)) hmR.ne']
      linarith [log_sub_smearPhi_le hd1]
    have hsym_off : ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) ≤ 4 * (m : ℝ) := by
      have hdouble : 2 * ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) =
          ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
            (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) := by
        have h1 : ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
              (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) =
            (∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
                (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2)) +
            (∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j' < j ∧ n j ≠ n j'),
                (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          have hun : univ.filter (fun j' : Fin m => n j' ≠ n j) =
              univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j') ∪
              univ.filter (fun j' : Fin m => j' < j ∧ n j ≠ n j') := by
            ext j'
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · intro hne
              have hne' : j ≠ j' := fun h => hne (by rw [h])
              rcases lt_or_gt_of_ne hne' with h | h
              · exact Or.inl ⟨h, hne.symm⟩
              · exact Or.inr ⟨h, hne.symm⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h.symm
          have hdisj : Disjoint (univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j')
              (univ.filter fun j' : Fin m => j' < j ∧ n j ≠ n j') := by
            rw [Finset.disjoint_filter]; intro j' _ h1 h2; exact lt_asymm h1.1 h2.1
          rw [hun, sum_union hdisj]
        have h2 : ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j' < j ∧ n j ≠ n j'),
              (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) =
            ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
              (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) := by
          simp_rw [sum_filter]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
          by_cases h : j < j' ∧ n j ≠ n j'
          · rw [if_pos ⟨h.1, h.2.symm⟩, if_pos h]; congr 1; ring
          · rw [if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩), if_neg h]
        rw [h1, h2]; ring
      have hfull : ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
            (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) ≤ 8 * (m : ℝ) := by
        have hrow_all : ∀ j : Fin m,
            ∑ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
              (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) ≤ 8 := by
          intro j
          let distNat : Fin m → ℕ := fun j' => if n j ≤ n j' then n j' - n j else n j - n j'
          have hdist_mem : ∀ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
              distNat j' ∈ Finset.Icc 1 (nMax + 1) := by
            intro j' hj'
            have hne : n j' ≠ n j := (mem_filter.mp hj').2
            have hjM : n j ≤ nMax := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            have hj'M : n j' ≤ nMax := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩)
            rw [Finset.mem_Icc]; dsimp [distNat]; split_ifs <;> omega
          have hfiber_card : ∀ d ∈ Finset.Icc 1 (nMax + 1),
              ((univ.filter (fun j' : Fin m => n j' ≠ n j)).filter fun j' => distNat j' = d).card ≤ 4 := by
            intro d _
            have hsub_u : ((univ.filter (fun j' : Fin m => n j' ≠ n j)).filter fun j' => distNat j' = d) ⊆
                (univ.filter fun j' : Fin m => n j' = n j + d) ∪
                (univ.filter fun j' : Fin m => n j' = n j - d) := by
              intro j' hj'
              simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj' ⊢
              dsimp [distNat] at hj'
              split_ifs at hj' with hle
              · left; omega
              · right; omega
            calc ((univ.filter (fun j' : Fin m => n j' ≠ n j)).filter fun j' => distNat j' = d).card
                ≤ ((univ.filter fun j' : Fin m => n j' = n j + d) ∪
                    (univ.filter fun j' : Fin m => n j' = n j - d)).card := Finset.card_le_card hsub_u
              _ ≤ (univ.filter fun j' : Fin m => n j' = n j + d).card +
                    (univ.filter fun j' : Fin m => n j' = n j - d).card := Finset.card_union_le _ _
              _ ≤ 2 + 2 := Nat.add_le_add (hcap2 (n j + d)) (hcap2 (n j - d))
              _ = 4 := by norm_num
          rw [← Finset.sum_fiberwise_of_maps_to hdist_mem]
          calc ∑ d ∈ Finset.Icc 1 (nMax + 1),
                ∑ j' ∈ (univ.filter (fun j' : Fin m => n j' ≠ n j)).filter (fun j' => distNat j' = d),
                  (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2)
              ≤ ∑ d ∈ Finset.Icc 1 (nMax + 1), 4 * ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
                refine sum_le_sum fun d hd => ?_
                have hterm_eq : ∀ j' ∈ (univ.filter (fun j' : Fin m => n j' ≠ n j)).filter (fun j' => distNat j' = d),
                    (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) = (1 : ℝ) / ((d : ℝ) ^ 2) := by
                  intro j' hj'
                  have hdeq : distNat j' = d := (mem_filter.mp hj').2
                  congr 1; dsimp [distNat] at hdeq
                  split_ifs at hdeq with hle
                  · rw [← hdeq, Nat.cast_sub hle]
                  · have hlt : n j' ≤ n j := by omega
                    rw [← hdeq, Nat.cast_sub hlt]; ring
                rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card d hd) (by positivity)
            _ = 4 * ∑ d ∈ Finset.Icc 1 (nMax + 1), (1 : ℝ) / ((d : ℝ) ^ 2) := (mul_sum _ _ _).symm
            _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (nMax + 1)) (by norm_num)
            _ = 8 := by norm_num
        calc ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => n j' ≠ n j),
              (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2)
            ≤ ∑ _j : Fin m, (8 : ℝ) := sum_le_sum fun j _ => hrow_all j
          _ = 8 * (m : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    calc ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          (log (|(n j' : ℝ) - (n j : ℝ)| / m) - (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m))
        ≤ ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            (1 : ℝ) / (((n j' : ℝ) - (n j : ℝ)) ^ 2) :=
          sum_le_sum fun j _ => sum_le_sum fun j' hj' => hpair_le j j' (mem_filter.mp hj').2.2
      _ ≤ 4 * (m : ℝ) := hsym_off
  have hdiff_sum :
      (∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        log (|(n j' : ℝ) - (n j : ℝ)| / m)) -
      (∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m)) ≤ 4 * (m : ℝ) := by
    simpa only [sum_sub_distrib] using hoff
  rw [hsplit]
  have hmul_pos : 0 < 1 / ((m : ℝ) ^ 2) := by positivity
  have hstep :
      (1 / ((m : ℝ) ^ 2)) *
        ((∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m)) -
         (1 / 2) * ((∑ j : Fin m, ∑ k ∈ univ.filter (fun k : Fin m => n k = n j), (-3 / 2 - log m)) +
          2 * ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            (smearPhi ((n j' : ℝ) - (n j : ℝ)) - log m))) ≤
      (1 / ((m : ℝ) ^ 2)) * ((m : ℝ) * (log m + 3 / 2) + 4 * (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hmul_pos.le
    linarith only [hdiag, hdiff_sum]
  have hrhs_eq : (1 / ((m : ℝ) ^ 2)) * ((m : ℝ) * (log m + 3 / 2) + 4 * (m : ℝ)) =
      (log m + 11 / 2) / m := by field_simp [hmR.ne']; ring
  linarith only [hstep, hrhs_eq]

private lemma integral_V_smearFun_le {m : ℕ} (hm : 0 < m)
    (n : Fin m → ℕ) (hn_pos : ∀ j, 1 ≤ n j)
    (V : ℝ → ℝ) (hV_cont : Continuous V) (hV_conc : ConcaveOn ℝ (Ici 0) V) :
    ∫ x, V x * smearFun m n x ≤ (1 / (m : ℝ)) * ∑ j : Fin m, V ((n j : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [integral_smearFun_mul hm n (fun j => hV_cont.intervalIntegrable _ _), mul_sum]
  refine sum_le_sum fun j _ => ?_
  set yj : ℝ := (n j : ℝ) / m
  set h : ℝ := 1 / (2 * (m : ℝ))
  have hpos : 0 < h := by positivity
  have hyj_ge : h ≤ yj := by
    have hn1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_pos j
    rw [show yj = (n j : ℝ) / m from rfl, show h = 1 / (2 * (m : ℝ)) from rfl,
      div_le_div_iff₀ (by positivity) hmR]
    nlinarith
  have ha_eq : ((n j : ℝ) - 1 / 2) / m = yj - h := by dsimp [yj, h]; field_simp [hmR.ne']
  have hb_eq : ((n j : ℝ) + 1 / 2) / m = yj + h := by dsimp [yj, h]; field_simp [hmR.ne']
  rw [ha_eq, hb_eq]
  have hsplit_int : ∫ x in (yj - h)..(yj + h), V x =
      (∫ x in (yj - h)..yj, V x) + ∫ x in yj..(yj + h), V x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hV_cont.intervalIntegrable _ _) (hV_cont.intervalIntegrable _ _)).symm
  have hL_eq : ∫ x in (yj - h)..yj, V x = ∫ u in (0 : ℝ)..h, V (yj - u) := by
    have := intervalIntegral.integral_comp_sub_left V yj (a := 0) (b := h)
    simp [this.symm]
  have hR_eq : ∫ x in yj..(yj + h), V x = ∫ u in (0 : ℝ)..h, V (yj + u) := by
    have := intervalIntegral.integral_comp_add_left V yj (a := 0) (b := h)
    simp [this.symm]
  have hci_m : IntervalIntegrable (fun u : ℝ => V (yj - u)) volume 0 h :=
    (hV_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hci_p : IntervalIntegrable (fun u : ℝ => V (yj + u)) volume 0 h :=
    (hV_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [hsplit_int, hL_eq, hR_eq, ← intervalIntegral.integral_add hci_m hci_p]
  have hmid : ∀ u ∈ Icc (0 : ℝ) h, V (yj - u) + V (yj + u) ≤ 2 * V yj := by
    intro u hu
    have h1 : 0 ≤ yj - u := by linarith only [hyj_ge, hu.2]
    have h2 : 0 ≤ yj + u := by linarith only [hpos, hyj_ge, hu.1]
    have hconc := hV_conc.2 (mem_Ici.mpr h1) (mem_Ici.mpr h2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show (1 / 2 : ℝ) * (yj - u) + (1 / 2 : ℝ) * (yj + u) = yj by ring] at hconc
    linarith only [hconc]
  have hle := intervalIntegral.integral_mono_on hpos.le (hci_m.add hci_p)
    (continuous_const.intervalIntegrable _ _) hmid
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have heq : h * (2 * V yj) = 1 / (m : ℝ) * V yj := by dsimp [h]; field_simp [hmR.ne']
  linarith only [hle, heq]

private lemma sum_log_site_le_integral_smearFun {m : ℕ} (hm : 0 < m)
    (n : Fin m → ℕ) (hn_pos : ∀ j, 1 ≤ n j) :
    (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, log (n j : ℝ) ≤
      (1 / (m : ℝ)) * (∫ x, log x * smearFun m n x) + (log m + log 2) / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_int_j : ∀ j : Fin m,
      IntervalIntegrable log volume (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m) :=
    fun j => intervalIntegrable_log'
  rw [integral_smearFun_mul hm n hlog_int_j]
  have hpt_j : ∀ j : Fin m,
      (1 / (m : ℝ)) * log ((n j : ℝ) / m) ≤
        (∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), log x) + log 2 / m := by
    intro j
    have hn1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_pos j
    have ha_pos : 0 < ((n j : ℝ) - 1 / 2) / m := div_pos (by linarith only [hn1]) hmR
    have hle_ab : ((n j : ℝ) - 1 / 2) / m ≤ ((n j : ℝ) + 1 / 2) / m :=
      div_le_div_of_nonneg_right (by linarith only) hmR.le
    have hpt : ∀ x ∈ Icc (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m),
        log ((n j : ℝ) / m) - log 2 ≤ log x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have h2x : (n j : ℝ) / m ≤ 2 * x := by
        have h1 : (n j : ℝ) / m ≤ 2 * (((n j : ℝ) - 1 / 2) / m) := by
          rw [show 2 * (((n j : ℝ) - 1 / 2) / m) = (2 * (n j : ℝ) - 1) / m by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hn1]) hmR.le
        linarith only [h1, hx.1]
      have := log_le_log (by positivity) h2x
      rw [log_mul (by norm_num) hx_pos.ne'] at this
      linarith only [this]
    have hmono := intervalIntegral.integral_mono_on hle_ab
      (continuous_const.intervalIntegrable _ _) (intervalIntegrable_log') hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((n j : ℝ) + 1 / 2) / m - ((n j : ℝ) - 1 / 2) / m = 1 / m by field_simp [hmR.ne']; ring] at hmono
    have hmul_eq : (1 / (m : ℝ)) * (log ((n j : ℝ) / m) - log 2) =
        (1 / (m : ℝ)) * log ((n j : ℝ) / m) - log 2 / m := by ring
    linarith only [hmono, hmul_eq]
  have hsum_j : ∑ j : Fin m, (1 / (m : ℝ)) * log ((n j : ℝ) / m) ≤
      (∑ j : Fin m, ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), log x) + log 2 := by
    calc ∑ j : Fin m, (1 / (m : ℝ)) * log ((n j : ℝ) / m)
        ≤ ∑ j : Fin m, ((∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), log x) + log 2 / m) :=
          sum_le_sum fun j _ => hpt_j j
      _ = (∑ j : Fin m, ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), log x) +
            (m : ℝ) * (log 2 / m) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [mul_div_cancel₀ _ hmR.ne']
  have hlog_split : ∑ j : Fin m, log (n j : ℝ) =
      (∑ j : Fin m, log ((n j : ℝ) / m)) + (m : ℝ) * log m := by
    have h1 : ∀ j : Fin m, log (n j : ℝ) = log ((n j : ℝ) / m) + log m := fun j => by
      rw [log_div (by exact_mod_cast (show n j ≠ 0 by have := hn_pos j; omega)) hmR.ne']; ring
    simp_rw [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlog_split, mul_add]
  have hmul := mul_le_mul_of_nonneg_left hsum_j (show (0 : ℝ) ≤ 1 / m by positivity)
  rw [← mul_sum, mul_add] at hmul
  have heq1 : 1 / (m : ℝ) * ((1 / (m : ℝ)) * ∑ j : Fin m, log ((n j : ℝ) / m)) =
      (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, log ((n j : ℝ) / m) := by field_simp [hmR.ne']
  have heq2 : (1 / ((m : ℝ) ^ 2)) * ((m : ℝ) * log m) + 1 / (m : ℝ) * log 2 =
      (log m + log 2) / m := by field_simp [hmR.ne']
  linarith only [hmul, heq1, heq2]

set_option maxHeartbeats 400000 in
/-- **Master discrete log-gas Frostman bound**: bounds the discrete log-gas energy plus site-index
weight minus confining potential by `ρ.D2 V μ + O((log m + log Rbig) / m)`. -/
theorem discrete_logGas_le_D2 {m : ℕ} (hm : 0 < m)
    (n : Fin m → ℕ) (hn_pos : ∀ j, 1 ≤ n j)
    (hcap2 : ∀ a : ℕ, (univ.filter fun j : Fin m => n j = a).card ≤ 2)
    (V : ℝ → ℝ) (hV_cont : Continuous V) (hV_conc : ConcaveOn ℝ (Ici 0) V)
    (ρ : StepDensity) (hρ : ρ.IsProb) (μ : ℝ)
    (hint : IntegrableOn (ρ.penFn V μ) (Ioi 0))
    {Rbig : ℝ} (hRbig : 1 ≤ Rbig)
    (htail : ∀ y, Rbig ≤ y → ρ.pot y + (1 / (m : ℝ)) * log y - V y - μ ≤ 0) :
    (1 / ((m : ℝ) ^ 2)) *
      (∑ j : Fin m, log (n j : ℝ)
       + ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
           log (|(n j' : ℝ) - (n j : ℝ)| / m)
       - (m : ℝ) * ∑ j : Fin m, V ((n j : ℝ) / m))
    ≤ ρ.D2 V μ + (2 * log m + log Rbig + log 2 + 6) / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let σ := smearFun m n
  let rF := stepFun ρ
  let τ : ℝ → ℝ := fun x => σ x - rF x
  -- Support and boundedness of `σ`, `rF`, `τ`
  let nMax : ℕ := ((Finset.univ : Finset (Fin m)).image n).sup id
  let R : ℝ := max (ρ.x ρ.N) (((nMax : ℝ) + 1) / m) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ ρ.x ρ.N := StepDensity.x_nonneg hρ le_rfl
    have h2 : 0 ≤ max (ρ.x ρ.N) (((nMax : ℝ) + 1) / m) := le_max_of_le_left h1
    linarith
  have hσ_supp : ∀ x, x ∉ Icc 0 R → σ x = 0 := by
    intro x hx
    unfold σ smearFun
    refine sum_eq_zero fun j _ => indicator_of_notMem (fun hmem => hx ?_) _
    have hnj1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_pos j
    have hnjM : n j ≤ nMax := Finset.le_sup (f := id) (mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hnjMR : (n j : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnjM
    constructor
    · exact (div_nonneg (by linarith) hmR.le).trans hmem.1
    · have hlt : x < ((nMax : ℝ) + 1) / m :=
        hmem.2.trans_le (div_le_div_of_nonneg_right (by linarith) hmR.le)
      have := le_max_right (ρ.x ρ.N) (((nMax : ℝ) + 1) / m)
      linarith
  have hrF_supp : ∀ x, x ∉ Icc 0 R → rF x = 0 := by
    intro x hx
    unfold rF stepFun
    refine sum_eq_zero fun i hi => indicator_of_notMem (fun hmem => hx ?_) _
    have hi' := mem_range.mp hi
    have h0 := StepDensity.x_nonneg hρ hi'.le
    have h1 : ρ.x (i + 1) ≤ ρ.x ρ.N := StepDensity.x_mono hρ.2.1 (by omega) le_rfl
    have := le_max_left (ρ.x ρ.N) (((nMax : ℝ) + 1) / m)
    exact ⟨h0.trans hmem.1, by linarith [hmem.2]⟩
  have hτ_supp : ∀ x, x ∉ Icc 0 R → τ x = 0 := fun x hx => by
    simp only [τ, hσ_supp x hx, hrF_supp x hx, sub_self]
  let B : ℝ := 2 + ∑ i ∈ range ρ.N, ρ.d i
  have hB_nn : 0 ≤ B := add_nonneg (by norm_num) (sum_nonneg fun i hi => hρ.2.2.1 i (mem_range.mp hi))
  have hrF_nn : ∀ x, 0 ≤ rF x := fun x =>
    sum_nonneg fun i hi => indicator_nonneg (fun _ _ => hρ.2.2.1 i (mem_range.mp hi)) x
  have hrF_le : ∀ x, rF x ≤ ∑ i ∈ range ρ.N, ρ.d i := fun x =>
    sum_le_sum fun i hi => by
      by_cases hx : x ∈ Ico (ρ.x i) (ρ.x (i + 1))
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; exact hρ.2.2.1 i (mem_range.mp hi)
  have hτ_bd : ∀ x, |τ x| ≤ B := fun x => by
    rw [abs_le]
    have hσ0 := smearFun_nonneg m n x
    have hσ2 := smearFun_le_two hm n hcap2 x
    have hr0 := hrF_nn x
    have hrB := hrF_le x
    constructor <;> dsimp only [τ, B] <;> linarith
  have hσ_int1 : ∫ t, σ t = 1 := by
    have := integral_smearFun_mul hm n (f := fun _ => (1 : ℝ))
      (fun _ => continuous_const.intervalIntegrable _ _)
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [this]
    have h1 : ∀ j : Fin m, ((n j : ℝ) + 1 / 2) / m - ((n j : ℝ) - 1 / 2) / m = 1 / m := fun j => by
      field_simp [hmR.ne']; ring
    simp_rw [h1]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR.ne']
  have hrF_int1 : ∫ t, rF t = 1 := by
    have := integral_stepFun_mul ρ hρ (f := fun _ => (1 : ℝ))
      (fun _ _ => continuous_const.intervalIntegrable _ _)
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [this]
    simpa [mul_comm] using hρ.2.2.2
  have hσ_integrable : Integrable σ := by
    have h1 : Integrable (fun x : ℝ => (Icc 0 R).indicator (fun _ => (2 : ℝ)) x) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine h1.mono' (measurable_smearFun m n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (smearFun_nonneg m n x)]
      exact smearFun_le_two hm n hcap2 x
    · rw [indicator_of_notMem hx, hσ_supp x hx, norm_zero]
  have hrF_integrable : Integrable rF := by
    have h1 : Integrable (fun x : ℝ => (Icc 0 R).indicator (fun _ => ∑ i ∈ range ρ.N, ρ.d i) x) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine h1.mono' (measurable_stepFun ρ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hrF_nn x)]; exact hrF_le x
    · rw [indicator_of_notMem hx, hrF_supp x hx, norm_zero]
  have hτ_zero : ∫ x, τ x = 0 := by
    change ∫ x, (σ x - rF x) = 0
    rw [integral_sub hσ_integrable hrF_integrable, hσ_int1, hrF_int1, sub_self]
  -- Negative definiteness: `I(σ) - 2 ∫ U_ρ σ + I(ρ) ≤ 0`
  have hnd := neg_definite_log ((measurable_smearFun m n).sub (measurable_stepFun ρ))
    hR_pos hB_nn hτ_supp hτ_bd hτ_zero
  -- Define `U_σ(x) = ∫ y, log |x - y| * σ y` and expand `I(τ)`
  let Uσ : ℝ → ℝ := fun x => ∫ y, log |x - y| * σ y
  have hUσ_eq : ∀ x : ℝ, Uσ x =
      ∑ j : Fin m, (Fq (((n j : ℝ) + 1 / 2) / m - x) - Fq (((n j : ℝ) - 1 / 2) / m - x)) := fun x => by
    unfold Uσ
    rw [integral_smearFun_mul hm n (fun j => intervalIntegrable_log_abs_sub x _ _)]
    exact sum_congr rfl fun j _ => integral_log_abs_sub x _ _
  have hUσ_cont : Continuous Uσ := by
    have : Uσ = fun x => ∑ j : Fin m,
        (Fq (((n j : ℝ) + 1 / 2) / m - x) - Fq (((n j : ℝ) - 1 / 2) / m - x)) := funext hUσ_eq
    rw [this]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_Fq.comp (continuous_const.sub continuous_id)).sub
        (continuous_Fq.comp (continuous_const.sub continuous_id))
  have hUρ_eq : ∀ x : ℝ, ∫ y, log |x - y| * rF y = ρ.pot x := fun x => by
    rw [integral_stepFun_mul ρ hρ (fun i _ => intervalIntegrable_log_abs_sub x _ _)]
    rfl
  have hlog_int_σ : ∀ x : ℝ, Integrable (fun y => log |x - y| * σ y) := fun x => by
    have h1 : Integrable (fun y => (Icc 0 R).indicator (fun y => |log (|x - y|)| * 2) y) := by
      have hint_x : IntegrableOn (fun y => |log (|x - y|)|) (Icc 0 R) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
          (intervalIntegrable_log_abs_sub x 0 R)).abs
      exact IntegrableOn.integrable_indicator (hint_x.mul_const 2) measurableSet_Icc
    refine h1.mono' (((Real.measurable_log.comp
      ((continuous_const.sub continuous_id).abs.measurable)).mul (measurable_smearFun m n)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Icc 0 R
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (smearFun_nonneg m n y)]
      exact mul_le_mul_of_nonneg_left (smearFun_le_two hm n hcap2 y) (abs_nonneg _)
    · rw [indicator_of_notMem hy, hσ_supp y hy, mul_zero, norm_zero]
  have hlog_int_rF : ∀ x : ℝ, Integrable (fun y => log |x - y| * rF y) := fun x => by
    have h1 : Integrable (fun y => (Icc 0 R).indicator (fun y => |log (|x - y|)| * (∑ i ∈ range ρ.N, ρ.d i)) y) := by
      have hint_x : IntegrableOn (fun y => |log (|x - y|)|) (Icc 0 R) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
          (intervalIntegrable_log_abs_sub x 0 R)).abs
      exact IntegrableOn.integrable_indicator (hint_x.mul_const _) measurableSet_Icc
    refine h1.mono' (((Real.measurable_log.comp
      ((continuous_const.sub continuous_id).abs.measurable)).mul (measurable_stepFun ρ)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Icc 0 R
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrF_nn y)]
      exact mul_le_mul_of_nonneg_left (hrF_le y) (abs_nonneg _)
    · rw [indicator_of_notMem hy, hrF_supp y hy, mul_zero, norm_zero]
  have hUτ_eq : ∀ x : ℝ, ∫ y, log |x - y| * τ y = Uσ x - ρ.pot x := fun x => by
    have hpt : (fun y => log |x - y| * τ y) = fun y => log |x - y| * σ y - log |x - y| * rF y := by
      funext y; dsimp only [τ]; ring
    rw [hpt, integral_sub (hlog_int_σ x) (hlog_int_rF x), hUρ_eq]
  have hint_cont_σ : ∀ g : ℝ → ℝ, Continuous g → Integrable (fun x => g x * σ x) := fun g hg => by
    have h1 : Integrable (fun x => (Icc 0 R).indicator (fun x => |g x| * 2) x) :=
      IntegrableOn.integrable_indicator ((hg.abs.continuousOn.integrableOn_Icc).mul_const 2) measurableSet_Icc
    refine h1.mono' (hg.measurable.mul (measurable_smearFun m n)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (smearFun_nonneg m n x)]
      exact mul_le_mul_of_nonneg_left (smearFun_le_two hm n hcap2 x) (abs_nonneg _)
    · rw [indicator_of_notMem hx, hσ_supp x hx, mul_zero, norm_zero]
  have hint_cont_rF : ∀ g : ℝ → ℝ, Continuous g → Integrable (fun x => g x * rF x) := fun g hg => by
    have h1 : Integrable (fun x => (Icc 0 R).indicator (fun x => |g x| * (∑ i ∈ range ρ.N, ρ.d i)) x) :=
      IntegrableOn.integrable_indicator ((hg.abs.continuousOn.integrableOn_Icc).mul_const _) measurableSet_Icc
    refine h1.mono' (hg.measurable.mul (measurable_stepFun ρ)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc 0 R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrF_nn x)]
      exact mul_le_mul_of_nonneg_left (hrF_le x) (abs_nonneg _)
    · rw [indicator_of_notMem hx, hrF_supp x hx, mul_zero, norm_zero]
  have hcont_fq : ∀ c : ℝ, Continuous (fun x : ℝ => Fq (c - x)) := fun c =>
    continuous_Fq.comp (continuous_const.sub continuous_id)
  -- Symmetry `∫ U_σ rF = ∫ U_ρ σ` via closed form
  have hsym_cross : ∫ x, Uσ x * rF x = ∫ x, ρ.pot x * σ x := by
    rw [integral_stepFun_mul ρ hρ (fun i _ => hUσ_cont.intervalIntegrable _ _),
      integral_smearFun_mul hm n (fun j => ρ.continuous_pot.intervalIntegrable _ _)]
    have hL : ∑ i ∈ range ρ.N, ρ.d i * ∫ x in ρ.x i..ρ.x (i + 1), Uσ x =
        ∑ i ∈ range ρ.N, ∑ j : Fin m, ρ.d i *
          ∫ x in ρ.x i..ρ.x (i + 1),
            (Fq (((n j : ℝ) + 1 / 2) / m - x) - Fq (((n j : ℝ) - 1 / 2) / m - x)) := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [hUσ_eq]
      have hci : ∀ j : Fin m, IntervalIntegrable
          (fun x => Fq (((n j : ℝ) + 1 / 2) / m - x) - Fq (((n j : ℝ) - 1 / 2) / m - x))
          volume (ρ.x i) (ρ.x (i + 1)) := fun j =>
        ((hcont_fq _).sub (hcont_fq _)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hci j), mul_sum]
    have hR' : ∑ j : Fin m, ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), ρ.pot x =
        ∑ j : Fin m, ∑ i ∈ range ρ.N, ρ.d i *
          ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m),
            (Fq (ρ.x (i + 1) - x) - Fq (ρ.x i - x)) := by
      refine sum_congr rfl fun j _ => ?_
      simp_rw [ρ.pot_eq]
      have hci : ∀ i ∈ range ρ.N, IntervalIntegrable
          (fun x => ρ.d i * (Fq (ρ.x (i + 1) - x) - Fq (ρ.x i - x)))
          volume (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m) := fun i _ =>
        (continuous_const.mul ((hcont_fq _).sub (hcont_fq _))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hci]
      exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    rw [hL, hR', Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    congr 1
    rw [intervalIntegral.integral_sub ((hcont_fq _).intervalIntegrable _ _) ((hcont_fq _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hcont_fq _).intervalIntegrable _ _) ((hcont_fq _).intervalIntegrable _ _),
      integral_Fq_sub, integral_Fq_sub, integral_Fq_sub, integral_Fq_sub]
    have e1 : ρ.x (i + 1) - ((n j : ℝ) - 1 / 2) / m = -(((n j : ℝ) - 1 / 2) / m - ρ.x (i + 1)) := by ring
    have e2 : ρ.x (i + 1) - ((n j : ℝ) + 1 / 2) / m = -(((n j : ℝ) + 1 / 2) / m - ρ.x (i + 1)) := by ring
    have e3 : ρ.x i - ((n j : ℝ) - 1 / 2) / m = -(((n j : ℝ) - 1 / 2) / m - ρ.x i) := by ring
    have e4 : ρ.x i - ((n j : ℝ) + 1 / 2) / m = -(((n j : ℝ) + 1 / 2) / m - ρ.x i) := by ring
    rw [e1, e2, e3, e4, Gq_neg, Gq_neg, Gq_neg, Gq_neg]
    ring
  have hIρ : ∫ x, ρ.pot x * rF x = ρ.energy := by
    rw [integral_stepFun_mul ρ hρ (fun i _ => ρ.continuous_pot.intervalIntegrable _ _)]
    rfl
  -- Expand `0 ≥ I(τ) = I(σ) - 2 ∫ U_ρ σ + I(ρ)`
  have hIσ_le : (1 / 2) * ∫ x, Uσ x * σ x ≤ -ρ.energy / 2 + ∫ x, ρ.pot x * σ x := by
    change ∫ x, (∫ y, log |x - y| * τ y) * τ x ≤ 0 at hnd
    simp_rw [hUτ_eq] at hnd
    have hpt : (fun x => (Uσ x - ρ.pot x) * τ x) =
        fun x => (Uσ x * σ x - ρ.pot x * σ x) - (Uσ x * rF x - ρ.pot x * rF x) := by
      funext x; dsimp only [τ]; ring
    have hA_int : Integrable (fun x => Uσ x * σ x - ρ.pot x * σ x) :=
      (hint_cont_σ Uσ hUσ_cont).sub (hint_cont_σ ρ.pot ρ.continuous_pot)
    have hB_int : Integrable (fun x => Uσ x * rF x - ρ.pot x * rF x) :=
      (hint_cont_rF Uσ hUσ_cont).sub (hint_cont_rF ρ.pot ρ.continuous_pot)
    rw [hpt, integral_sub hA_int hB_int,
      integral_sub (hint_cont_σ Uσ hUσ_cont) (hint_cont_σ ρ.pot ρ.continuous_pot),
      integral_sub (hint_cont_rF Uσ hUσ_cont) (hint_cont_rF ρ.pot ρ.continuous_pot),
      hsym_cross, hIρ] at hnd
    linarith
  -- Compute `I(σ)` explicitly in terms of `smearPhi`
  have hIσ_eq : ∫ x, Uσ x * σ x =
      (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, ∑ k : Fin m,
        (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) := by
    rw [integral_smearFun_mul hm n (fun j => hUσ_cont.intervalIntegrable _ _)]
    have hpair : ∀ j k : Fin m,
        ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m),
          (Fq (((n k : ℝ) + 1 / 2) / m - x) - Fq (((n k : ℝ) - 1 / 2) / m - x)) =
        (1 / ((m : ℝ) ^ 2)) * (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) := by
      intro j k
      rw [intervalIntegral.integral_sub
          ((hcont_fq _).intervalIntegrable _ _) ((hcont_fq _).intervalIntegrable _ _),
        integral_Fq_sub, integral_Fq_sub, smearPhi_eq]
      have hGq_div : ∀ a : ℝ, Gq (a / m) = (1 / ((m : ℝ) ^ 2)) * (Gq a - (a ^ 2 / 2) * log m) := by
        intro a
        unfold Gq
        by_cases ha0 : a = 0
        · subst ha0; simp
        · rw [log_div ha0 hmR.ne']; field_simp [hmR.ne']; ring
      have e1 : ((n k : ℝ) + 1 / 2) / m - ((n j : ℝ) - 1 / 2) / m = -(((n j : ℝ) - (n k : ℝ) - 1) / m) := by
        field_simp [hmR.ne']; ring
      have e2 : ((n k : ℝ) + 1 / 2) / m - ((n j : ℝ) + 1 / 2) / m = -(((n j : ℝ) - (n k : ℝ)) / m) := by
        field_simp [hmR.ne']; ring
      have e3 : ((n k : ℝ) - 1 / 2) / m - ((n j : ℝ) - 1 / 2) / m = -(((n j : ℝ) - (n k : ℝ)) / m) := by
        field_simp [hmR.ne']; ring
      have e4 : ((n k : ℝ) - 1 / 2) / m - ((n j : ℝ) + 1 / 2) / m = -(((n j : ℝ) - (n k : ℝ) + 1) / m) := by
        field_simp [hmR.ne']; ring
      simp only [e1, e2, e3, e4, Gq_neg, hGq_div]
      ring
    calc ∑ j : Fin m, ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m), Uσ x
        = ∑ j : Fin m, ∑ k : Fin m,
            ∫ x in (((n j : ℝ) - 1 / 2) / m)..(((n j : ℝ) + 1 / 2) / m),
              (Fq (((n k : ℝ) + 1 / 2) / m - x) - Fq (((n k : ℝ) - 1 / 2) / m - x)) := by
          refine sum_congr rfl fun j _ => ?_
          simp_rw [hUσ_eq]
          have hci : ∀ k : Fin m, IntervalIntegrable
              (fun x => Fq (((n k : ℝ) + 1 / 2) / m - x) - Fq (((n k : ℝ) - 1 / 2) / m - x))
              volume (((n j : ℝ) - 1 / 2) / m) (((n j : ℝ) + 1 / 2) / m) := fun k =>
            ((hcont_fq _).sub (hcont_fq _)).intervalIntegrable _ _
          exact intervalIntegral.integral_finsetSum fun k _ => hci k
      _ = ∑ j : Fin m, ∑ k : Fin m,
            (1 / ((m : ℝ) ^ 2)) * (smearPhi ((n j : ℝ) - (n k : ℝ)) - log m) :=
          sum_congr rfl fun j _ => sum_congr rfl fun k _ => hpair j k
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  -- Energy comparison: `(1/m²) ∑_{j < j', n j ≠ n j'} log (|n j' - n j| / m) ≤ (1/2) I(σ) + (log m + 11/2) / m`
  have henergy_cmp :
      (1 / ((m : ℝ) ^ 2)) *
        ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          log (|(n j' : ℝ) - (n j : ℝ)| / m) ≤
      (1 / 2) * (∫ x, Uσ x * σ x) + (log m + 11 / 2) / m := by
    rw [hIσ_eq]
    exact discrete_energy_le_smearSum hm n hcap2
  -- Potential comparison (midpoint concavity): `∫ V σ ≤ (1/m) ∑ V(n_j / m)`
  have hpot_cmp : ∫ x, V x * σ x ≤ (1 / (m : ℝ)) * ∑ j : Fin m, V ((n j : ℝ) / m) :=
    integral_V_smearFun_le hm n hn_pos V hV_cont hV_conc
  -- Site-index weight bound: `(1/m²) ∑ log(n j) ≤ (1/m) ∫ log x * σ x + (log m + log 2) / m`
  have hsite_cmp :
      (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, log (n j : ℝ) ≤
        (1 / (m : ℝ)) * (∫ x, log x * σ x) + (log m + log 2) / m :=
    sum_log_site_le_integral_smearFun hm n hn_pos
  -- Penalty comparison: `∫ (ρ.pot x + (1/m) log x - V x - μ) σ x ≤ 2 ∫_{Ioi 0} ρ.penFn V μ + (log Rbig) / m`
  have hpen_cmp :
      (∫ x, ρ.pot x * σ x) + (1 / (m : ℝ)) * (∫ x, log x * σ x) - (∫ x, V x * σ x) ≤
        μ + 2 * (∫ y in Set.Ioi 0, ρ.penFn V μ y) + log Rbig / m := by
    have hσ_pos_supp : ∀ x : ℝ, x ≤ 0 → σ x = 0 := by
      intro x hx
      unfold σ smearFun
      refine sum_eq_zero fun j _ => indicator_of_notMem (fun hmem => ?_) _
      have hn1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_pos j
      have hpos : 0 < ((n j : ℝ) - 1 / 2) / m := div_pos (by linarith only [hn1]) hmR
      linarith only [hx, hpos, hmem.1]
    have hlog_σ_int : Integrable (fun x => log x * σ x) := by
      have h1 : Integrable (fun x => (Icc 0 R).indicator (fun x => |log x| * 2) x) := by
        have hint_l : IntegrableOn (fun x => |log x|) (Icc 0 R) := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
            (intervalIntegrable_log')).abs
        exact IntegrableOn.integrable_indicator (hint_l.mul_const 2) measurableSet_Icc
      refine h1.mono' (Real.measurable_log.mul (measurable_smearFun m n)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc 0 R
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (smearFun_nonneg m n x)]
        exact mul_le_mul_of_nonneg_left (smearFun_le_two hm n hcap2 x) (abs_nonneg _)
      · rw [indicator_of_notMem hx, hσ_supp x hx, mul_zero, norm_zero]
    have hcomb_eq :
        (∫ x, ρ.pot x * σ x) + (1 / (m : ℝ)) * (∫ x, log x * σ x) - (∫ x, V x * σ x) - μ =
        ∫ x in Set.Ioi 0, (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x := by
      have hμ_int : μ = ∫ x, μ * σ x := by rw [MeasureTheory.integral_const_mul, hσ_int1, mul_one]
      have h1 : (∫ x, ρ.pot x * σ x) + (1 / (m : ℝ)) * (∫ x, log x * σ x) - (∫ x, V x * σ x) - μ =
          ∫ x, (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x := by
        have hA : Integrable (fun x => ρ.pot x * σ x + (1 / (m : ℝ)) * (log x * σ x)) :=
          (hint_cont_σ ρ.pot ρ.continuous_pot).add (hlog_σ_int.const_mul _)
        have hB' : Integrable (fun x => (ρ.pot x * σ x + (1 / (m : ℝ)) * (log x * σ x)) - V x * σ x) :=
          hA.sub (hint_cont_σ V hV_cont)
        conv_lhs => rw [hμ_int]
        rw [← MeasureTheory.integral_const_mul,
          ← integral_add (hint_cont_σ ρ.pot ρ.continuous_pot) (hlog_σ_int.const_mul _),
          ← integral_sub hA (hint_cont_σ V hV_cont),
          ← integral_sub hB' (hσ_integrable.const_mul μ)]
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [h1]
      have hind : (fun x => (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x) =
          (Set.Ioi (0 : ℝ)).indicator (fun x => (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x) := by
        funext x
        by_cases hx : x ∈ Set.Ioi (0 : ℝ)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hσ_pos_supp x (not_lt.mp hx), mul_zero]
      conv_lhs => rw [hind]
      rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    have hpt_bound : ∀ x ∈ Set.Ioi (0 : ℝ),
        (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x ≤
          2 * ρ.penFn V μ x + (log Rbig / m) * σ x := by
      intro x hx
      have hσ0 := smearFun_nonneg m n x
      have hσ2 := smearFun_le_two hm n hcap2 x
      have hpen0 : 0 ≤ ρ.penFn V μ x := le_max_right _ _
      have hlogR0 : 0 ≤ log Rbig := log_nonneg hRbig
      by_cases hxR : Rbig ≤ x
      · have hle0 := htail x hxR
        have h1 : (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 hσ0
        have h2 : 0 ≤ 2 * ρ.penFn V μ x + (log Rbig / m) * σ x :=
          add_nonneg (mul_nonneg (by norm_num) hpen0) (mul_nonneg (div_nonneg hlogR0 hmR.le) hσ0)
        linarith only [h1, h2]
      · have hxlt : x < Rbig := not_le.mp hxR
        have hlog_le : log x ≤ log Rbig := log_le_log hx hxlt.le
        have h1 : ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ ≤ ρ.penFn V μ x + log Rbig / m := by
          have hpen_ge : ρ.pot x - V x - μ ≤ ρ.penFn V μ x := le_max_left _ _
          have hdiv : (1 / (m : ℝ)) * log x ≤ log Rbig / m := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_le hmR.le
          linarith only [hpen_ge, hdiv]
        have h2 := mul_le_mul_of_nonneg_right h1 hσ0
        have h3 : ρ.penFn V μ x * σ x ≤ 2 * ρ.penFn V μ x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hσ2 hpen0
        have hmul_eq : (ρ.penFn V μ x + log Rbig / m) * σ x =
            ρ.penFn V μ x * σ x + (log Rbig / m) * σ x := by ring
        linarith only [h2, h3, hmul_eq]
    have hint_lhs : IntegrableOn (fun x => (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x) (Set.Ioi 0) := by
      have hfull : Integrable (fun x => (ρ.pot x + (1 / (m : ℝ)) * log x - V x - μ) * σ x) := by
        have := (((hint_cont_σ ρ.pot ρ.continuous_pot).add (hlog_σ_int.const_mul (1 / (m : ℝ)))).sub
          (hint_cont_σ V hV_cont)).sub (hσ_integrable.const_mul μ)
        exact this.congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      exact hfull.integrableOn
    have hint_rhs : IntegrableOn (fun x => 2 * ρ.penFn V μ x + (log Rbig / m) * σ x) (Set.Ioi 0) :=
      (hint.const_mul 2).add (hσ_integrable.integrableOn.const_mul _)
    have hσ_Ioi : ∫ x in Set.Ioi 0, σ x = 1 := by
      have hind : σ = (Set.Ioi (0 : ℝ)).indicator σ := by
        funext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hσ_pos_supp x (not_lt.mp hx)]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← hind, hσ_int1]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt_bound
    rw [integral_add (hint.const_mul 2) (hσ_integrable.integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hσ_Ioi, mul_one] at hmono
    linarith only [hcomb_eq, hmono]
  -- Combine all four bounds!
  unfold StepDensity.D2
  have h1 : (1 / ((m : ℝ) ^ 2)) * ((m : ℝ) * ∑ j : Fin m, V ((n j : ℝ) / m)) =
      (1 / (m : ℝ)) * ∑ j : Fin m, V ((n j : ℝ) / m) := by field_simp [hmR.ne']
  have h2 : (1 / ((m : ℝ) ^ 2)) *
      (∑ j : Fin m, log (n j : ℝ)
       + ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
           log (|(n j' : ℝ) - (n j : ℝ)| / m)
       - (m : ℝ) * ∑ j : Fin m, V ((n j : ℝ) / m)) =
      (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, log (n j : ℝ)
      + (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          log (|(n j' : ℝ) - (n j : ℝ)| / m)
      - (1 / (m : ℝ)) * ∑ j : Fin m, V ((n j : ℝ) / m) := by rw [← h1]; ring
  rw [h2]
  have hconst_cmp : (log m + log 2) / m + (log m + 11 / 2) / m + log Rbig / m ≤
      (2 * log m + log Rbig + log 2 + 6) / m := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only) hmR.le
  calc (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, log (n j : ℝ)
        + (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m)
        - (1 / (m : ℝ)) * ∑ j : Fin m, V ((n j : ℝ) / m)
      ≤ ((1 / (m : ℝ)) * (∫ x, log x * σ x) + (log m + log 2) / m)
        + ((1 / 2) * (∫ x, Uσ x * σ x) + (log m + 11 / 2) / m)
        - (∫ x, V x * σ x) := by linarith only [hsite_cmp, henergy_cmp, hpot_cmp]
    _ ≤ ((1 / (m : ℝ)) * (∫ x, log x * σ x) + (log m + log 2) / m)
        + (-ρ.energy / 2 + (∫ x, ρ.pot x * σ x) + (log m + 11 / 2) / m)
        - (∫ x, V x * σ x) := by linarith only [hIσ_le]
    _ = -ρ.energy / 2
        + ((∫ x, ρ.pot x * σ x) + (1 / (m : ℝ)) * (∫ x, log x * σ x) - (∫ x, V x * σ x))
        + ((log m + log 2) / m + (log m + 11 / 2) / m) := by ring
    _ ≤ -ρ.energy / 2
        + (μ + 2 * (∫ y in Set.Ioi 0, ρ.penFn V μ y) + log Rbig / m)
        + ((log m + log 2) / m + (log m + 11 / 2) / m) := by linarith only [hpen_cmp]
    _ ≤ -ρ.energy / 2 + μ + 2 * (∫ y in Set.Ioi 0, ρ.penFn V μ y) +
        (2 * log m + log Rbig + log 2 + 6) / m := by linarith only [hconst_cmp]

end FourNum.LogGas
