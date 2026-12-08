module

public import Mathlib
public import HexagonProofs.DBsize
public import HexagonProofs.FourNum.DenomVal
public import HexagonProofs.FourNum.LogGasMain
public import HexagonProofs.FourNum.FrostLog

@[expose] public section

/-!
# Denominator bound, part 3: asymptotic size bound and unconditional Theorem A(1)

We prove Lemma 3.3(2) at `α = 2`: for every shape `(m₀, K₀)` with `0 < m₀ < K₀` and
`2 * K₀ ≤ 3 * m₀`,
`log (Drat (m₀ p) (K₀ p)) ≤ ((7/12) (K₀/m₀)² + 3/4 - (log 2)/6 + ε) (m₀ p)²`
for all large primes `p`, using:
* the exact 5-piece linear upper bound on `∑_{n=1}^K eLarge2 m K n`,
* Abel summation (`Zeta3.abel_le`) and the prime number theorem (`Zeta3.theta_le_lin`),
* the `O(m^{3/2} log m)` bound on primes `q ≤ √K`, and
* the 2-adic gain `V2 m ≥ m²/6 - m/2`.

Specializing to `shape67` (`κ = 7/6`) and `shape78` (`κ = 8/7`) discharges `DenomBound`,
giving an **unconditional** Lean 4 proof of `LinearIndependent ℚ ![1, log 2, (log 2)², π²]`.
-/

open Finset Filter

namespace FourNum.Denom

/-! ## Lower bound for `V₂(m)` -/

theorem V2_add_three (m : ℕ) : V2 (m + 3) = V2 m + m + 1 := by
  unfold V2
  rw [sum_range_succ, sum_range_succ, sum_range_succ]
  omega

theorem six_mul_V2_ge (m : ℕ) : m * m ≤ 6 * V2 m + 3 * m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [V2]
    | 1 => simp [V2]
    | 2 => simp [V2]
    | n + 3 =>
      have h := ih n (by omega)
      rw [V2_add_three]
      nlinarith

theorem V2_ge_real (m : ℕ) : (m : ℝ) ^ 2 / 6 - (m : ℝ) / 2 ≤ (V2 m : ℝ) := by
  have h : (m : ℝ) * (m : ℝ) ≤ 6 * (V2 m : ℝ) + 3 * (m : ℝ) := by exact_mod_cast six_mul_V2_ge m
  nlinarith

/-! ## Closed form and monotonicity of `eLarge2` -/

theorem sum_cq2_sub_one (n m : ℕ) : ∑ k ∈ range m, (cq2 n k - 1) = m - 2 * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold cq2
    split_ifs <;> omega

theorem sum_cq2 (n m : ℕ) : ∑ k ∈ range m, cq2 n k = (m - n) + (m - 2 * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold cq2
    split_ifs <;> omega

theorem eLarge2_eq (m K n : ℕ) :
    eLarge2 m K n = min (2 * m)
      (min (m + Bp m K n + (m - 2 * n)) (2 * Bp m K n + (m - n) + (m - 2 * n))) := by
  unfold eLarge2
  rw [sum_cq2_sub_one, sum_cq2]
  have hB : Bp m K n ≤ m := Nat.min_le_left _ _
  have h1 : 2 * Bp m K n + (m - Bp m K n) + (m - 2 * n) = m + Bp m K n + (m - 2 * n) := by omega
  have h2 : 2 * Bp m K n + ((m - n) + (m - 2 * n)) = 2 * Bp m K n + (m - n) + (m - 2 * n) := by omega
  rw [h1, h2]

theorem eLarge2_anti (m K : ℕ) {n n' : ℕ} (h : n ≤ n') : eLarge2 m K n' ≤ eLarge2 m K n := by
  have hB : Bp m K n' ≤ Bp m K n := by unfold Bp; omega
  rw [eLarge2_eq, eLarge2_eq]
  exact min_le_min le_rfl (min_le_min (by omega) (by omega))

/-! ## The five linear pieces for `eLarge2 m K n` -/

theorem eLarge2_le_P1 (m K n : ℕ) : eLarge2 m K n ≤ 2 * m := by
  rw [eLarge2_eq]; exact min_le_left _ _

theorem eLarge2_le_P2 {m K n : ℕ} (h1 : 2 * n ≤ m) (h2 : n ≤ K + 1) :
    eLarge2 m K n + 3 * n ≤ 2 * m + K + 1 := by
  rw [eLarge2_eq, Bp]; omega

theorem eLarge2_le_P3 {m K n : ℕ} (h1 : m ≤ 2 * n) (h2 : n ≤ K + 1) :
    eLarge2 m K n + n ≤ m + K + 1 := by
  rw [eLarge2_eq, Bp]; omega

theorem eLarge2_le_P4 {m K n : ℕ} (h1 : m ≤ 2 * n) (h2 : n ≤ m) (h3 : n ≤ K + 1) :
    eLarge2 m K n + 3 * n ≤ m + 2 * K + 2 := by
  rw [eLarge2_eq, Bp]; omega

theorem eLarge2_le_P5 {m K n : ℕ} (h1 : m ≤ n) (h2 : n ≤ K + 1) :
    eLarge2 m K n + 2 * n ≤ 2 * K + 2 := by
  rw [eLarge2_eq, Bp]; omega

/-- Five-piece sum bound:
`∑_{n=1}^K eLarge2 m K n ≤ (7/12) K² + (3/4) m² + 2 K + 10` whenever `m ≤ K` and `2 K ≤ 3 m`. -/
theorem sum_eLarge2_le {m K : ℕ} (hmK : m ≤ K) (hK3m : 2 * K ≤ 3 * m) :
    ∑ n ∈ Ico 1 (K + 1), (eLarge2 m K n : ℝ) ≤
      7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 + 2 * (K : ℝ) + 10 := by
  set a₁ : ℕ := K / 3
  set a₂ : ℕ := m / 2
  set a₃ : ℕ := K / 2
  have ha12 : a₁ ≤ a₂ := by omega
  have ha23 : a₂ ≤ a₃ := by omega
  have ha3m : a₃ ≤ m := by omega
  rw [← sum_Ico_consecutive _ (show 1 ≤ a₁ + 1 by omega) (show a₁ + 1 ≤ K + 1 by omega),
    ← sum_Ico_consecutive _ (show a₁ + 1 ≤ a₂ + 1 by omega) (show a₂ + 1 ≤ K + 1 by omega),
    ← sum_Ico_consecutive _ (show a₂ + 1 ≤ a₃ + 1 by omega) (show a₃ + 1 ≤ K + 1 by omega),
    ← sum_Ico_consecutive _ (show a₃ + 1 ≤ m + 1 by omega) (show m + 1 ≤ K + 1 by omega)]
  have s1 := Zeta3.piece_le (eLarge2 m K) 1 (a₁ + 1) a₁ (by omega) (2 * m) 0 fun n _ _ => by
    have : ((eLarge2 m K n : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast eLarge2_le_P1 m K n
    linarith
  have s2 := Zeta3.piece_le (eLarge2 m K) (a₁ + 1) (a₂ + 1) (a₂ - a₁) (by omega)
    (2 * m + K + 1) 3 fun n hn1 hn2 => by
      have : ((eLarge2 m K n : ℕ) : ℝ) + 3 * (n : ℝ) ≤ 2 * (m : ℝ) + (K : ℝ) + 1 := by
        exact_mod_cast eLarge2_le_P2 (m := m) (K := K) (n := n) (by omega) (by omega)
      linarith
  have s3 := Zeta3.piece_le (eLarge2 m K) (a₂ + 1) (a₃ + 1) (a₃ - a₂) (by omega)
    (m + K + 1) 1 fun n hn1 hn2 => by
      have : ((eLarge2 m K n : ℕ) : ℝ) + (n : ℝ) ≤ (m : ℝ) + (K : ℝ) + 1 := by
        exact_mod_cast eLarge2_le_P3 (m := m) (K := K) (n := n) (by omega) (by omega)
      linarith
  have s4 := Zeta3.piece_le (eLarge2 m K) (a₃ + 1) (m + 1) (m - a₃) (by omega)
    (m + 2 * K + 2) 3 fun n hn1 hn2 => by
      have : ((eLarge2 m K n : ℕ) : ℝ) + 3 * (n : ℝ) ≤ (m : ℝ) + 2 * (K : ℝ) + 2 := by
        exact_mod_cast eLarge2_le_P4 (m := m) (K := K) (n := n) (by omega) (by omega) (by omega)
      linarith
  have s5 := Zeta3.piece_le (eLarge2 m K) (m + 1) (K + 1) (K - m) (by omega)
    (2 * K + 2) 2 fun n hn1 hn2 => by
      have : ((eLarge2 m K n : ℕ) : ℝ) + 2 * (n : ℝ) ≤ 2 * (K : ℝ) + 2 := by
        exact_mod_cast eLarge2_le_P5 (m := m) (K := K) (n := n) (by omega) (by omega)
      linarith
  have c2 : ((a₂ - a₁ : ℕ) : ℝ) = (a₂ : ℝ) - a₁ := by rw [Nat.cast_sub ha12]
  have c3 : ((a₃ - a₂ : ℕ) : ℝ) = (a₃ : ℝ) - a₂ := by rw [Nat.cast_sub ha23]
  have c4 : ((m - a₃ : ℕ) : ℝ) = (m : ℝ) - a₃ := by rw [Nat.cast_sub ha3m]
  have c5 : ((K - m : ℕ) : ℝ) = (K : ℝ) - m := by rw [Nat.cast_sub hmK]
  rw [c2] at s2; rw [c3] at s3; rw [c4] at s4; rw [c5] at s5
  push_cast at s1 s2 s3 s4 s5
  have hr1a : 3 * (a₁ : ℝ) ≤ K := by exact_mod_cast (by omega : 3 * a₁ ≤ K)
  have hr1b : (K : ℝ) ≤ 3 * a₁ + 2 := by exact_mod_cast (by omega : K ≤ 3 * a₁ + 2)
  have hr2a : 2 * (a₂ : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * a₂ ≤ m)
  have hr2b : (m : ℝ) ≤ 2 * a₂ + 1 := by exact_mod_cast (by omega : m ≤ 2 * a₂ + 1)
  have hr3a : 2 * (a₃ : ℝ) ≤ K := by exact_mod_cast (by omega : 2 * a₃ ≤ K)
  have hr3b : (K : ℝ) ≤ 2 * a₃ + 1 := by exact_mod_cast (by omega : K ≤ 2 * a₃ + 1)
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hKR : (m : ℝ) ≤ K := by exact_mod_cast hmK
  -- Express the sum of the 5 piece upper bounds as `(7/12) K² + (3/4) m²` plus remainder squares + linear terms
  set r₁ : ℝ := (K : ℝ) - 3 * a₁
  set r₂ : ℝ := (m : ℝ) - 2 * a₂
  set r₃ : ℝ := (K : ℝ) - 2 * a₃
  have hident :
      (a₁ : ℝ) * (2 * m) - 0 * ((a₁ : ℝ) * 1 + (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2) +
      (((a₂ : ℝ) - a₁) * (2 * m + K + 1) - 3 * (((a₂ : ℝ) - a₁) * ((a₁ : ℝ) + 1) + ((a₂ : ℝ) - a₁) * ((a₂ : ℝ) - a₁ - 1) / 2)) +
      (((a₃ : ℝ) - a₂) * (m + K + 1) - 1 * (((a₃ : ℝ) - a₂) * ((a₂ : ℝ) + 1) + ((a₃ : ℝ) - a₂) * ((a₃ : ℝ) - a₂ - 1) / 2)) +
      (((m : ℝ) - a₃) * (m + 2 * K + 2) - 3 * (((m : ℝ) - a₃) * ((a₃ : ℝ) + 1) + ((m : ℝ) - a₃) * ((m : ℝ) - a₃ - 1) / 2)) +
      (((K : ℝ) - m) * (2 * K + 2) - 2 * (((K : ℝ) - m) * ((m : ℝ) + 1) + ((K : ℝ) - m) * ((K : ℝ) - m - 1) / 2)) =
      7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 +
      r₁ ^ 2 / 6 - r₂ ^ 2 / 4 + r₃ ^ 2 / 4 +
      (K : ℝ) - (m : ℝ) / 2 + (a₁ : ℝ) / 2 - (a₂ : ℝ) := by
    dsimp only [r₁, r₂, r₃]; ring
  have hquad : r₁ ^ 2 / 6 - r₂ ^ 2 / 4 + r₃ ^ 2 / 4 ≤ 2 := by
    have hr1_0 : 0 ≤ r₁ := by dsimp [r₁]; linarith only [hr1a]
    have hr1_2 : r₁ ≤ 2 := by dsimp [r₁]; linarith only [hr1b]
    have hr3_0 : 0 ≤ r₃ := by dsimp [r₃]; linarith only [hr3a]
    have hr3_1 : r₃ ≤ 1 := by dsimp [r₃]; linarith only [hr3b]
    have h1 : r₁ ^ 2 ≤ 4 := by nlinarith only [hr1_0, hr1_2]
    have h2 : 0 ≤ r₂ ^ 2 := sq_nonneg r₂
    have h3 : r₃ ^ 2 ≤ 1 := by nlinarith only [hr3_0, hr3_1]
    linarith only [h1, h2, h3]
  have ha1_le_K : (a₁ : ℝ) ≤ K := by exact_mod_cast (by omega : a₁ ≤ K)
  have ha2_nn : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
  have hlin : (K : ℝ) - (m : ℝ) / 2 + (a₁ : ℝ) / 2 - (a₂ : ℝ) ≤ 2 * (K : ℝ) := by
    linarith only [hmR, hKR, ha1_le_K, ha2_nn]
  linarith only [s1, s2, s3, s4, s5, hident, hquad, hlin]

/-! ## Abel summation and small-prime bounds -/

theorem large_primes_le {ε C : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + ε) * x + C)
    {m K : ℕ} (hmK : m ≤ K) (hK3m : 2 * K ≤ 3 * m) :
    ∑ q ∈ (range (K + 1)).filter Nat.Prime, (eLarge2 m K q : ℝ) * Real.log q ≤
      C * (2 * m) + (1 + ε) * (7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 + 2 * (K : ℝ) + 10) := by
  have e1 : ∑ q ∈ (range (K + 1)).filter Nat.Prime, (eLarge2 m K q : ℝ) * Real.log q =
      ∑ n ∈ range (K + 1), (if n.Prime then Real.log n else 0) * (eLarge2 m K n : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => by split_ifs <;> ring
  have hle := Zeta3.abel_le (fun n => if n.Prime then Real.log n else 0) (Zeta3.bseq C ε)
    (fun n => (eLarge2 m K n : ℝ)) K
    (fun n _ => by exact_mod_cast eLarge2_anti m K (Nat.le_succ n))
    (Nat.cast_nonneg _)
    (fun n _ => by
      rw [Zeta3.sum_bseq, ← Zeta3.theta_nat_eq]
      linarith [hC n (Nat.cast_nonneg n)])
  beta_reduce at hle
  rw [Zeta3.sum_bseq_mul] at hle
  have e2 : ∑ n ∈ range K, (eLarge2 m K (n + 1) : ℝ) =
      ∑ n ∈ Ico 1 (K + 1), (eLarge2 m K n : ℝ) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun n _ => by rw [add_comm]
  rw [e2] at hle
  have hF0 : (eLarge2 m K 0 : ℝ) ≤ 2 * m := by exact_mod_cast eLarge2_le_P1 m K 0
  have hS := sum_eLarge2_le hmK hK3m
  rw [e1]
  refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left hF0 hC0)
    (mul_le_mul_of_nonneg_left hS (by linarith)))

theorem Eexp2_log_le {m K q : ℕ} (hK1 : 1 ≤ K) (hq : q.Prime) (hqK : q ≤ K) :
    (Eexp2 m K q : ℝ) * Real.log q ≤ (eLarge2 m K q : ℝ) * Real.log q +
      (if q ≤ Nat.sqrt K then 2 * (m : ℝ) * Real.log K else 0) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hF : 0 ≤ (eLarge2 m K q : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg _) hlogq
  by_cases h2 : q * q ≤ K
  · have hE : Eexp2 m K q = eSmall2 m K q := by
      rw [Eexp2, if_neg (by omega), if_pos h2]
    have hsq : q ≤ Nat.sqrt K := Nat.le_sqrt.mpr h2
    rw [hE, if_pos hsq, eSmall2]
    have hL : (Nat.log q K : ℝ) * Real.log q ≤ Real.log K := by
      have h := Nat.pow_log_le_self q (by omega : K ≠ 0)
      have h' : (q : ℝ) ^ Nat.log q K ≤ (K : ℝ) := by exact_mod_cast h
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) h'
    have hmul := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
    push_cast
    linarith
  · have hE : Eexp2 m K q = eLarge2 m K q := by
      rw [Eexp2, if_neg (by omega), if_neg h2]
    rw [hE]
    have hnn : 0 ≤ (if q ≤ Nat.sqrt K then 2 * (m : ℝ) * Real.log K else 0) := by
      split_ifs <;> positivity
    linarith

theorem log_Drat_le {m K : ℕ} (hK1 : 1 ≤ K) :
    Real.log (Drat m K : ℝ) ≤
      (∑ q ∈ (range (K + 1)).filter Nat.Prime, (eLarge2 m K q : ℝ) * Real.log q) +
      ((Nat.sqrt K : ℝ) + 2) * (2 * (m : ℝ) * Real.log K) - (V2 m : ℝ) * Real.log 2 := by
  have hDodd_pos : (0 : ℝ) < (Dodd m K : ℝ) := by exact_mod_cast Dodd_pos m K
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ)) :=
    zpow_pos (by norm_num) _
  have hcast : (Drat m K : ℝ) =
      (Dodd m K : ℝ) * (2 : ℝ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ)) := by
    unfold Drat; push_cast; rfl
  rw [hcast, Real.log_mul hDodd_pos.ne' h2pow_pos.ne', Real.log_zpow]
  have hlogDodd : Real.log (Dodd m K : ℝ) =
      ∑ q ∈ ((range (K + 1)).filter Nat.Prime).erase 2, (Eexp2 m K q : ℝ) * Real.log q := by
    unfold Dodd
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun q _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      have hp := (mem_filter.mp (mem_of_mem_erase hq)).2.pos
      positivity
  rw [hlogDodd]
  have hodd_le_all :
      ∑ q ∈ ((range (K + 1)).filter Nat.Prime).erase 2, (Eexp2 m K q : ℝ) * Real.log q ≤
      ∑ q ∈ (range (K + 1)).filter Nat.Prime, (Eexp2 m K q : ℝ) * Real.log q := by
    refine sum_le_sum_of_subset_of_nonneg (erase_subset 2 _) fun q hq _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.one_lt.le))
  have hsplit : ∑ q ∈ (range (K + 1)).filter Nat.Prime, (Eexp2 m K q : ℝ) * Real.log q ≤
      (∑ q ∈ (range (K + 1)).filter Nat.Prime, (eLarge2 m K q : ℝ) * Real.log q) +
      ∑ q ∈ (range (K + 1)).filter Nat.Prime, (if q ≤ Nat.sqrt K then 2 * (m : ℝ) * Real.log K else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hqm := mem_filter.mp hq
    exact Eexp2_log_le hK1 hqm.2 (by have := mem_range.mp hqm.1; omega)
  have hsmall_sum :
      ∑ q ∈ (range (K + 1)).filter Nat.Prime, (if q ≤ Nat.sqrt K then 2 * (m : ℝ) * Real.log K else 0) ≤
      ((Nat.sqrt K : ℝ) + 1) * (2 * (m : ℝ) * Real.log K) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : ((range (K + 1)).filter Nat.Prime).filter (fun q => q ≤ Nat.sqrt K) ⊆
        range (Nat.sqrt K + 1) := by
      intro q hq; simp only [mem_filter, mem_range] at hq ⊢; omega
    have hcard := (card_le_card hsub).trans (by rw [card_range])
    exact_mod_cast hcard
  have h2log : (2 * (m : ℝ) * (Nat.log 2 K : ℝ)) * Real.log 2 ≤ 2 * (m : ℝ) * Real.log K := by
    have h := Nat.pow_log_le_self 2 (by omega : K ≠ 0)
    have h' : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by exact_mod_cast h
    have hL : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log K := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h'
    have hmul := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
    linarith
  have hzpow_cast : ((((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ) : ℤ) : ℝ) * Real.log 2 =
      (2 * (m : ℝ) * (Nat.log 2 K : ℝ)) * Real.log 2 - (V2 m : ℝ) * Real.log 2 := by
    push_cast; ring
  rw [hzpow_cast]
  linarith [hodd_le_all, hsplit, hsmall_sum, h2log]

/-- Small-prime error is `o(m²)`: for any shape `(m₀, K₀)` and `δ > 0`,
`((√(K₀ p) + 2) * (2 (m₀ p) log(K₀ p))) ≤ δ (m₀ p)²` for all large `p`. -/
theorem small_primes_o_m2 (s : Shape) (hm0 : 0 < s.m0) (hK0 : 0 < s.K0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop,
      ((Nat.sqrt (s.K0 * p) : ℝ) + 2) * (2 * ((s.m0 * p : ℕ) : ℝ) * Real.log ((s.K0 * p : ℕ) : ℝ)) ≤
        δ * ((s.m0 * p : ℕ) : ℝ) ^ 2 := by
  have hm0R : (0 : ℝ) < s.m0 := Nat.cast_pos.mpr hm0
  have hK0R : (0 : ℝ) < s.K0 := Nat.cast_pos.mpr hK0
  set T : ℝ := max 1 (24 * (s.K0 : ℝ) / (δ * (s.m0 : ℝ)))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTδ : 24 * (s.K0 : ℝ) / (δ * (s.m0 : ℝ)) ≤ T := le_max_right _ _
  filter_upwards [eventually_ge_atTop (⌈T ^ 4⌉₊ + 1)] with p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpT : T ^ 4 ≤ (p : ℝ) := by
    have h1 := Nat.le_ceil (T ^ 4)
    have h2 : ((⌈T ^ 4⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈T ^ 4⌉₊ ≤ p)
    linarith
  set x : ℝ := ((s.K0 * p : ℕ) : ℝ)
  have hx_eq : x = (s.K0 : ℝ) * (p : ℝ) := by dsimp [x]; push_cast; rfl
  have hx0 : 0 ≤ x := by positivity
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ s.K0 := by exact_mod_cast hK0
    rw [hx_eq]; nlinarith
  have hxT : T ^ 4 ≤ x := by
    have : (1 : ℝ) ≤ s.K0 := by exact_mod_cast hK0
    rw [hx_eq]; nlinarith
  set t : ℝ := x ^ (((4 : ℕ) : ℝ)⁻¹)
  have ht4 : t ^ 4 = x := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hTt : T ≤ t := by
    have := Real.rpow_le_rpow (by positivity) hxT (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at this
  have ht1 : 1 ≤ t := hT1.trans hTt
  have htδ : 24 * (s.K0 : ℝ) ≤ δ * (s.m0 : ℝ) * t := by
    have := hTδ.trans hTt
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hlog : Real.log x ≤ 4 * t := by
    have := Real.log_le_rpow_div hx0 (by positivity : (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹)
    rw [div_inv_eq_mul] at this
    have ht_eq : x ^ ((4 : ℕ) : ℝ)⁻¹ = t := rfl
    rw [ht_eq] at this
    push_cast at this
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsq : (Nat.sqrt (s.K0 * p) : ℝ) ≤ t ^ 2 := by
    have h1 : ((Nat.sqrt (s.K0 * p) : ℕ) : ℝ) ^ 2 ≤ x := by
      have h' : (((Nat.sqrt (s.K0 * p)) ^ 2 : ℕ) : ℝ) ≤ ((s.K0 * p : ℕ) : ℝ) := by
        exact_mod_cast Nat.sqrt_le' (s.K0 * p)
      push_cast at h'
      simpa [x] using h'
    have h2 : ((Nat.sqrt (s.K0 * p) : ℕ) : ℝ) ^ 2 ≤ (t ^ 2) ^ 2 := by
      rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, ht4]; exact h1
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp h2
  have hm_eq : ((s.m0 * p : ℕ) : ℝ) = (s.m0 : ℝ) * (p : ℝ) := by push_cast; rfl
  rw [hm_eq]
  calc ((Nat.sqrt (s.K0 * p) : ℝ) + 2) * (2 * ((s.m0 : ℝ) * p) * Real.log x)
      ≤ (3 * t ^ 2) * (2 * ((s.m0 : ℝ) * p) * (4 * t)) := by
        apply mul_le_mul (by nlinarith) (by gcongr) (mul_nonneg (by positivity) hlog0) (by positivity)
    _ = (24 * (s.K0 : ℝ)) * ((s.m0 : ℝ) * p * t ^ 3 / (s.K0 : ℝ)) := by field_simp [hK0R.ne']; ring
    _ ≤ (δ * (s.m0 : ℝ) * t) * ((s.m0 : ℝ) * p * t ^ 3 / (s.K0 : ℝ)) := by gcongr
    _ = δ * ((s.m0 : ℝ) ^ 2 * p * (t ^ 4 / (s.K0 : ℝ))) := by ring
    _ = δ * ((s.m0 : ℝ) * p) ^ 2 := by rw [ht4, hx_eq]; field_simp [hK0R.ne']

/-! ## General `DenomBound` theorem and unconditional Theorem A(1) -/

/-- **Lemma 3.3(2) at `α = 2`**: for every shape `(m₀, K₀)` with `0 < m₀ ≤ K₀` and
`2 K₀ ≤ 3 m₀`, `DenomBound s ((7/12) (K₀/m₀)² + 3/4 - (log 2)/6)`. -/
theorem denomBound_general (s : Shape) (hm0 : 0 < s.m0) (hmK0 : s.m0 ≤ s.K0) (hK3m0 : 2 * s.K0 ≤ 3 * s.m0) :
    DenomBound s (7 / 12 * ((s.K0 : ℝ) / s.m0) ^ 2 + 3 / 4 - Real.log 2 / 6) := by
  intro ε hε
  set κ : ℝ := (s.K0 : ℝ) / s.m0
  set A : ℝ := 7 / 12 * κ ^ 2 + 3 / 4
  have hApos : 0 < A := by dsimp [A]; positivity
  have hm0R : (0 : ℝ) < s.m0 := Nat.cast_pos.mpr hm0
  have hK0 : 0 < s.K0 := lt_of_lt_of_le hm0 hmK0
  set δ : ℝ := ε / (4 * A)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC0, hC⟩ := Zeta3.theta_le_lin hδ
  set Llin : ℝ := 2 * C + (1 + δ) * (2 * κ + 10) + Real.log 2 / 2
  have hLlin_nn : 0 ≤ Llin := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hκ0 : 0 ≤ κ := by positivity
    dsimp [Llin]; positivity
  obtain ⟨P0, hP0⟩ := exists_nat_gt (max (2 * Llin / ε + 1) 1)
  filter_upwards [small_primes_o_m2 s hm0 hK0 (δ := ε / 4) (by positivity), eventually_ge_atTop P0]
    with p hsmall hp _hprime
  have hp_gt : max (2 * Llin / ε + 1) 1 < (p : ℝ) := lt_of_lt_of_le hP0 (Nat.cast_le.mpr hp)
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    have : 1 < p := by exact_mod_cast this
    omega
  set m : ℕ := s.m0 * p
  set K : ℕ := s.K0 * p
  have hm_pos : 0 < m := Nat.mul_pos hm0 (by omega)
  have hmK : m ≤ K := Nat.mul_le_mul_right p hmK0
  have hK1 : 1 ≤ K := le_trans hm_pos hmK
  have hK3m : 2 * K ≤ 3 * m := by
    have := Nat.mul_le_mul_right p hK3m0; dsimp [m, K]; linarith
  refine ⟨(Drat m K : ℝ), Drat_pos m K, ?_, fun c₁ c₂ c₃ u => Drat_mul_Ndet_int hmK c₁ c₂ c₃ u⟩
  have hlogD := log_Drat_le (m := m) (K := K) hK1
  have hlarge := large_primes_le hδ.le hC0 hC hmK hK3m
  have hV2 := V2_ge_real m
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hV2_mul : ((m : ℝ) ^ 2 / 6 - (m : ℝ) / 2) * Real.log 2 ≤ (V2 m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hV2 hlog2_pos
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hKm : (K : ℝ) = κ * (m : ℝ) := by
    dsimp [K, m, κ]; push_cast; field_simp [hm0R.ne']
  have hA_eq : 7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 = A * (m : ℝ) ^ 2 := by
    rw [hKm]; dsimp [A]; ring
  have hδA : δ * A = ε / 4 := by dsimp [δ]; field_simp [hApos.ne']
  have hm_ge_p : (p : ℝ) ≤ m := by
    have : p ≤ s.m0 * p := Nat.le_mul_of_pos_left p hm0
    exact_mod_cast this
  have hlin_bound : Llin * (m : ℝ) ≤ (ε / 2) * (m : ℝ) ^ 2 := by
    have h1 : 2 * Llin / ε ≤ (m : ℝ) := by
      have := lt_of_le_of_lt (le_max_left _ _) hp_gt
      linarith
    have h2 : Llin ≤ (ε / 2) * (m : ℝ) := by
      have := (div_le_iff₀ hε).mp h1; linarith
    nlinarith
  have h10_le : (1 + δ) * (2 * (K : ℝ) + 10) ≤ (1 + δ) * (2 * κ + 10) * (m : ℝ) := by
    rw [hKm]
    have : 2 * (κ * (m : ℝ)) + 10 ≤ (2 * κ + 10) * (m : ℝ) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + δ by linarith)
    linarith
  have hcomb :
      C * (2 * (m : ℝ)) + (1 + δ) * (7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 + 2 * (K : ℝ) + 10) +
      ((Nat.sqrt K : ℝ) + 2) * (2 * (m : ℝ) * Real.log K) -
      ((m : ℝ) ^ 2 / 6 - (m : ℝ) / 2) * Real.log 2 ≤
      (A - Real.log 2 / 6 + ε) * (m : ℝ) ^ 2 := by
    have hstep1 : (1 + δ) * (7 / 12 * (K : ℝ) ^ 2 + 3 / 4 * (m : ℝ) ^ 2 + 2 * (K : ℝ) + 10) =
        A * (m : ℝ) ^ 2 + (δ * A) * (m : ℝ) ^ 2 + (1 + δ) * (2 * (K : ℝ) + 10) := by
      rw [hA_eq]; ring
    rw [hstep1, hδA]
    have hLlin_eq : C * (2 * (m : ℝ)) + (1 + δ) * (2 * κ + 10) * (m : ℝ) + (m : ℝ) / 2 * Real.log 2 =
        Llin * (m : ℝ) := by dsimp [Llin]; ring
    linarith [h10_le, hsmall, hlin_bound, hLlin_eq]
  linarith [hlogD, hlarge, hV2_mul, hcomb]

theorem denomBound_mono {s : Shape} {c₁ c₂ : ℝ} (h : DenomBound s c₁) (hle : c₁ ≤ c₂) :
    DenomBound s c₂ := by
  intro ε hε
  filter_upwards [h ε hε] with p hp hprime
  obtain ⟨D, hDpos, hlog, hint⟩ := hp hprime
  refine ⟨D, hDpos, le_trans hlog (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), hint⟩

/-- **Unconditional `DenomBound` for shape `(6, 7)`** (`c_den = 1.42846`). -/
theorem denom67 : DenomBound shape67 (142846 / 100000) := by
  refine denomBound_mono (denomBound_general shape67 (by decide) (by decide) (by decide)) ?_
  have hlog2 : (Frost.L2lo : ℝ) ≤ Real.log 2 := Frost.log_two_mem.1
  unfold Frost.L2lo at hlog2
  dsimp [shape67]
  norm_num at hlog2 ⊢
  linarith

/-- **Unconditional `DenomBound` for shape `(7, 8)`** (`c_den = 1.39639`). -/
theorem denom78 : DenomBound shape78 (139639 / 100000) := by
  refine denomBound_mono (denomBound_general shape78 (by decide) (by decide) (by decide)) ?_
  have hlog2 : (Frost.L2lo : ℝ) ≤ Real.log 2 := Frost.log_two_mem.1
  unfold Frost.L2lo at hlog2
  dsimp [shape78]
  norm_num at hlog2 ⊢
  linarith

end FourNum.Denom

namespace FourNum

/-- **Theorem A(1), qualitative part — UNCONDITIONAL:**
the four numbers `1, log 2, (log 2)², π²` are linearly independent over `ℚ`.

Every component (`NonVanishing`, `AnalyticBound` via log-gas + kernel-checked Frostman
certificates, and `DenomBound` via 2-adic vanishing + prime clearing + PNT) is formally
proved in Lean 4 with zero `sorry`, zero `native_decide`, and only standard axioms. -/
theorem linearIndependent_one_log2_log2sq_pisq_unconditional :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] :=
  linearIndependent_of_D ⟨Denom.denom67, Denom.denom78⟩

end FourNum
