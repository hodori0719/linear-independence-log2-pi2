module

public import Mathlib
public import HexagonProofs.DBval

@[expose] public section

/-!
# Lemma 2.4: the size of the clearing integer

For `N = p`, `m = 8p`, `K = 9p` we show `log Δ_{p,8p} ≤ (κA + ε) (8p)²` for all large `p`, where
`κA = 885/384`, i.e. `κA (8p)² = (295/2) p²`.

* `e_q = eLarge p (8p) q` is a nonincreasing function of `q` (`eLarge_anti`), with
  `∑_{n=1}^{9p} e_n ≤ (295/2) p² + 3p + 1` (`sum_eLarge_le`; this is `m² ∫ f_γ` at `γ = 1/8`).
* Abel summation (`abel_le`) and the prime number theorem `θ(x) ≤ (1 + ε) x + C`
  (`Chebyshev.tendsto_theta_div_atTop` in Mathlib) give
  `∑_{q ≤ 9p} e_q log q ≤ (1 + ε) ∑_n e_n + O_ε(p)`.
* The primes `q ≤ max(2, √K)` contribute `O(p^{3/2} log p) = o(p²)` (`small_le`).
-/

namespace Zeta3

open Finset Filter

/-! ## `e_q` as a function of `q` -/

theorem sum_max_cq (n m : ℕ) : ∑ k ∈ range m, max (cq n k) 2 = 2 * m + (m - 2 * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold cq
    split_ifs <;> omega

theorem sum_cq (n m : ℕ) : ∑ k ∈ range m, cq n k = 2 * (m - n) + (m - 2 * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold cq
    split_ifs <;> omega

theorem eLarge_eq (N m n : ℕ) : eLarge N m n = min (3 * m) (min (nBad N m n + (2 * m + (m - 2 * n)))
    (3 * nBad N m n + (2 * (m - n) + (m - 2 * n)))) := by
  rw [eLarge, sum_max_cq, sum_cq]

theorem eLarge_anti (N m : ℕ) {n n' : ℕ} (h : n ≤ n') : eLarge N m n' ≤ eLarge N m n := by
  have hB : nBad N m n' ≤ nBad N m n := by
    unfold nBad
    omega
  rw [eLarge_eq, eLarge_eq]
  exact min_le_min le_rfl (min_le_min (by omega) (by omega))

/-! ## The five linear pieces (`N = p`, `m = 8p`) -/

theorem eLarge_le_P1 (p n : ℕ) : eLarge p (8 * p) n ≤ 24 * p := by
  rw [eLarge_eq]
  omega

theorem eLarge_le_P2 (p n : ℕ) (h1 : p + 1 ≤ n) (h2 : n ≤ 4 * p) :
    eLarge p (8 * p) n + 3 * n ≤ 33 * p + 1 := by
  rw [eLarge_eq, nBad]
  omega

theorem eLarge_le_P3 (p n : ℕ) (h1 : 4 * p ≤ n) (h2 : n ≤ 8 * p) :
    eLarge p (8 * p) n + n ≤ 25 * p + 1 := by
  rw [eLarge_eq, nBad]
  omega

theorem eLarge_le_P4 (p n : ℕ) (h1 : 4 * p ≤ n) (h2 : n ≤ 8 * p) :
    eLarge p (8 * p) n + 5 * n ≤ 43 * p + 3 := by
  rw [eLarge_eq, nBad]
  omega

theorem eLarge_le_P5 (p n : ℕ) (h1 : 8 * p ≤ n) (h2 : n ≤ 9 * p + 1) :
    eLarge p (8 * p) n + 3 * n ≤ 27 * p + 3 := by
  rw [eLarge_eq, nBad]
  omega

theorem sum_Ico_lin (a L : ℕ) (α β : ℝ) :
    ∑ n ∈ Ico a (a + L), (α - β * n) = L * α - β * (L * a + L * (L - 1) / 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    push_cast
    ring

theorem piece_le (F : ℕ → ℕ) (a b L : ℕ) (hb : b = a + L) (α β : ℝ)
    (h : ∀ n, a ≤ n → n < b → (F n : ℝ) ≤ α - β * n) :
    ∑ n ∈ Ico a b, (F n : ℝ) ≤ L * α - β * (L * a + L * (L - 1) / 2) := by
  subst hb
  rw [← sum_Ico_lin]
  exact sum_le_sum fun n hn => h n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2

/-- `∑_{n=1}^{9p} e_n ≤ (295/2) p² + 3p + 1`, where `295/2 = 64 · 885/384`. -/
theorem sum_eLarge_le (p : ℕ) :
    ∑ n ∈ Ico 1 (9 * p + 1), (eLarge p (8 * p) n : ℝ) ≤ 295 / 2 * (p : ℝ) ^ 2 + 3 * p + 1 := by
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, 2 * h ≤ p ∧ p ≤ 2 * h + 1 := ⟨p / 2, by omega, by omega⟩
  rw [← sum_Ico_consecutive _ (show 1 ≤ 3 * p + 1 by omega) (show 3 * p + 1 ≤ 9 * p + 1 by omega),
    ← sum_Ico_consecutive _ (show 3 * p + 1 ≤ 4 * p + 1 by omega)
      (show 4 * p + 1 ≤ 9 * p + 1 by omega),
    ← sum_Ico_consecutive _ (show 4 * p + 1 ≤ 4 * p + h + 1 by omega)
      (show 4 * p + h + 1 ≤ 9 * p + 1 by omega),
    ← sum_Ico_consecutive _ (show 4 * p + h + 1 ≤ 8 * p + 1 by omega)
      (show 8 * p + 1 ≤ 9 * p + 1 by omega)]
  have s1 := piece_le (eLarge p (8 * p)) 1 (3 * p + 1) (3 * p) (by ring) (24 * p) 0 fun n _ _ => by
    have := eLarge_le_P1 p n
    have h' : ((eLarge p (8 * p) n : ℕ) : ℝ) ≤ 24 * (p : ℝ) := by exact_mod_cast this
    linarith
  have s2 := piece_le (eLarge p (8 * p)) (3 * p + 1) (4 * p + 1) p (by ring) (33 * p + 1) 3
    fun n hn1 hn2 => by
      have := eLarge_le_P2 p n (by omega) (by omega)
      have h' : ((eLarge p (8 * p) n : ℕ) : ℝ) + 3 * (n : ℝ) ≤ 33 * (p : ℝ) + 1 := by
        exact_mod_cast this
      linarith
  have s3 := piece_le (eLarge p (8 * p)) (4 * p + 1) (4 * p + h + 1) h (by ring) (25 * p + 1) 1
    fun n hn1 hn2 => by
      have := eLarge_le_P3 p n (by omega) (by omega)
      have h' : ((eLarge p (8 * p) n : ℕ) : ℝ) + (n : ℝ) ≤ 25 * (p : ℝ) + 1 := by
        exact_mod_cast this
      linarith
  have s4 := piece_le (eLarge p (8 * p)) (4 * p + h + 1) (8 * p + 1) (4 * p - h) (by omega)
    (43 * p + 3) 5 fun n hn1 hn2 => by
      have := eLarge_le_P4 p n (by omega) (by omega)
      have h' : ((eLarge p (8 * p) n : ℕ) : ℝ) + 5 * (n : ℝ) ≤ 43 * (p : ℝ) + 3 := by
        exact_mod_cast this
      linarith
  have s5 := piece_le (eLarge p (8 * p)) (8 * p + 1) (9 * p + 1) p (by ring) (27 * p + 3) 3
    fun n hn1 hn2 => by
      have := eLarge_le_P5 p n (by omega) (by omega)
      have h' : ((eLarge p (8 * p) n : ℕ) : ℝ) + 3 * (n : ℝ) ≤ 27 * (p : ℝ) + 3 := by
        exact_mod_cast this
      linarith
  have c4 : ((4 * p - h : ℕ) : ℝ) = 4 * (p : ℝ) - h := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [c4] at s4
  push_cast at s1 s2 s3 s4 s5
  have hr1 : (2 * h : ℝ) ≤ p := by exact_mod_cast h1
  have hr2 : (p : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hr2)]

/-! ## Abel summation -/

theorem abel_identity (a F : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range (K + 1), a n * F n =
      ∑ n ∈ range K, (∑ j ∈ range (n + 1), a j) * (F n - F (n + 1)) +
        (∑ j ∈ range (K + 1), a j) * F K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ (fun n => a n * F n) (K + 1), ih,
      sum_range_succ (fun n => (∑ j ∈ range (n + 1), a j) * (F n - F (n + 1))) K,
      sum_range_succ a (K + 1)]
    ring

theorem abel_le (a b F : ℕ → ℝ) (K : ℕ) (hF : ∀ n < K, F (n + 1) ≤ F n) (hFK : 0 ≤ F K)
    (hab : ∀ n ≤ K, ∑ j ∈ range (n + 1), a j ≤ ∑ j ∈ range (n + 1), b j) :
    ∑ n ∈ range (K + 1), a n * F n ≤ ∑ n ∈ range (K + 1), b n * F n := by
  rw [abel_identity a F K, abel_identity b F K]
  refine add_le_add (sum_le_sum fun n hn => ?_) (mul_le_mul_of_nonneg_right (hab K le_rfl) hFK)
  have hn' := mem_range.mp hn
  exact mul_le_mul_of_nonneg_right (hab n hn'.le) (sub_nonneg.mpr (hF n hn'))

/-- The comparison sequence: partial sums `C + (1 + ε) n`. -/
def bseq (C ε : ℝ) : ℕ → ℝ
  | 0 => C
  | _ + 1 => 1 + ε

theorem sum_bseq (C ε : ℝ) (n : ℕ) : ∑ j ∈ range (n + 1), bseq C ε j = C + (1 + ε) * n := by
  induction n with
  | zero => simp [bseq]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [bseq]
    push_cast
    ring

theorem sum_bseq_mul (C ε : ℝ) (F : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range (K + 1), bseq C ε n * F n = C * F 0 + (1 + ε) * ∑ n ∈ range K, F (n + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [bseq]
  ring

/-! ## The prime number theorem -/

theorem theta_le_lin {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + ε) * x + C := by
  have h := (tendsto_order.1 Chebyshev.tendsto_theta_div_atTop).2 (1 + ε) (by linarith)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp h
  refine ⟨Chebyshev.theta (max x0 1), Chebyshev.theta_nonneg _, fun x hx => ?_⟩
  have hC := Chebyshev.theta_nonneg (max x0 1)
  by_cases hxl : max x0 1 ≤ x
  · have hpos : 0 < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hxl)
    have := hx0 x ((le_max_left _ _).trans hxl)
    rw [div_lt_iff₀ hpos] at this
    linarith
  · have := Chebyshev.theta_mono (not_le.mp hxl).le
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) hx
    linarith

theorem theta_nat_eq (n : ℕ) :
    Chebyshev.theta n = ∑ j ∈ range (n + 1), (if j.Prime then Real.log j else 0) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_filter]
  rfl

/-- The primes `q ≤ 9p`, weighted by `e_q log q`. -/
theorem large_le {ε C : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + ε) * x + C) (p : ℕ) :
    ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime, (eLarge p (8 * p) q : ℝ) * Real.log q ≤
      C * (24 * p) + (1 + ε) * (295 / 2 * (p : ℝ) ^ 2 + 3 * p + 1) := by
  have e1 : ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime, (eLarge p (8 * p) q : ℝ) * Real.log q =
      ∑ n ∈ range (9 * p + 1), (if n.Prime then Real.log n else 0) * (eLarge p (8 * p) n : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hle := abel_le (fun n => if n.Prime then Real.log n else 0) (bseq C ε)
    (fun n => (eLarge p (8 * p) n : ℝ)) (9 * p)
    (fun n _ => by exact_mod_cast eLarge_anti p (8 * p) (Nat.le_succ n))
    (Nat.cast_nonneg _)
    (fun n _ => by
      rw [sum_bseq, ← theta_nat_eq]
      linarith [hC n (Nat.cast_nonneg n)])
  beta_reduce at hle
  rw [sum_bseq_mul] at hle
  have e2 : ∑ n ∈ range (9 * p), (eLarge p (8 * p) (n + 1) : ℝ) =
      ∑ n ∈ Ico 1 (9 * p + 1), (eLarge p (8 * p) n : ℝ) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun n _ => by rw [add_comm]
  rw [e2] at hle
  have hF0 : (eLarge p (8 * p) 0 : ℝ) ≤ 24 * p := by exact_mod_cast eLarge_le_P1 p 0
  have hS := sum_eLarge_le p
  rw [e1]
  refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left hF0 hC0)
    (mul_le_mul_of_nonneg_left hS (by linarith)))

/-! ## The small primes -/

theorem Eexp_log_le (p q : ℕ) (hq : q.Prime) (hqK : q < 9 * p + 1) :
    (Eexp p (8 * p) q : ℝ) * Real.log q ≤ (eLarge p (8 * p) q : ℝ) * Real.log q +
      (if q ≤ Nat.sqrt (9 * p) ∨ q = 2 then 32 * (p : ℝ) * Real.log (9 * p) else 0) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have hq2 := hq.two_le
  have hp : 1 ≤ p := by omega
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog9 : 0 ≤ Real.log (9 * p) := Real.log_nonneg (by linarith)
  have hF : 0 ≤ (eLarge p (8 * p) q : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg _) hlogq
  by_cases h2 : q * q ≤ p + 8 * p ∨ q = 2
  · have hE : Eexp p (8 * p) q = eSmall p (8 * p) q := by
      rw [Eexp, ite_eq_right (by omega), ite_eq_left h2]
    have hc : q ≤ Nat.sqrt (9 * p) ∨ q = 2 := by
      rcases h2 with h2 | h2
      · exact Or.inl (Nat.le_sqrt.mpr (by omega))
      · exact Or.inr h2
    rw [hE, ite_eq_left hc, eSmall]
    have hL : (Nat.log q (p + 8 * p) : ℝ) * Real.log q ≤ Real.log (9 * p) := by
      have h := Nat.pow_log_le_self q (show p + 8 * p ≠ 0 by omega)
      have h' : (q : ℝ) ^ (Nat.log q (p + 8 * p)) ≤ 9 * (p : ℝ) := by
        have : ((q ^ Nat.log q (p + 8 * p) : ℕ) : ℝ) ≤ ((p + 8 * p : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at this
        linarith
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) h'
    have hq9 : Real.log q ≤ Real.log (9 * p) := by
      refine Real.log_le_log (by exact_mod_cast hq.pos) ?_
      have : (q : ℝ) ≤ ((9 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ 9 * p)
      push_cast at this
      exact this
    have a1 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 24 * p)
    have a2 := mul_le_mul_of_nonneg_left hq9 (by positivity : (0 : ℝ) ≤ 8 * p)
    push_cast
    nlinarith
  · have hE : Eexp p (8 * p) q = eLarge p (8 * p) q := by
      rw [Eexp, ite_eq_right (by omega), ite_eq_right h2]
    rw [hE]
    have : 0 ≤ (if q ≤ Nat.sqrt (9 * p) ∨ q = 2 then 32 * (p : ℝ) * Real.log (9 * p) else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    linarith

theorem small_sum_le (p : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime, (if q ≤ Nat.sqrt (9 * p) ∨ q = 2 then v else 0) ≤
      ((Nat.sqrt (9 * p) : ℝ) + 2) * v := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hv
  have hsub : ((range (9 * p + 1)).filter Nat.Prime).filter
      (fun q => q ≤ Nat.sqrt (9 * p) ∨ q = 2) ⊆ range (Nat.sqrt (9 * p) + 1) ∪ {2} := by
    intro q hq
    simp only [mem_filter, mem_union, mem_range, mem_singleton] at hq ⊢
    omega
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range, card_singleton] at h1
  have h2 : (((range (9 * p + 1)).filter Nat.Prime).filter
      (fun q => q ≤ Nat.sqrt (9 * p) ∨ q = 2)).card ≤ Nat.sqrt (9 * p) + 2 := by omega
  exact_mod_cast h2

/-- `(√(9p) + 2) · 32 p log(9p) = o(p²)`. -/
theorem small_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ p : ℕ in atTop,
    ((Nat.sqrt (9 * p) : ℝ) + 2) * (32 * p * Real.log (9 * p)) ≤ δ * (p : ℝ) ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (3456 / δ) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hTδ : 3456 / δ ≤ T := hT ▸ le_max_right _ _
  filter_upwards [eventually_ge_atTop (⌈T ^ 4⌉₊ + 1)] with p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpT : T ^ 4 ≤ (p : ℝ) := by
    have h1 := Nat.le_ceil (T ^ 4)
    have h2 : ((⌈T ^ 4⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈T ^ 4⌉₊ ≤ p)
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 9 * (p : ℝ) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxT : T ^ 4 ≤ x := by rw [hx]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x ^ (((4 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have ht4 : t ^ 4 = x := by rw [ht]; exact Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hTt : T ≤ t := by
    have := Real.rpow_le_rpow (by positivity) hxT (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by norm_num), ← ht] at this
  have ht1 : 1 ≤ t := hT1.trans hTt
  have ht0 : 0 ≤ t := by linarith
  have htδ : 3456 ≤ δ * t := by
    have := hTδ.trans hTt
    rw [div_le_iff₀ hδ] at this
    linarith
  have hlog : Real.log x ≤ 4 * t := by
    have := Real.log_le_rpow_div hx0 (by positivity : (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹)
    rw [div_inv_eq_mul, ← ht] at this
    push_cast at this
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by rw [hx]; linarith)
  have hs : ((Nat.sqrt (9 * p) : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : ((Nat.sqrt (9 * p) : ℕ) : ℝ) ^ 2 ≤ x := by
      have h' : (((Nat.sqrt (9 * p)) ^ 2 : ℕ) : ℝ) ≤ ((9 * p : ℕ) : ℝ) := by
        exact_mod_cast Nat.sqrt_le' (9 * p)
      push_cast at h'
      linarith
    have h2 : ((Nat.sqrt (9 * p) : ℕ) : ℝ) ^ 2 ≤ (t ^ 2) ^ 2 := by
      have : (t ^ 2) ^ 2 = x := by rw [← ht4]; ring
      rw [this]
      exact h1
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp h2
  have hp0 : (0 : ℝ) ≤ p := by positivity
  calc ((Nat.sqrt (9 * p) : ℝ) + 2) * (32 * p * Real.log x)
      ≤ (3 * t ^ 2) * (32 * p * (4 * t)) := by
        apply mul_le_mul (by nlinarith) (by gcongr) (mul_nonneg (by positivity) hlog0)
          (by positivity)
    _ = 384 * p * t ^ 3 := by ring
    _ ≤ (δ * t / 9) * p * t ^ 3 := by gcongr; linarith
    _ = δ * p * (t ^ 4 / 9) := by ring
    _ = δ * (p : ℝ) ^ 2 := by rw [ht4, hx]; ring

/-! ## Lemma 2.4 -/

/-- **Lemma 2.4** (`γ = 1/8`). -/
theorem dbsize_holds : DBsize := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := theta_le_lin (ε := ε / 8) (by positivity)
  filter_upwards [small_le hε, eventually_ge_atTop (⌈(4 + ε / 2 + 24 * C) / (44 * ε)⌉₊ + 1)]
    with p hsmall hp _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpP : (4 + ε / 2 + 24 * C) / (44 * ε) ≤ p := by
    have h1 := Nat.le_ceil ((4 + ε / 2 + 24 * C) / (44 * ε))
    have h2 : ((⌈(4 + ε / 2 + 24 * C) / (44 * ε)⌉₊ : ℕ) : ℝ) ≤ p := by
      exact_mod_cast (show ⌈(4 + ε / 2 + 24 * C) / (44 * ε)⌉₊ ≤ p by omega)
    linarith
  rw [div_le_iff₀ (by positivity)] at hpP
  have hP2 := mul_le_mul_of_nonneg_left hpP (by positivity : (0 : ℝ) ≤ p)
  have hv : 0 ≤ 32 * (p : ℝ) * Real.log (9 * p) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hL := large_le (by positivity) hC0 hC p
  have hSm := small_sum_le p _ hv
  rw [log_Delta, show p + 8 * p + 1 = 9 * p + 1 by ring]
  have hpt : ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime, (Eexp p (8 * p) q : ℝ) * Real.log q ≤
      ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime, (eLarge p (8 * p) q : ℝ) * Real.log q +
      ∑ q ∈ (range (9 * p + 1)).filter Nat.Prime,
        (if q ≤ Nat.sqrt (9 * p) ∨ q = 2 then 32 * (p : ℝ) * Real.log (9 * p) else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    simp only [mem_filter, mem_range] at hq
    exact Eexp_log_le p q hq.2 hq.1
  have hκ : (κA + ε) * ((8 * p : ℕ) : ℝ) ^ 2 = 295 / 2 * (p : ℝ) ^ 2 + 64 * ε * p ^ 2 := by
    rw [κA]
    push_cast
    ring
  rw [hκ]
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hp1), mul_nonneg hε.le (sq_nonneg (p : ℝ))]

/-- **(A)**, the denominator bound, holds unconditionally. -/
theorem denomBound_holds (c : Coeffs) : DenomBound c :=
  denomBound_of_size c dbsize_holds

/-- **Theorem 1, modulo (B)**: the linear independence of `1, π², ζ(3)` follows from the
analytic bound (B) alone. -/
theorem main_B (hanal : ∀ c : Coeffs, AnalyticBound c) :
    LinearIndependent ℚ ![(1 : ℝ), Real.pi ^ 2, zeta3] :=
  main_AB denomBound_holds hanal

end Zeta3
