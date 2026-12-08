module

public import Mathlib
public import HexagonProofs.FourNum.Defs
public import HexagonProofs.FourNum.Main
public import HexagonProofs.FourNum.NVClosed

@[expose] public section

/-!
# Log-gas reduction, part 1: series identity and `𝒩 = U_tri ℋ` linking

At `α = 2`:
* `M₀(1; P) = ∑_{n ≥ 1} 2⁻ⁿ P(n)` and `M₁(1; P) = ∑_{n ≥ 1} 2⁻ⁿ (H_{n-1} - log 2) P(n)`.
* `Nfun_Xtrue_eq_tsum`: the exact series identity (2.4) of the paper at `α = 2`.
* `Hmat`, `Utri`, `Nmat_eq_Utri_mul_Hmat`, `abs_det_Nmat_eq`: Lemma 2.1(1) linking
  `|det 𝒩^{(K)}_m| = (∏_{j < m} (j + K - m)!) |det ℋ^{(K)}_m|`.
-/

open Polynomial Finset Filter Topology

namespace FourNum.LogGas

/-! ## 1. Newton expansion of any polynomial -/

theorem poly_eq_sum_newton (P : ℝ[X]) :
    P = ∑ r ∈ range (P.natDegree + 1), C (newton P r) * binomP r := by
  set Q : ℝ[X] := P - ∑ r ∈ range (P.natDegree + 1), C (newton P r) * binomP r with hQ
  suffices h0 : Q = 0 from sub_eq_zero.mp h0
  have hdeg_binom : ∀ r : ℕ, (binomP r : ℝ[X]).natDegree ≤ r := by
    intro r
    rw [binomP]
    exact (natDegree_C_mul_le ((r.factorial : ℝ)⁻¹) (descPochhammer ℝ r)).trans
      (by simp)
  have hdegQ : Q.natDegree ≤ P.natDegree := by
    rw [hQ]
    refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    exact (natDegree_C_mul_le _ _).trans ((hdeg_binom r).trans (by
      rw [mem_range] at hr; omega))
  have hnewt : ∀ r : ℕ, newton Q r = 0 := by
    intro r
    by_cases hr : r ≤ P.natDegree
    · have hsub : Q = P + ∑ j ∈ range (P.natDegree + 1), C (-newton P j) * binomP j := by
        rw [hQ, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1; refine sum_congr rfl fun j _ => by simp [map_neg]
      have hadd : newton Q r = newton P r +
          newton (∑ j ∈ range (P.natDegree + 1), C (-newton P j) * binomP j) r := by
        rw [hsub]; simp only [newton_eq_sum, eval_add, mul_add, sum_add_distrib]
      rw [hadd, newton_sum]
      simp only [newton_C_mul, newton_binomP, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq (range (P.natDegree + 1)) r]
      simp [show r < P.natDegree + 1 by omega]
    · exact newton_eq_zero (by omega)
  have heval : ∀ n : ℕ, Q.eval (n : ℝ) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := hnewt n
      rw [newton_eq_sum, sum_range_succ] at h
      have hprev : ∑ i ∈ range n, (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * Q.eval (i : ℝ) = 0 :=
        sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), mul_zero]
      rw [hprev, zero_add, Nat.sub_self, pow_zero, Nat.choose_self] at h
      simpa using h
  by_contra hne
  have hinf : Set.Infinite {x : ℝ | Q.eval x = 0} :=
    Set.infinite_of_injective_forall_mem Nat.cast_injective heval
  have hfin : {x : ℝ | Q.eval x = 0}.Finite := by
    have : {x : ℝ | Q.eval x = 0} = (Q.roots.toFinset : Set ℝ) := by
      ext x; simp [Polynomial.mem_roots hne]
    rw [this]; exact Finset.finite_toSet _
  exact hinf hfin

/-! ## 2. Summability helpers -/

theorem summable_inv_two_pow_mul_pow (k : ℕ) :
    Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ k := by
  have h1 : Summable fun n : ℕ => ((n : ℝ) ^ k) * ((2 : ℝ)⁻¹) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem summable_inv_two_pow_mul_poly (P : ℝ[X]) :
    Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) := by
  have h : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)) =
      fun n => ∑ k ∈ range (P.natDegree + 1),
        P.coeff k * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ k) := by
    funext n
    rw [P.eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  rw [h]
  exact summable_sum fun k _ => (summable_inv_two_pow_mul_pow k).mul_left _

theorem harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [← one_div, div_le_one (by positivity)]; linarith
    linarith

theorem harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; positivity

theorem summable_inv_two_pow_mul_harmonic_poly (P : ℝ[X]) :
    Summable fun n : ℕ =>
      (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * P.eval ((n + 1 : ℕ) : ℝ) := by
  have h : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * P.eval ((n + 1 : ℕ) : ℝ)) =
      fun n => ∑ k ∈ range (P.natDegree + 1),
        P.coeff k * ((2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) := by
    funext n
    rw [P.eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  rw [h]
  refine summable_sum fun k _ => Summable.mul_left _ ?_
  refine Summable.of_norm_bounded (summable_inv_two_pow_mul_pow (k + 1)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (harmonic_cast_nonneg n), abs_of_nonneg (by positivity)]
  have hhn : (harmonic n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    (harmonic_le_nat n).trans (by push_cast; linarith)
  calc (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k
      ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k := by gcongr
    _ = (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

/-! ## 3. Series formulas for `M₀` and `M₁` at `α = 2` (`x = 1`) -/

theorem hasSum_log_two :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) (Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (2 : ℝ)⁻¹) (by norm_num)
  have hlog : -Real.log (1 - (2 : ℝ)⁻¹) = Real.log 2 := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hlog] at h
  exact h

theorem hasSum_inv_two_pow_choose (r : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (n.choose r : ℝ)) 1 := by
  induction r with
  | zero =>
    have h := hasSum_geometric_two' 1
    simpa [one_div, pow_succ] using h.congr_fun fun n => by
      simp; ring
  | succ r ih =>
    have hsum : Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (n.choose (r + 1) : ℝ) := by
      have hp := summable_inv_two_pow_mul_poly (binomP (r + 1))
      refine (summable_nat_add_iff 1).mp ?_
      refine (hp.mul_left (2 : ℝ)⁻¹).congr fun n => ?_
      rw [binomP_eval_nat, pow_succ']; ring
    set S := ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (n.choose (r + 1) : ℝ)
    have hS : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (n.choose (r + 1) : ℝ)) S :=
      hsum.hasSum
    have hshift : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2) * ((n + 1).choose (r + 1) : ℝ)) S := by
      have := (hasSum_nat_add_iff' 1).mpr hS
      simp only [Finset.sum_range_one, Nat.choose_zero_succ, Nat.cast_zero, mul_zero,
        sub_zero] at this
      exact this
    have hsplit : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2) * ((n + 1).choose (r + 1) : ℝ)) =
        fun n => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (n.choose (r + 1) : ℝ)) +
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (n.choose r : ℝ)) := by
      funext n
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']
      ring
    rw [hsplit] at hshift
    have hcomb := (hS.mul_left (2 : ℝ)⁻¹).add (ih.mul_left (2 : ℝ)⁻¹)
    have heq := hshift.unique hcomb
    have : S = 1 := by linarith
    rwa [this] at hS

theorem hasSum_m0val_one (r : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose r : ℝ)) (m0val (1 : ℝ) r) := by
  cases r with
  | zero =>
    simpa [m0val] using hasSum_inv_two_pow_choose 0
  | succ r =>
    have h := (hasSum_inv_two_pow_choose (r + 1)).add (hasSum_inv_two_pow_choose r)
    convert h using 1
    · funext n; rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    · simp [m0val]

theorem hasSum_M0_one (P : ℝ[X]) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)) (M0 (1 : ℝ) P) := by
  have h1 : HasSum (fun n : ℕ => ∑ r ∈ range (P.natDegree + 1),
      newton P r * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose r : ℝ))) (M0 (1 : ℝ) P) := by
    unfold M0
    exact hasSum_sum fun r _ => (hasSum_m0val_one r).mul_left _
  refine h1.congr_fun fun n => ?_
  symm
  have hpe : P.eval ((n + 1 : ℕ) : ℝ) =
      ∑ r ∈ range (P.natDegree + 1), newton P r * ((n + 1).choose r : ℝ) := by
    conv_lhs => rw [poly_eq_sum_newton P]
    rw [eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_mul, eval_C, binomP_eval_nat]
  rw [hpe, mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem hasSum_harmonic_choose (r : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose r : ℝ))
      (m1val (1 : ℝ) r + Real.log 2 * m0val (1 : ℝ) r) := by
  induction r with
  | zero =>
    have hsum : Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) := by
      have := summable_inv_two_pow_mul_harmonic_poly (1 : ℝ[X])
      simpa using this
    set S := ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ)
    have hS : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ)) S := hsum.hasSum
    have hshift : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2) * (harmonic (n + 1) : ℝ)) S := by
      have := (hasSum_nat_add_iff' 1).mpr hS
      simp only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, mul_zero, sub_zero] at this
      exact this
    have hsplit : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2) * (harmonic (n + 1) : ℝ)) =
        fun n => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ)) +
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) := by
      funext n
      rw [harmonic_succ]
      push_cast
      rw [pow_succ']
      ring
    rw [hsplit] at hshift
    have hcomb := (hS.mul_left (2 : ℝ)⁻¹).add (hasSum_log_two.mul_left (2 : ℝ)⁻¹)
    have heq := hshift.unique hcomb
    have hval : S = Real.log 2 := by linarith
    rw [hval] at hS
    simpa [m1val, m0val] using hS
  | succ r ih =>
    have hsum : Summable fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose (r + 1) : ℝ) := by
      have := summable_inv_two_pow_mul_harmonic_poly (binomP (r + 1))
      refine this.congr fun n => ?_
      rw [binomP_eval_nat]
    set S := ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose (r + 1) : ℝ)
    have hS : HasSum (fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose (r + 1) : ℝ)) S := hsum.hasSum
    have hshift : HasSum (fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 2) * (harmonic (n + 1) : ℝ) * ((n + 2).choose (r + 1) : ℝ)) S := by
      have := (hasSum_nat_add_iff' 1).mpr hS
      simp only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, mul_zero, zero_mul,
        sub_zero] at this
      exact this
    have hA : HasSum (fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose (r + 1) : ℝ) / ((n : ℝ) + 1)) (1 / ((r : ℝ) + 1)) := by
      have h := (hasSum_inv_two_pow_choose r).mul_left (1 / ((r : ℝ) + 1))
      rw [mul_one] at h
      refine h.congr_fun fun n => ?_
      have hch := Nat.add_one_mul_choose_eq n r
      have hch' : ((n : ℝ) + 1) * (n.choose r : ℝ) = ((n + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) := by
        exact_mod_cast hch
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      symm
      calc 1 / ((r : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) * (n.choose r : ℝ))
          = (2 : ℝ)⁻¹ ^ (n + 1) * ((n.choose r : ℝ) / ((r : ℝ) + 1)) := by ring
        _ = (2 : ℝ)⁻¹ ^ (n + 1) * (((n + 1).choose (r + 1) : ℝ) / ((n : ℝ) + 1)) := by
            congr 1; rw [div_eq_div_iff hr1 hn1]; linarith [hch']
        _ = (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose (r + 1) : ℝ) / ((n : ℝ) + 1) := by ring
    have hB : HasSum (fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose r : ℝ) / ((n : ℝ) + 1))
        (if r = 0 then Real.log 2 else 1 / (r : ℝ)) := by
      cases r with
      | zero => simpa using hasSum_log_two
      | succ r' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have h := (hasSum_inv_two_pow_choose r').mul_left (1 / ((r' : ℝ) + 1))
        rw [mul_one] at h
        refine h.congr_fun fun n => ?_
        have hch := Nat.add_one_mul_choose_eq n r'
        have hch' : ((n : ℝ) + 1) * (n.choose r' : ℝ) =
            ((n + 1).choose (r' + 1) : ℝ) * ((r' : ℝ) + 1) := by exact_mod_cast hch
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hr1 : (r' : ℝ) + 1 ≠ 0 := by positivity
        symm
        calc 1 / ((r' : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) * (n.choose r' : ℝ))
            = (2 : ℝ)⁻¹ ^ (n + 1) * ((n.choose r' : ℝ) / ((r' : ℝ) + 1)) := by ring
          _ = (2 : ℝ)⁻¹ ^ (n + 1) * (((n + 1).choose (r' + 1) : ℝ) / ((n : ℝ) + 1)) := by
              congr 1; rw [div_eq_div_iff hr1 hn1]; linarith [hch']
          _ = (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose (r' + 1) : ℝ) / ((n : ℝ) + 1) := by ring
    have hsplit : (fun n : ℕ =>
        (2 : ℝ)⁻¹ ^ (n + 2) * (harmonic (n + 1) : ℝ) * ((n + 2).choose (r + 1) : ℝ)) =
        fun n =>
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose (r + 1) : ℝ)) +
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose r : ℝ)) +
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose (r + 1) : ℝ) / ((n : ℝ) + 1)) +
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1).choose r : ℝ) / ((n : ℝ) + 1)) := by
      funext n
      rw [harmonic_succ, Nat.choose_succ_succ (n + 1) r, Nat.cast_add]
      push_cast
      rw [pow_succ']
      ring
    rw [hsplit] at hshift
    have hcomb := (((hS.mul_left (2 : ℝ)⁻¹).add (ih.mul_left (2 : ℝ)⁻¹)).add
      (hA.mul_left (2 : ℝ)⁻¹)).add (hB.mul_left (2 : ℝ)⁻¹)
    have heq := hshift.unique hcomb
    have hval : S = m1val (1 : ℝ) (r + 1) + Real.log 2 * m0val (1 : ℝ) (r + 1) := by
      cases r with
      | zero =>
        simp only [↓reduceIte, m1val, m0val, harmonic_zero, harmonic_succ] at heq ⊢
        push_cast at heq ⊢
        linarith
      | succ r' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, m1val, m0val, harmonic_succ, one_pow,
          mul_one, one_div] at heq ⊢
        push_cast at heq ⊢
        linarith
    rwa [hval] at hS

theorem hasSum_M1_one (P : ℝ[X]) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * P.eval ((n + 1 : ℕ) : ℝ))
      (M1 (1 : ℝ) P + Real.log 2 * M0 (1 : ℝ) P) := by
  have h1 : HasSum (fun n : ℕ => ∑ r ∈ range (P.natDegree + 1),
      newton P r * ((2 : ℝ)⁻¹ ^ (n + 1) * (harmonic n : ℝ) * ((n + 1).choose r : ℝ)))
      (M1 (1 : ℝ) P + Real.log 2 * M0 (1 : ℝ) P) := by
    have hsum := hasSum_sum (s := range (P.natDegree + 1)) fun r _ =>
      (hasSum_harmonic_choose r).mul_left (newton P r)
    convert hsum using 1
    unfold M1 M0
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  refine h1.congr_fun fun n => ?_
  symm
  have hpe : P.eval ((n + 1 : ℕ) : ℝ) =
      ∑ r ∈ range (P.natDegree + 1), newton P r * ((n + 1).choose r : ℝ) := by
    conv_lhs => rw [poly_eq_sum_newton P]
    rw [eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_mul, eval_C, binomP_eval_nat]
  rw [hpe, mul_sum]
  exact sum_congr rfl fun r _ => by ring

/-! ## 4. Tail identities and the exact series identity for `N_ℓ(Q; X_true)` -/

theorem hasSum_c1_tail (ℓ : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) / ((n + 1 : ℕ) + (ℓ : ℝ)))
      ((2 : ℝ) ^ ℓ * (Real.log 2 - ∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹)) := by
  have hshift := (hasSum_nat_add_iff' ℓ).mpr hasSum_log_two
  have hmul := hshift.mul_left ((2 : ℝ) ^ ℓ)
  convert hmul using 1
  · funext n
    have hp : (2 : ℝ) ^ ℓ * (2 : ℝ)⁻¹ ^ (n + ℓ + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [show n + ℓ + 1 = ℓ + (n + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    rw [← mul_div_assoc, hp]
    congr 1
    push_cast; ring
  · congr 1
    congr 1
    rw [sum_Ico_eq_sum_range]
    have e : ℓ + 1 - 1 = ℓ := by omega
    rw [e]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k, inv_pow]
    push_cast
    ring

theorem hasSum_c2_tail (ℓ : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) / (((n + 1 : ℕ) + (ℓ : ℝ)) ^ 2))
      ((2 : ℝ) ^ ℓ * (Li2 (1 / 2) - ∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ n)⁻¹)) := by
  have hli : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (Li2 (1 / 2)) := by
    have hs : Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      refine Summable.of_norm_bounded summable_inv_sq_succ fun n => ?_
      have := Li2_bound (x := (2 : ℝ)⁻¹) (by norm_num) n
      simpa using this
    simpa [Li2, one_div] using hs.hasSum
  have hshift := (hasSum_nat_add_iff' ℓ).mpr hli
  have hmul := hshift.mul_left ((2 : ℝ) ^ ℓ)
  convert hmul using 1
  · funext n
    have hp : (2 : ℝ) ^ ℓ * (2 : ℝ)⁻¹ ^ (n + ℓ + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [show n + ℓ + 1 = ℓ + (n + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    rw [← mul_div_assoc, hp]
    congr 1
    push_cast; ring
  · congr 1
    congr 1
    rw [sum_Ico_eq_sum_range]
    have e : ℓ + 1 - 1 = ℓ := by omega
    rw [e]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k, inv_pow]
    push_cast
    ring

theorem sum_inv_mul_antidiag (ℓ m : ℕ) :
    ∑ n ∈ range (m + 1), (1 : ℝ) / (((n + 1 + ℓ : ℕ) : ℝ) * ((m + 1 - n : ℕ) : ℝ)) =
      ((harmonic (m + 1 + ℓ) : ℝ) - (harmonic ℓ : ℝ) + (harmonic (m + 1) : ℝ)) /
        ((m + 2 + ℓ : ℕ) : ℝ) := by
  have hA : ∑ n ∈ range (m + 1), (1 : ℝ) / ((n + 1 + ℓ : ℕ) : ℝ) =
      (harmonic (m + 1 + ℓ) : ℝ) - (harmonic ℓ : ℝ) := by
    induction m with
    | zero =>
      rw [sum_range_one, show 0 + 1 + ℓ = ℓ + 1 by omega, harmonic_succ]
      push_cast; ring
    | succ m ih =>
      rw [sum_range_succ, ih, show m + 1 + 1 + ℓ = (m + 1 + ℓ) + 1 by omega, harmonic_succ]
      push_cast; ring
  have hB : ∑ n ∈ range (m + 1), (1 : ℝ) / ((m + 1 - n : ℕ) : ℝ) = (harmonic (m + 1) : ℝ) := by
    have hharm : ∀ k : ℕ, ∑ j ∈ range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = (harmonic k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih, harmonic_succ]
        push_cast; ring
    rw [← hharm (m + 1), ← Finset.sum_range_reflect (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) (m + 1)]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    congr 2; exact_mod_cast (show m + 1 - n = m + 1 - 1 - n + 1 by omega)
  have hpart : ∀ n ∈ range (m + 1),
      (1 : ℝ) / (((n + 1 + ℓ : ℕ) : ℝ) * ((m + 1 - n : ℕ) : ℝ)) =
        (1 / ((m + 2 + ℓ : ℕ) : ℝ)) *
          (1 / ((n + 1 + ℓ : ℕ) : ℝ) + 1 / ((m + 1 - n : ℕ) : ℝ)) := by
    intro n hn
    have hnm : n ≤ m := by rw [mem_range] at hn; omega
    have h1 : ((n + 1 + ℓ : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 - n : ℕ) : ℝ) ≠ 0 := by
      have : 0 < m + 1 - n := by omega
      positivity
    have h3 : ((m + 2 + ℓ : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum : ((n + 1 + ℓ : ℕ) : ℝ) + ((m + 1 - n : ℕ) : ℝ) = ((m + 2 + ℓ : ℕ) : ℝ) := by
      exact_mod_cast (show (n + 1 + ℓ) + (m + 1 - n) = m + 2 + ℓ by omega)
    field_simp
    linarith
  rw [sum_congr rfl hpart, ← mul_sum, sum_add_distrib, hA, hB]
  ring

theorem hasSum_mul_antidiag {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun n => ‖f n‖) (hgn : Summable fun n => ‖g n‖) :
    HasSum (fun m => ∑ x ∈ antidiagonal m, f x.1 * g x.2) (a * b) := by
  have hs : Summable fun m => ∑ x ∈ antidiagonal m, f x.1 * g x.2 :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).of_norm
  have heq : (∑' m, ∑ x ∈ antidiagonal m, f x.1 * g x.2) = a * b := by
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn, hf.tsum_eq, hg.tsum_eq]
  rw [← heq]
  exact hs.hasSum

theorem hasSum_harmonic_div_two :
    HasSum (fun s : ℕ => (2 : ℝ)⁻¹ ^ (s + 1) * (harmonic s : ℝ) / ((s + 1 : ℕ) : ℝ))
      (Real.log 2 ^ 2 / 2) := by
  have h1 := hasSum_log_two
  have hprod := hasSum_mul_antidiag h1 h1 (by
    exact Summable.of_norm_bounded (summable_inv_two_pow_mul_pow 0) fun n => by
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity),
        abs_of_pos (by positivity)]
      simp only [pow_zero, mul_one]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (by
    exact Summable.of_norm_bounded (summable_inv_two_pow_mul_pow 0) fun n => by
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity),
        abs_of_pos (by positivity)]
      simp only [pow_zero, mul_one]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hterm : ∀ m : ℕ,
      (∑ x ∈ antidiagonal m, ((2 : ℝ)⁻¹ ^ (x.1 + 1) / ((x.1 : ℝ) + 1)) *
        ((2 : ℝ)⁻¹ ^ (x.2 + 1) / ((x.2 : ℝ) + 1))) =
        2 * ((2 : ℝ)⁻¹ ^ (m + 2) * (harmonic (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
    intro m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h2 := sum_inv_mul_antidiag 0 m
    simp only [add_zero, harmonic_zero, Rat.cast_zero, sub_zero] at h2
    have hstep : ∀ n ∈ range (m + 1),
        ((2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ (m - n + 1) / ((m - n : ℕ) + 1)) =
          (2 : ℝ)⁻¹ ^ (m + 2) * (1 / (((n + 1 : ℕ) : ℝ) * ((m + 1 - n : ℕ) : ℝ))) := by
      intro n hn
      have hnm : n ≤ m := by rw [mem_range] at hn; omega
      have hp : (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (m - n + 1) = (2 : ℝ)⁻¹ ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hmn : ((m - n : ℕ) : ℝ) + 1 = ((m + 1 - n : ℕ) : ℝ) := by
        exact_mod_cast (show m - n + 1 = m + 1 - n by omega)
      rw [hmn]
      have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hn1, div_mul_div_comm, hp, one_div, div_eq_mul_inv]
    rw [sum_congr rfl hstep, ← mul_sum, h2]
    ring
  simp_rw [hterm] at hprod
  have hdiv := hprod.div_const 2
  have hclean : (fun m : ℕ =>
      2 * ((2 : ℝ)⁻¹ ^ (m + 2) * (harmonic (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ)) / 2) =
      fun m => (2 : ℝ)⁻¹ ^ (m + 2) * (harmonic (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    funext m; ring
  rw [hclean, ← sq] at hdiv
  refine (hasSum_nat_add_iff' 1 (f := fun s : ℕ =>
      (2 : ℝ)⁻¹ ^ (s + 1) * (harmonic s : ℝ) / ((s + 1 : ℕ) : ℝ))).mp ?_
  simp only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, mul_zero, zero_div, sub_zero]
  exact hdiv

theorem hasSum_c3_tail (ℓ : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) *
        ((harmonic ℓ : ℝ) - (harmonic n : ℝ) + Real.log 2) / ((n + 1 : ℕ) + (ℓ : ℝ)))
      ((2 : ℝ) ^ ℓ * (Real.log 2 ^ 2 / 2 -
        ∑ n ∈ Ico 1 (ℓ + 1), (harmonic (n - 1) : ℝ) / (n : ℝ) * ((2 : ℝ) ^ n)⁻¹)) := by
  have hc1 := hasSum_c1_tail ℓ
  have hlog := hasSum_log_two
  have hprod := hasSum_mul_antidiag hc1 hlog
    (by
      refine Summable.of_norm_bounded (summable_inv_two_pow_mul_pow 0) fun n => ?_
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity),
        abs_of_pos (by positivity)]
      simp only [pow_zero, mul_one]
      exact div_le_self (by positivity) (by push_cast; linarith))
    (by
      refine Summable.of_norm_bounded (summable_inv_two_pow_mul_pow 0) fun n => ?_
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity),
        abs_of_pos (by positivity)]
      simp only [pow_zero, mul_one]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hprod_term : ∀ m : ℕ,
      (∑ x ∈ antidiagonal m, ((2 : ℝ)⁻¹ ^ (x.1 + 1) / ((x.1 + 1 : ℕ) + (ℓ : ℝ))) *
        ((2 : ℝ)⁻¹ ^ (x.2 + 1) / ((x.2 : ℝ) + 1))) =
        (2 : ℝ)⁻¹ ^ (m + 2) *
          ((harmonic (m + 1 + ℓ) : ℝ) - (harmonic ℓ : ℝ) + (harmonic (m + 1) : ℝ)) /
            ((m + 2 + ℓ : ℕ) : ℝ) := by
    intro m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hstep : ∀ n ∈ range (m + 1),
        ((2 : ℝ)⁻¹ ^ (n + 1) / ((n + 1 : ℕ) + (ℓ : ℝ))) *
          ((2 : ℝ)⁻¹ ^ (m - n + 1) / ((m - n : ℕ) + 1)) =
          (2 : ℝ)⁻¹ ^ (m + 2) * (1 / (((n + 1 + ℓ : ℕ) : ℝ) * ((m + 1 - n : ℕ) : ℝ))) := by
      intro n hn
      have hnm : n ≤ m := by rw [mem_range] at hn; omega
      have hp : (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (m - n + 1) = (2 : ℝ)⁻¹ ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hmn : ((m - n : ℕ) : ℝ) + 1 = ((m + 1 - n : ℕ) : ℝ) := by
        exact_mod_cast (show m - n + 1 = m + 1 - n by omega)
      have hnl : ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ) = ((n + 1 + ℓ : ℕ) : ℝ) := by push_cast; ring
      rw [hmn, hnl]
      calc ((2 : ℝ)⁻¹ ^ (n + 1) / ((n + 1 + ℓ : ℕ) : ℝ)) *
            ((2 : ℝ)⁻¹ ^ (m - n + 1) / ((m + 1 - n : ℕ) : ℝ))
          = ((2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (m - n + 1)) *
              (1 / (((n + 1 + ℓ : ℕ) : ℝ) * ((m + 1 - n : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hp]
    rw [sum_congr rfl hstep, ← mul_sum, sum_inv_mul_antidiag ℓ m]
    ring
  simp_rw [hprod_term] at hprod
  -- Now compare `∑' n, 2^{-(n+1)} (H_ℓ - H_n) / (n + 1 + ℓ)` + `hprod` with the shifted `hasSum_harmonic_div_two`
  have hmain : HasSum (fun n : ℕ =>
      (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic (n + ℓ) : ℝ) / ((n + 1 : ℕ) + (ℓ : ℝ)))
      ((2 : ℝ) ^ ℓ * (Real.log 2 ^ 2 / 2 -
        ∑ n ∈ Ico 1 (ℓ + 1), (harmonic (n - 1) : ℝ) / (n : ℝ) * ((2 : ℝ) ^ n)⁻¹)) := by
    have hshift := (hasSum_nat_add_iff' ℓ).mpr hasSum_harmonic_div_two
    have hmul := hshift.mul_left ((2 : ℝ) ^ ℓ)
    convert hmul using 1
    · funext n
      have hp : (2 : ℝ) ^ ℓ * (2 : ℝ)⁻¹ ^ (n + ℓ + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [show n + ℓ + 1 = ℓ + (n + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
      calc (2 : ℝ)⁻¹ ^ (n + 1) * (harmonic (n + ℓ) : ℝ) / ((n + 1 : ℕ) + (ℓ : ℝ))
          = ((2 : ℝ) ^ ℓ * (2 : ℝ)⁻¹ ^ (n + ℓ + 1)) * (harmonic (n + ℓ) : ℝ) /
              ((n + ℓ + 1 : ℕ) : ℝ) := by rw [hp]; congr 1; push_cast; ring
        _ = (2 : ℝ) ^ ℓ * ((2 : ℝ)⁻¹ ^ (n + ℓ + 1) * (harmonic (n + ℓ) : ℝ) /
              ((n + ℓ + 1 : ℕ) : ℝ)) := by ring
    · congr 1
      congr 1
      rw [sum_Ico_eq_sum_range]
      have e : ℓ + 1 - 1 = ℓ := by omega
      rw [e]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel_left, Nat.add_comm 1 k, inv_pow]
      push_cast
      ring
  -- Subtract `hprod` (shifted by 1, with 0 at index 0) from `hmain`
  have hprod0 : HasSum (fun n : ℕ => match n with
      | 0 => (0 : ℝ)
      | m + 1 => (2 : ℝ)⁻¹ ^ (m + 2) *
          ((harmonic (m + 1 + ℓ) : ℝ) - (harmonic ℓ : ℝ) + (harmonic (m + 1) : ℝ)) /
            ((m + 2 + ℓ : ℕ) : ℝ))
      (((2 : ℝ) ^ ℓ * (Real.log 2 - ∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹)) *
        Real.log 2) := by
    have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => match n with
      | 0 => (0 : ℝ)
      | m + 1 => (2 : ℝ)⁻¹ ^ (m + 2) *
          ((harmonic (m + 1 + ℓ) : ℝ) - (harmonic ℓ : ℝ) + (harmonic (m + 1) : ℝ)) /
            ((m + 2 + ℓ : ℕ) : ℝ))).mp (by simpa [Finset.sum_range_one] using hprod)
    simpa using this
  have hdiff := hmain.sub hprod0
  have hadd := hdiff.add (hc1.mul_right (Real.log 2))
  convert hadd using 1
  · funext n
    cases n with
    | zero =>
      simp only [zero_add, harmonic_zero, Rat.cast_zero, sub_zero]
      ring
    | succ m =>
      dsimp only
      have hcast : ((m + 2 + ℓ : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) + (ℓ : ℝ) := by push_cast; ring
      rw [hcast]
      ring
  · ring

theorem Nfun_Xtrue_eq_tsum (c₁ c₂ c₃ : ℤ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (Q : ℝ[X]) :
    HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) *
      ((((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2 + (c₃ : ℝ) * (harmonic ℓ : ℝ) -
        (c₃ : ℝ) * (harmonic n : ℝ)) * Q.eval ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) + (ℓ : ℝ)) +
        (c₂ : ℝ) * (Q.eval ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) + (ℓ : ℝ)) ^ 2) -
          (Polynomial.derivative Q).eval ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + (ℓ : ℝ)))))
      (Nfun (2 : ℝ) c₁ c₂ c₃ ℓ Q (Xtrue c₁ c₂ c₃)) := by
  set q := dq ℓ Q with hq
  -- Polynomial identities: Q(t) = (t + ℓ) q(t) + Q(-ℓ)
  have hQ_eq : Q = (X + C (ℓ : ℝ)) * q + C (Q.eval (-(ℓ : ℝ))) := by
    have hdiv := modByMonic_add_div (Q - C (Q.eval (-(ℓ : ℝ)))) (X + C (ℓ : ℝ))
    have hmod : (Q - C (Q.eval (-(ℓ : ℝ)))) %ₘ (X + C (ℓ : ℝ)) = 0 := by
      have : X + C (ℓ : ℝ) = X - C (-(ℓ : ℝ)) := by simp [sub_eq_add_neg]
      rw [this, modByMonic_X_sub_C_eq_C_eval]
      simp
    rw [hmod, zero_add] at hdiv
    rw [hq, dq, hdiv]
    ring
  have hQ_eval : ∀ x : ℝ, Q.eval x = (x + (ℓ : ℝ)) * q.eval x + Q.eval (-(ℓ : ℝ)) := by
    intro x
    conv_lhs => rw [hQ_eq]
    simp
  have hQ'_eval : ∀ x : ℝ, (Polynomial.derivative Q).eval x =
      q.eval x + (x + (ℓ : ℝ)) * (Polynomial.derivative q).eval x := by
    intro x
    have hd : Polynomial.derivative Q =
        q + (X + C (ℓ : ℝ)) * Polynomial.derivative q := by
      conv_lhs => rw [hQ_eq]
      simp [derivative_add, derivative_mul, derivative_X, derivative_C]
    rw [hd]; simp
  -- Combine the 6 HasSum pieces!
  have hM0q := (hasSum_M0_one q).mul_left
    ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2 + (c₃ : ℝ) * (harmonic ℓ : ℝ))
  have hM1q := (hasSum_M1_one q).mul_left (-(c₃ : ℝ))
  have hM0q' := (hasSum_M0_one (Polynomial.derivative q)).mul_left (-(c₂ : ℝ))
  have ht1 := (hasSum_c1_tail ℓ).mul_left ((c₁ : ℝ) * Q.eval (-(ℓ : ℝ)))
  have ht2 := (hasSum_c2_tail ℓ).mul_left ((c₂ : ℝ) * Q.eval (-(ℓ : ℝ)))
  have ht3 := (hasSum_c3_tail ℓ).mul_left ((c₃ : ℝ) * Q.eval (-(ℓ : ℝ)))
  have hall := ((((hM0q.add hM1q).add hM0q').add ht1).add ht2).add ht3
  have hrhs :
      ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2 + (c₃ : ℝ) * (harmonic ℓ : ℝ)) * M0 (1 : ℝ) q +
        -(c₃ : ℝ) * (M1 (1 : ℝ) q + Real.log 2 * M0 (1 : ℝ) q) +
        -(c₂ : ℝ) * M0 (1 : ℝ) (Polynomial.derivative q) +
        (c₁ : ℝ) * Q.eval (-(ℓ : ℝ)) *
          ((2 : ℝ) ^ ℓ * (Real.log 2 - ∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹)) +
        (c₂ : ℝ) * Q.eval (-(ℓ : ℝ)) *
          ((2 : ℝ) ^ ℓ * (Li2 (1 / 2) - ∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ n)⁻¹)) +
        (c₃ : ℝ) * Q.eval (-(ℓ : ℝ)) *
          ((2 : ℝ) ^ ℓ * (Real.log 2 ^ 2 / 2 -
            ∑ n ∈ Ico 1 (ℓ + 1), (harmonic (n - 1) : ℝ) / (n : ℝ) * ((2 : ℝ) ^ n)⁻¹)) =
      Nfun (2 : ℝ) c₁ c₂ c₃ ℓ Q (Xtrue c₁ c₂ c₃) := by
    unfold Nfun Xtrue Tsum
    rw [show (2 : ℝ) - 1 = 1 by norm_num, inv_one, ← hq]
    have hT : ∑ n ∈ Ico 1 (ℓ + 1),
        ((c₁ : ℝ) / (n : ℝ) + (c₂ : ℝ) / (n : ℝ) ^ 2 +
          (c₃ : ℝ) * (harmonic (n - 1) : ℝ) / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹ =
        (c₁ : ℝ) * (∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ)) * ((2 : ℝ) ^ n)⁻¹) +
        (c₂ : ℝ) * (∑ n ∈ Ico 1 (ℓ + 1), (1 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ n)⁻¹) +
        (c₃ : ℝ) * (∑ n ∈ Ico 1 (ℓ + 1), (harmonic (n - 1) : ℝ) / (n : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [hT]
    have _ := hℓ
    ring
  rw [hrhs] at hall
  refine hall.congr_fun fun n => ?_
  have hpos : ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ) ≠ 0 := by positivity
  rw [hQ_eval ((n + 1 : ℕ) : ℝ), hQ'_eval ((n + 1 : ℕ) : ℝ)]
  set a : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  set d : ℝ := ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)
  set q0 : ℝ := q.eval ((n + 1 : ℕ) : ℝ)
  set q1 : ℝ := (Polynomial.derivative q).eval ((n + 1 : ℕ) : ℝ)
  set Q0 : ℝ := Q.eval (-(ℓ : ℝ))
  set hl : ℝ := (harmonic ℓ : ℝ)
  set hn : ℝ := (harmonic n : ℝ)
  set l2 : ℝ := Real.log 2
  set C1 : ℝ := (c₁ : ℝ)
  set C2 : ℝ := (c₂ : ℝ)
  set C3 : ℝ := (c₃ : ℝ)
  field_simp [hpos]
  ring

/-! ## 5. Linking `𝒩^{(K)}_m = U_tri · ℋ^{(K)}_m` (Lemma 2.1(1)) -/

/-- `D_K(t) = ∏_{ℓ=1}^K (t + ℓ)`. -/
def Dpoly (K : ℕ) (t : ℝ) : ℝ := ∏ ℓ ∈ Ico 1 (K + 1), (t + (ℓ : ℝ))

/-- `D_K'(-ℓ) = (-1)^{ℓ-1} (ℓ-1)! (K-ℓ)!` for `1 ≤ ℓ ≤ K`. -/
def DpolyDeriv (K ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ (ℓ - 1) * ((ℓ - 1).factorial : ℝ) * ((K - ℓ).factorial : ℝ)

theorem Dpoly_pos {K : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 < Dpoly K t := by
  unfold Dpoly
  refine prod_pos fun ℓ hℓ => ?_
  have : 1 ≤ ℓ := (mem_Ico.mp hℓ).1
  positivity

theorem DpolyDeriv_ne_zero (K ℓ : ℕ) : DpolyDeriv K ℓ ≠ 0 := by
  unfold DpolyDeriv
  refine mul_ne_zero (mul_ne_zero (by simp) ?_) ?_ <;> exact_mod_cast Nat.factorial_ne_zero _

/-- The monomial residue matrix `ℋ^{(K)}_{i,k}(X) = ∑_{ℓ=1}^K ((-ℓ)^i / D_K'(-ℓ)) N_{ℓ,k}(X)`. -/
noncomputable def Hmat (c₁ c₂ c₃ : ℝ) (m K : ℕ) (ξ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k =>
    ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ (i : ℕ) / DpolyDeriv K ℓ *
      Nfun (2 : ℝ) c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ

/-- The polynomial `P_j(t) = (j + c)! ∏_{r = j + c + 2}^K (t + r)` (`c = K - m`). -/
noncomputable def Ppoly (m K j : ℕ) : ℝ[X] :=
  C (((j + (K - m)).factorial : ℝ)) *
    ∏ r ∈ Ico (j + (K - m) + 2) (K + 1), (X + C (r : ℝ))

/-- The anti-triangular linking matrix `(U_tri)_{j, i} = [t^i] P_j(t)`. -/
noncomputable def Utri (m K : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i => (Ppoly m K (j : ℕ)).coeff (i : ℕ)

theorem Ppoly_natDegree {m K j : ℕ} (hmK : m ≤ K) (hj : j < m) :
    (Ppoly m K j).natDegree = m - 1 - j := by
  unfold Ppoly
  have hne : (((j + (K - m)).factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [natDegree_C_mul hne]
  have hmon : ∀ r ∈ Ico (j + (K - m) + 2) (K + 1), (X + C (r : ℝ)).Monic :=
    fun r _ => monic_X_add_C _
  rw [natDegree_prod_of_monic _ _ hmon]
  simp only [natDegree_X_add_C, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

theorem Ppoly_leadingCoeff {m K j : ℕ} (hmK : m ≤ K) (hj : j < m) :
    (Ppoly m K j).coeff (m - 1 - j) = ((j + (K - m)).factorial : ℝ) := by
  rw [← Ppoly_natDegree hmK hj, ← leadingCoeff, Ppoly]
  have hmon : (∏ r ∈ Ico (j + (K - m) + 2) (K + 1), (X + C (r : ℝ))).Monic :=
    monic_prod_of_monic _ _ fun r _ => monic_X_add_C _
  rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]

theorem Ppoly_eval_negl {m K j ℓ : ℕ} (hmK : m ≤ K) (hj : j < m) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) :
    (Ppoly m K j).eval (-(ℓ : ℝ)) / DpolyDeriv K ℓ =
      if ℓ ≤ j + (K - m) + 1 then (-1 : ℝ) ^ (ℓ - 1) * (((j + (K - m)).choose (ℓ - 1) : ℕ) : ℝ)
      else 0 := by
  unfold Ppoly
  simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
  split_ifs with hle
  · -- `1 ≤ ℓ ≤ j + c + 1`: `∏_{r = j+c+2}^K (r - ℓ) = (K - ℓ)! / (j + c + 1 - ℓ)!`
    have hprod : ∏ r ∈ Ico (j + (K - m) + 2) (K + 1), (-(ℓ : ℝ) + (r : ℝ)) =
        ((K - ℓ).factorial : ℝ) / ((j + (K - m) + 1 - ℓ).factorial : ℝ) := by
      have hfac : ∀ a b : ℕ, a ≤ b →
          ∏ r ∈ Ico (a + 1) (b + 1), (r : ℝ) = (b.factorial : ℝ) / (a.factorial : ℝ) := by
        intro a b hab
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; simp
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · simp [Nat.factorial_ne_zero]
          · rw [show b + 1 + 1 = (b + 1) + 1 from rfl,
              Finset.prod_Ico_succ_top (by omega), ih (by omega), Nat.factorial_succ]
            push_cast
            have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
            field_simp
      have hre : ∏ r ∈ Ico (j + (K - m) + 2) (K + 1), (-(ℓ : ℝ) + (r : ℝ)) =
          ∏ u ∈ Ico (j + (K - m) + 1 - ℓ + 1) (K - ℓ + 1), (u : ℝ) := by
        refine prod_bij (fun r _ => r - ℓ) ?_ ?_ ?_ ?_
        · intro r hr; rw [mem_Ico] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Ico] at hr₁ hr₂; omega
        · intro u hu; rw [mem_Ico] at hu; exact ⟨u + ℓ, mem_Ico.mpr (by omega), by omega⟩
        · intro r hr; rw [mem_Ico] at hr
          have : ((r - ℓ : ℕ) : ℝ) = (r : ℝ) - (ℓ : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [this]; ring
      rw [hre, hfac _ _ (by omega)]
    rw [hprod, DpolyDeriv]
    have hch := Nat.choose_mul_factorial_mul_factorial (n := j + (K - m)) (k := ℓ - 1) (by omega)
    have hsub : j + (K - m) - (ℓ - 1) = j + (K - m) + 1 - ℓ := by omega
    rw [hsub] at hch
    have hch' : (((j + (K - m)).choose (ℓ - 1) : ℕ) : ℝ) * ((ℓ - 1).factorial : ℝ) *
        ((j + (K - m) + 1 - ℓ).factorial : ℝ) = ((j + (K - m)).factorial : ℝ) := by
      exact_mod_cast hch
    have h1 : ((ℓ - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : ((K - ℓ).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : ((j + (K - m) + 1 - ℓ).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h4 : (-1 : ℝ) ^ (ℓ - 1) * (-1 : ℝ) ^ (ℓ - 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_div_assoc, div_div, ← hch']
    field_simp [h1, h2, h3]
    have h4' : ((-1 : ℝ) ^ (ℓ - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4', mul_one]
  · -- `ℓ ≥ j + c + 2`: `r = ℓ` is in the product, giving 0!
    have hmem : ℓ ∈ Ico (j + (K - m) + 2) (K + 1) := mem_Ico.mpr (by omega)
    rw [prod_eq_zero hmem (by ring), mul_zero, zero_div]

theorem Nmat_eq_Utri_mul_Hmat {m K : ℕ} (hmK : m ≤ K) (c₁ c₂ c₃ ξ : ℝ) :
    Nmat (2 : ℝ) c₁ c₂ c₃ m K ξ = Utri m K * Hmat c₁ c₂ c₃ m K ξ := by
  ext j k
  simp only [Nmat, Utri, Hmat, Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∑ i : Fin m, (Ppoly m K (j : ℕ)).coeff (i : ℕ) *
      ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ (i : ℕ) / DpolyDeriv K ℓ *
        Nfun (2 : ℝ) c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ =
      ∑ ℓ ∈ Ico 1 (K + 1),
        (Ppoly m K (j : ℕ)).eval (-(ℓ : ℝ)) / DpolyDeriv K ℓ *
          Nfun (2 : ℝ) c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    have hdeg : (Ppoly m K (j : ℕ)).natDegree < m := by
      rw [Ppoly_natDegree hmK j.2]; omega
    have hev : (Ppoly m K (j : ℕ)).eval (-(ℓ : ℝ)) =
        ∑ i : Fin m, (Ppoly m K (j : ℕ)).coeff (i : ℕ) * (-(ℓ : ℝ)) ^ (i : ℕ) := by
      rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    rw [hev, sum_div, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hcongr : ∀ ℓ ∈ Ico 1 (K + 1),
      (Ppoly m K (j : ℕ)).eval (-(ℓ : ℝ)) / DpolyDeriv K ℓ *
          Nfun (2 : ℝ) c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ =
      if ℓ ≤ (j : ℕ) + (K - m) + 1 then
        (-1 : ℝ) ^ (ℓ - 1) * ((((j : ℕ) + (K - m)).choose (ℓ - 1) : ℕ) : ℝ) *
          Nfun (2 : ℝ) c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ
      else 0 := by
    intro ℓ hℓ
    rw [Ppoly_eval_negl hmK j.2 (mem_Ico.mp hℓ).1 (by have := (mem_Ico.mp hℓ).2; omega)]
    split_ifs <;> simp
  rw [sum_congr rfl hcongr, ← sum_filter]
  have hf : (Ico 1 (K + 1)).filter (fun ℓ => ℓ ≤ (j : ℕ) + (K - m) + 1) =
      Ico 1 ((j : ℕ) + (K - m) + 2) := by
    ext ℓ; simp only [mem_filter, mem_Ico]; have := j.2; omega
  rw [hf]

theorem abs_det_Utri {m K : ℕ} (hmK : m ≤ K) :
    |(Utri m K).det| = ∏ j ∈ range m, (((j + (K - m)).factorial : ℝ)) := by
  have htri : ((Utri m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id).det =
      ∏ i : Fin m, ((Utri m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id) i i := by
    refine Matrix.det_of_isLowerTriangular _ fun a b hab => ?_
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.submatrix_apply, id, Utri, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
    apply coeff_eq_zero_of_natDegree_lt
    rw [Ppoly_natDegree hmK (by omega)]
    have := Fin.lt_def.mp hab'
    have := b.2
    omega
  rw [Matrix.det_permute] at htri
  have habs : |(Utri m K).det| =
      |∏ i : Fin m, ((Utri m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id) i i| := by
    have hsign : |(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m))) with h | h <;>
        simp [h]
    calc |(Utri m K).det| = 1 * |(Utri m K).det| := (one_mul _).symm
      _ = |(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℝ)| * |(Utri m K).det| := by
          rw [hsign]
      _ = |(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℝ) * (Utri m K).det| :=
          (abs_mul _ _).symm
      _ = _ := by rw [htri]
  rw [habs]
  have hdiag : ∀ i : Fin m,
      ((Utri m K).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id) i i =
        (((m - 1 - (i : ℕ) + (K - m)).factorial : ℝ)) := by
    intro i
    simp only [Matrix.submatrix_apply, id, Utri, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
    have hi := i.2
    have e : m - 1 - (m - ((i : ℕ) + 1)) = (i : ℕ) := by omega
    have := Ppoly_leadingCoeff hmK (j := m - ((i : ℕ) + 1)) (by omega)
    rw [e] at this
    rw [this]
    congr 2; omega
  simp_rw [hdiag]
  rw [abs_of_nonneg (prod_nonneg fun i _ => by positivity)]
  rw [Fin.prod_univ_eq_prod_range (fun i => ((m - 1 - i + (K - m)).factorial : ℝ)) m]
  rw [← prod_range_reflect (fun j => ((j + (K - m)).factorial : ℝ)) m]

theorem abs_det_Nmat_eq {m K : ℕ} (hmK : m ≤ K) (c₁ c₂ c₃ ξ : ℝ) :
    |(Nmat (2 : ℝ) c₁ c₂ c₃ m K ξ).det| =
      (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) * |(Hmat c₁ c₂ c₃ m K ξ).det| := by
  rw [Nmat_eq_Utri_mul_Hmat hmK, Matrix.det_mul, abs_mul, abs_det_Utri hmK]

end FourNum.LogGas
