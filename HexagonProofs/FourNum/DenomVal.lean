module

public import Mathlib
public import HexagonProofs.FourNum.DenomAlpha
public import HexagonProofs.FourNum.Main
public import HexagonProofs.DBval

@[expose] public section

/-!
# Denominator bound, part 2: prime clearing at `α = 2` (Lemma 3.3(1))

We define the rational clearing factor
`Drat m K = Dodd m K * 2 ^ (2 * m * ⌊log₂ K⌋ - V₂(m))`,
where `Dodd m K = ∏_{3 ≤ q ≤ K prime} q ^ (Eexp2 m K q)`, and prove that for every
`m ≤ K` and every `c₁ c₂ c₃ u : ℤ`, `Drat m K * Ndet m K c₁ c₂ c₃ u ∈ ℤ`.
-/

open Finset Matrix

namespace FourNum.Denom

/-! ## Exponents and clearing rational `Drat` -/

/-- Number of bad rows (`q ≤ j + (K - m) + 1`) among `j ∈ range m`. -/
def Bp (m K q : ℕ) : ℕ := min m (K + 1 - q)

/-- Column valuation exponent `min(2, ⌊k / q⌋)` for good rows when `q² > K`. -/
def cq2 (q k : ℕ) : ℕ := if k < q then 0 else if k < 2 * q then 1 else 2

/-- Optimal large-prime exponent `e_q(m, K)` (minimum over `b ∈ {0, 1, 2}`). -/
def eLarge2 (m K q : ℕ) : ℕ :=
  min (2 * m)
    (min (2 * Bp m K q + (m - Bp m K q) + ∑ k ∈ range m, (cq2 q k - 1))
      (2 * Bp m K q + ∑ k ∈ range m, cq2 q k))

/-- Small-prime exponent `2 m ⌊log_q K⌋`. -/
def eSmall2 (m K q : ℕ) : ℕ := 2 * m * Nat.log q K

/-- Prime exponent `E(q)` for odd primes `q`. -/
def Eexp2 (m K q : ℕ) : ℕ :=
  if K < q then 0 else if q * q ≤ K then eSmall2 m K q else eLarge2 m K q

/-- Odd-prime clearing integer `∏_{3 ≤ q ≤ K prime} q^{E(q)}`. -/
def Dodd (m K : ℕ) : ℕ :=
  ∏ q ∈ ((range (K + 1)).filter Nat.Prime).erase 2, q ^ Eexp2 m K q

/-- Global clearing rational `D_m(2) = Dodd(m, K) · 2^{2 m ⌊log₂ K⌋ - V₂(m)}`. -/
def Drat (m K : ℕ) : ℚ :=
  (Dodd m K : ℚ) * (2 : ℚ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ))

theorem Dodd_pos (m K : ℕ) : 0 < Dodd m K :=
  Finset.prod_pos fun q hq => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2) _

theorem Drat_pos (m K : ℕ) : (0 : ℝ) < (Drat m K : ℝ) := by
  unfold Drat
  push_cast
  exact mul_pos (by exact_mod_cast Dodd_pos m K) (zpow_pos (by norm_num) _)

/-! ## Entrywise `q`-adic valuation bounds for odd primes `q` -/

section oddPrime
variable {q : ℕ} [hq : Fact q.Prime]

theorem two_zpow_mem (hq2 : q ≠ 2) (z : ℤ) : (2 : ℚ) ^ z ∈ Zeta3.pIntRing q := by
  cases z with
  | ofNat n =>
    change (2 : ℚ) ^ (n : ℤ) ∈ Zeta3.pIntRing q
    rw [zpow_natCast]
    exact pow_mem (natCast_mem (Zeta3.pIntRing q) 2) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hhalf : (2 : ℚ)⁻¹ ∈ Zeta3.pIntRing q := by
      simpa [one_div] using Zeta3.half_mem hq2
    exact pow_mem hhalf (n + 1)

theorem V_harmonic_of_lt {n L : ℕ} (hn : n < q ^ (L + 1)) :
    Zeta3.V q L (harmonic n : ℚ) := by
  rw [harmonic_eq_sum_Icc]
  refine Zeta3.V_sum _ _ fun i hi => ?_
  simp only [mem_Icc] at hi
  exact Zeta3.V_inv_nat L (by omega) (by omega)

theorem V_Tsum_of_lt (hq2 : q ≠ 2) (c₁ c₂ c₃ : ℤ) {ℓ L : ℕ} (hℓ : ℓ < q ^ (L + 1)) :
    Zeta3.V q (2 * L) (Tsum (2 : ℚ) c₁ c₂ c₃ ℓ) := by
  unfold Tsum
  refine Zeta3.V_sum _ _ fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
  have hnℓ : n ≤ ℓ := by have := (mem_Ico.mp hn).2; omega
  have h2inv : ((2 : ℚ) ^ n)⁻¹ ∈ Zeta3.pIntRing q := by
    rw [← inv_pow]
    exact pow_mem (by simpa [one_div] using Zeta3.half_mem hq2) n
  rw [mul_comm _ (((2 : ℚ) ^ n)⁻¹)]
  refine Zeta3.V_mem_mul h2inv ?_
  have h1 : Zeta3.V q (2 * L) ((c₁ : ℚ) / (n : ℚ)) := by
    rw [div_eq_mul_inv]
    exact Zeta3.V_int_mul c₁ (Zeta3.V_mono (Zeta3.V_inv_nat L (by omega) (by omega)) (by omega))
  have h2 : Zeta3.V q (2 * L) ((c₂ : ℚ) / (n : ℚ) ^ 2) := by
    rw [div_eq_mul_inv, ← inv_pow, sq]
    have hv := Zeta3.V_mul (Zeta3.V_inv_nat (q := q) L (n := n) (by omega) (by omega))
      (Zeta3.V_inv_nat (q := q) L (n := n) (by omega) (by omega))
    rw [show L + L = 2 * L by omega] at hv
    exact Zeta3.V_int_mul c₂ hv
  have h3 : Zeta3.V q (2 * L) ((c₃ : ℚ) * (harmonic (n - 1) : ℚ) / (n : ℚ)) := by
    rw [mul_div_assoc, div_eq_mul_inv]
    have hv := Zeta3.V_mul (V_harmonic_of_lt (q := q) (L := L) (n := n - 1) (by omega))
      (Zeta3.V_inv_nat (q := q) L (n := n) (by omega) (by omega))
    rw [show L + L = 2 * L by omega] at hv
    exact Zeta3.V_int_mul c₃ hv
  exact Zeta3.V_add (Zeta3.V_add h1 h2) h3

theorem V_qc_of_lt {ℓ k r L : ℕ} (hk : k < q ^ (L + 1)) :
    Zeta3.V q L (qc ℓ k r : ℚ) := by
  unfold qc
  refine Zeta3.V_sum _ _ fun u hu => ?_
  have huk : u < k := (mem_Ico.mp hu).2
  have h1 : (Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) / ((u : ℚ) + 1) *
      (((ℓ - 1).choose (u - r) : ℕ) : ℚ) =
      ((Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) * (((ℓ - 1).choose (u - r) : ℕ) : ℚ)) *
        (((u + 1 : ℕ) : ℚ))⁻¹ := by push_cast; ring
  rw [h1]
  exact Zeta3.V_mem_mul (mul_mem (intCast_mem (Zeta3.pIntRing q) _) (natCast_mem (Zeta3.pIntRing q) _))
    (Zeta3.V_inv_succ L (by omega))

/-- For `q ≤ r` and `k < 2 q`, every denominator `u + 1` in `qc ℓ k r` satisfies `q < u + 1 < 2 q`,
so `q ∤ (u + 1)` and `qc ℓ k r` is `q`-integral! -/
theorem V_qc_zero_of_ge {ℓ k r : ℕ} (hr : q ≤ r) (hk : k < 2 * q) :
    Zeta3.V q 0 (qc ℓ k r : ℚ) := by
  unfold qc
  refine Zeta3.V_sum _ _ fun u hu => ?_
  have hru : r ≤ u := (mem_Ico.mp hu).1
  have huk : u < k := (mem_Ico.mp hu).2
  have hndvd : ¬ q ∣ (u + 1) := by
    intro ⟨d, hd⟩
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have : d ≤ 1 := by omega
      have : q * d ≤ q * 1 := Nat.mul_le_mul_left q this
      omega
    · have : 2 * q ≤ q * d := by nlinarith
      omega
  have h1 : (Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) / ((u : ℚ) + 1) *
      (((ℓ - 1).choose (u - r) : ℕ) : ℚ) =
      ((Zeta3.gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) * (((ℓ - 1).choose (u - r) : ℕ) : ℚ)) *
        (((u + 1 : ℕ) : ℚ))⁻¹ := by push_cast; ring
  rw [h1]
  exact Zeta3.V_of_mem (mul_mem (mul_mem (intCast_mem (Zeta3.pIntRing q) _) (natCast_mem (Zeta3.pIntRing q) _))
    (Zeta3.natCast_inv_mem hndvd)) 0

theorem V_dcoef_of_lt {r j L : ℕ} (hj : j < r) (hr : r < q ^ (L + 1)) :
    Zeta3.V q L (dcoef r j : ℚ) := by
  unfold dcoef
  rw [div_eq_mul_inv]
  exact Zeta3.V_mem_mul (Zeta3.neg_one_pow_mem _) (Zeta3.V_inv_nat L (by omega) (by omega))

theorem m0val_one_mem (r : ℕ) : m0val ((2 : ℚ) - 1)⁻¹ r ∈ Zeta3.pIntRing q := by
  have h21 : ((2 : ℚ) - 1)⁻¹ = 1 := by norm_num
  cases r with
  | zero =>
    rw [m0val, h21]; exact one_mem _
  | succ r =>
    rw [m0val, h21, one_pow, one_pow]
    exact add_mem (one_mem _) (one_mem _)

theorem V_m1val_one_of_lt {r L : ℕ} (hr : r < q ^ (L + 1)) :
    Zeta3.V q L (m1val ((2 : ℚ) - 1)⁻¹ r) := by
  have h21 : ((2 : ℚ) - 1)⁻¹ = 1 := by norm_num
  cases r with
  | zero => simp [m1val]; exact Zeta3.V_zero
  | succ r =>
    rw [m1val, h21, one_pow, one_pow, mul_one, mul_one]
    exact Zeta3.V_add (V_harmonic_of_lt (by omega)) (V_harmonic_of_lt (by omega))

/-- General bound for odd `q`: if `ℓ, k < q^{L+1}`, then `v_q(Nclosed 2 c u ℓ k) ≥ -2 L`. -/
theorem V_Nclosed_small (hq2 : q ≠ 2) (c₁ c₂ c₃ u : ℤ) {ℓ k L : ℕ}
    (hℓ : ℓ < q ^ (L + 1)) (hk : k < q ^ (L + 1)) :
    Zeta3.V q (2 * L) (Nclosed (2 : ℚ) c₁ c₂ c₃ u ℓ k) := by
  unfold Nclosed
  have h1 : Zeta3.V q (2 * L)
      ((2 : ℚ) ^ ℓ * (Zeta3.gbinom (-(ℓ : ℤ)) k : ℚ) * ((u : ℚ) - Tsum (2 : ℚ) c₁ c₂ c₃ ℓ)) :=
    Zeta3.V_mem_mul (mul_mem (pow_mem (natCast_mem (Zeta3.pIntRing q) 2) ℓ) (intCast_mem (Zeta3.pIntRing q) _))
      (Zeta3.V_sub (Zeta3.V_of_mem (intCast_mem (Zeta3.pIntRing q) u) _) (V_Tsum_of_lt hq2 c₁ c₂ c₃ hℓ))
  have h2 : Zeta3.V q (2 * L)
      (((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) *
        ∑ r ∈ range k, qc ℓ k r * m0val ((2 : ℚ) - 1)⁻¹ r) := by
    have ha : Zeta3.V q L ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) :=
      Zeta3.V_add (Zeta3.V_of_mem (intCast_mem (Zeta3.pIntRing q) c₁) L)
        (Zeta3.V_int_mul c₃ (V_harmonic_of_lt hℓ))
    have hb : Zeta3.V q L (∑ r ∈ range k, qc ℓ k r * m0val ((2 : ℚ) - 1)⁻¹ r) :=
      Zeta3.V_sum _ _ fun r _ => by
        rw [mul_comm]; exact Zeta3.V_mem_mul (m0val_one_mem r) (V_qc_of_lt hk)
    have hmul := Zeta3.V_mul ha hb
    rwa [show L + L = 2 * L by omega] at hmul
  have h3 : Zeta3.V q (2 * L)
      ((c₃ : ℚ) * ∑ r ∈ range k, qc ℓ k r * m1val ((2 : ℚ) - 1)⁻¹ r) := by
    refine Zeta3.V_int_mul c₃ (Zeta3.V_sum _ _ fun r hr => ?_)
    have hrk : r < k := mem_range.mp hr
    have hmul := Zeta3.V_mul (V_qc_of_lt (q := q) (ℓ := ℓ) (r := r) hk)
      (V_m1val_one_of_lt (q := q) (r := r) (L := L) (by omega))
    rwa [show L + L = 2 * L by omega] at hmul
  have h4 : Zeta3.V q (2 * L)
      ((c₂ : ℚ) * ∑ r ∈ range k, qc ℓ k r * ∑ j ∈ range r, dcoef r j * m0val ((2 : ℚ) - 1)⁻¹ j) := by
    refine Zeta3.V_int_mul c₂ (Zeta3.V_sum _ _ fun r hr => ?_)
    have hrk : r < k := mem_range.mp hr
    have hinner : Zeta3.V q L (∑ j ∈ range r, dcoef r j * m0val ((2 : ℚ) - 1)⁻¹ j) :=
      Zeta3.V_sum _ _ fun j hj => by
        rw [mul_comm]
        exact Zeta3.V_mem_mul (m0val_one_mem j) (V_dcoef_of_lt (mem_range.mp hj) (by omega))
    have hmul := Zeta3.V_mul (V_qc_of_lt (q := q) (ℓ := ℓ) (r := r) hk) hinner
    rwa [show L + L = 2 * L by omega] at hmul
  exact Zeta3.V_sub (Zeta3.V_sub (Zeta3.V_add h1 h2) h3) h4

/-- Good-row bound for large odd prime `q` (`q² > K`, `ℓ < q`): `v_q(Nclosed) ≥ -cq2 q k`. -/
theorem V_Nclosed_good (hq2 : q ≠ 2) (c₁ c₂ c₃ u : ℤ) {ℓ k K : ℕ}
    (hK : K < q ^ 2) (hℓ : ℓ < q) (hkK : k < K) :
    Zeta3.V q (cq2 q k) (Nclosed (2 : ℚ) c₁ c₂ c₃ u ℓ k) := by
  have hK11 : K < q ^ (1 + 1) := hK
  unfold cq2
  split_ifs with hk1 hk2
  · -- `k < q`: `v_q ≥ 0`
    simpa using V_Nclosed_small (q := q) (L := 0) hq2 c₁ c₂ c₃ u (by simpa using hℓ) (by simpa using hk1)
  · -- `q ≤ k < 2 q`: `v_q ≥ -1`
    have hq2_le : 2 * q ≤ q ^ (1 + 1) := by
      have := hq.out.two_le; change 2 * q ≤ q ^ 2; nlinarith
    have hk_sq : k < q ^ (1 + 1) := by omega
    unfold Nclosed
    have hT0 : Zeta3.V q 0 (Tsum (2 : ℚ) c₁ c₂ c₃ ℓ) := by
      simpa using V_Tsum_of_lt (q := q) (L := 0) hq2 c₁ c₂ c₃ (by simpa using hℓ)
    have h1 : Zeta3.V q 1
        ((2 : ℚ) ^ ℓ * (Zeta3.gbinom (-(ℓ : ℤ)) k : ℚ) * ((u : ℚ) - Tsum (2 : ℚ) c₁ c₂ c₃ ℓ)) :=
      Zeta3.V_mono (Zeta3.V_mem_mul (mul_mem (pow_mem (natCast_mem (Zeta3.pIntRing q) 2) ℓ) (intCast_mem (Zeta3.pIntRing q) _))
        (Zeta3.V_sub (Zeta3.V_of_mem (intCast_mem (Zeta3.pIntRing q) u) 0) hT0)) (by omega)
    have h2 : Zeta3.V q 1
        (((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) *
          ∑ r ∈ range k, qc ℓ k r * m0val ((2 : ℚ) - 1)⁻¹ r) := by
      have ha : Zeta3.V q 0 ((c₁ : ℚ) + (c₃ : ℚ) * (harmonic ℓ : ℚ)) :=
        Zeta3.V_add (Zeta3.V_of_mem (intCast_mem (Zeta3.pIntRing q) c₁) 0)
          (Zeta3.V_int_mul c₃ (V_harmonic_of_lt (q := q) (L := 0) (by simpa using hℓ)))
      have hb : Zeta3.V q 1 (∑ r ∈ range k, qc ℓ k r * m0val ((2 : ℚ) - 1)⁻¹ r) :=
        Zeta3.V_sum _ _ fun r _ => by
          rw [mul_comm]; exact Zeta3.V_mem_mul (m0val_one_mem r) (V_qc_of_lt hk_sq)
      simpa using Zeta3.V_mul ha hb
    have h3 : Zeta3.V q 1
        ((c₃ : ℚ) * ∑ r ∈ range k, qc ℓ k r * m1val ((2 : ℚ) - 1)⁻¹ r) := by
      refine Zeta3.V_int_mul c₃ (Zeta3.V_sum _ _ fun r hr => ?_)
      have hrk : r < k := mem_range.mp hr
      by_cases hrq : r < q
      · simpa using Zeta3.V_mul (V_qc_of_lt (q := q) (ℓ := ℓ) (r := r) hk_sq)
          (V_m1val_one_of_lt (q := q) (L := 0) (by simpa using hrq))
      · simpa using Zeta3.V_mul (V_qc_zero_of_ge (q := q) (ℓ := ℓ) (by omega) hk2)
          (V_m1val_one_of_lt (q := q) (L := 1) (by omega))
    have h4 : Zeta3.V q 1
        ((c₂ : ℚ) * ∑ r ∈ range k, qc ℓ k r * ∑ j ∈ range r, dcoef r j * m0val ((2 : ℚ) - 1)⁻¹ j) := by
      refine Zeta3.V_int_mul c₂ (Zeta3.V_sum _ _ fun r hr => ?_)
      have hrk : r < k := mem_range.mp hr
      by_cases hrq : r < q
      · have hinner : Zeta3.V q 0 (∑ j ∈ range r, dcoef r j * m0val ((2 : ℚ) - 1)⁻¹ j) :=
          Zeta3.V_sum _ _ fun j hj => by
            rw [mul_comm]
            exact Zeta3.V_mem_mul (m0val_one_mem j)
              (V_dcoef_of_lt (q := q) (L := 0) (mem_range.mp hj) (by simpa using hrq))
        simpa using Zeta3.V_mul (V_qc_of_lt (q := q) (ℓ := ℓ) (r := r) hk_sq) hinner
      · have hinner : Zeta3.V q 1 (∑ j ∈ range r, dcoef r j * m0val ((2 : ℚ) - 1)⁻¹ j) :=
          Zeta3.V_sum _ _ fun j hj => by
            rw [mul_comm]
            exact Zeta3.V_mem_mul (m0val_one_mem j)
              (V_dcoef_of_lt (q := q) (L := 1) (mem_range.mp hj) (by omega))
        simpa using Zeta3.V_mul (V_qc_zero_of_ge (q := q) (ℓ := ℓ) (by omega) hk2) hinner
    exact Zeta3.V_sub (Zeta3.V_sub (Zeta3.V_add h1 h2) h3) h4
  · -- `2 q ≤ k`: `v_q ≥ -2`
    have hℓ_sq : ℓ < q ^ (1 + 1) := by
      have hq1 : q ≤ q ^ (1 + 1) := Nat.le_self_pow (by omega) q
      omega
    exact V_Nclosed_small (q := q) (L := 1) hq2 c₁ c₂ c₃ u hℓ_sq (by omega)

theorem V_Nmat_entry (c₁ c₂ c₃ u : ℤ) (m K : ℕ) (j k : Fin m) {e : ℕ}
    (h : ∀ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2), Zeta3.V q e (Nclosed (2 : ℚ) c₁ c₂ c₃ u ℓ (k : ℕ))) :
    Zeta3.V q e (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ) j k) := by
  unfold Nmat
  refine Zeta3.V_sum _ _ fun ℓ hℓ => ?_
  rw [Nfun_closed (2 : ℚ) (c₁ : ℚ) (c₂ : ℚ) (c₃ : ℚ) (u : ℚ) (mem_Ico.mp hℓ).1 (k : ℕ)]
  exact Zeta3.V_mem_mul (mul_mem (Zeta3.neg_one_pow_mem _) (natCast_mem (Zeta3.pIntRing q) _)) (h ℓ hℓ)

theorem card_bad2 {m K : ℕ} (hmK : m ≤ K) (q : ℕ) :
    ((range m).filter fun j => q ≤ j + (K - m) + 1).card = Bp m K q := by
  have heq : (range m).filter (fun j => q ≤ j + (K - m) + 1) = Ico (q - (K - m + 1)) m := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [heq, Nat.card_Ico, Bp]
  omega

/-- Odd-prime clearing theorem: `(q : ℚ) ^ Eexp2 m K q * det 𝒩(2; u) ∈ ℤ_{(q)}`. -/
theorem val_odd_Nmat_det (hq2 : q ≠ 2) (c₁ c₂ c₃ : ℤ) {m K : ℕ} (hmK : m ≤ K) (u : ℤ) :
    (q : ℚ) ^ Eexp2 m K q * (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det ∈ Zeta3.pIntRing q := by
  unfold Eexp2
  split_ifs with hbig hsmall
  · -- `K < q`: every entry is `q`-integral
    rw [pow_zero, one_mul]
    refine Zeta3.det_mem_of_entries _ fun j k => ?_
    have h0 := V_Nmat_entry (q := q) c₁ c₂ c₃ u m K j k (e := 0) fun ℓ hℓ => by
      have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
      have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
      simpa using V_Nclosed_small (q := q) (L := 0) hq2 c₁ c₂ c₃ u
        (by rw [zero_add, pow_one]; omega) (by rw [zero_add, pow_one]; omega)
    simpa [Zeta3.V] using h0
  · -- `q² ≤ K`: every entry has `v_q ≥ -2 ⌊log_q K⌋`
    set L : ℕ := Nat.log q K
    have hKL : K < q ^ (L + 1) := Nat.lt_pow_succ_log_self hq.out.one_lt K
    have hscale := Zeta3.det_scale_mem (q := q) (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ))
      (fun _ => 2 * L) (fun _ => 0) fun j k => by
        rw [add_zero]
        exact V_Nmat_entry (q := q) c₁ c₂ c₃ u m K j k (e := 2 * L) fun ℓ hℓ => by
          have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
          have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
          exact V_Nclosed_small (q := q) (L := L) hq2 c₁ c₂ c₃ u (by omega) (by omega)
    have hsum : (∑ _i : Fin m, 2 * L) + (∑ _j : Fin m, 0) = eSmall2 m K q := by
      simp [eSmall2]; ring
    rwa [hsum] at hscale
  · -- `q ≤ K ∧ K < q²`: take the minimum of the three row/column scalings `b ∈ {2, 1, 0}`
    have hKsq : K < q ^ 2 := by nlinarith
    have hK11 : K < q ^ (1 + 1) := hKsq
    have hbad_card : (univ.filter fun j : Fin m => q ≤ (j : ℕ) + (K - m) + 1).card = Bp m K q := by
      rw [← card_bad2 hmK q]
      refine Finset.card_bij (fun j _ => (j : ℕ))
        (fun j hj => mem_filter.mpr ⟨mem_range.mpr j.2, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, (mem_range.mp (mem_filter.mp hj).1)⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
    have hgood_card : (univ.filter fun j : Fin m => ¬ q ≤ (j : ℕ) + (K - m) + 1).card = m - Bp m K q := by
      have htot : (univ.filter fun j : Fin m => q ≤ (j : ℕ) + (K - m) + 1).card +
          (univ.filter fun j : Fin m => ¬ q ≤ (j : ℕ) + (K - m) + 1).card =
          (univ : Finset (Fin m)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.filter_union_filter_not_eq]
      rw [hbad_card, card_univ, Fintype.card_fin] at htot
      omega
    have hB : Zeta3.V q (2 * m) (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det := by
      have hscale := Zeta3.det_scale_mem (q := q) (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ))
        (fun _ => 2) (fun _ => 0) fun j k => by
          rw [add_zero]
          exact V_Nmat_entry (q := q) c₁ c₂ c₃ u m K j k (e := 2) fun ℓ hℓ => by
            have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
            have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
            exact V_Nclosed_small (q := q) (L := 1) hq2 c₁ c₂ c₃ u (by omega) (by omega)
      have hsum : (∑ _i : Fin m, 2) + (∑ _j : Fin m, 0) = 2 * m := by simp; ring
      rwa [hsum] at hscale
    have h1 : Zeta3.V q (2 * Bp m K q + (m - Bp m K q) + ∑ k ∈ range m, (cq2 q k - 1))
        (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det := by
      have hscale := Zeta3.det_scale_mem (q := q) (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ))
        (fun j => if q ≤ (j : ℕ) + (K - m) + 1 then 2 else 1)
        (fun k => cq2 q (k : ℕ) - 1) fun j k => by
          refine V_Nmat_entry (q := q) c₁ c₂ c₃ u m K j k fun ℓ hℓ => ?_
          have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
          have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
          split_ifs with hbad
          · exact Zeta3.V_mono (V_Nclosed_small (q := q) (L := 1) hq2 c₁ c₂ c₃ u (by omega) (by omega)) (by omega)
          · have hℓq : ℓ < q := by have := (mem_Ico.mp hℓ).2; omega
            exact Zeta3.V_mono (V_Nclosed_good hq2 c₁ c₂ c₃ u hKsq hℓq hkK) (by omega)
      have hsum_a : ∑ j : Fin m, (if q ≤ (j : ℕ) + (K - m) + 1 then 2 else 1) =
          2 * Bp m K q + (m - Bp m K q) := by
        rw [Finset.sum_ite, sum_const, sum_const, hbad_card, hgood_card, smul_eq_mul, smul_eq_mul]
        ring
      have hsum_b : ∑ k : Fin m, (cq2 q (k : ℕ) - 1) = ∑ k ∈ range m, (cq2 q k - 1) :=
        Fin.sum_univ_eq_sum_range (fun k => cq2 q k - 1) m
      rwa [hsum_a, hsum_b] at hscale
    have h0 : Zeta3.V q (2 * Bp m K q + ∑ k ∈ range m, cq2 q k)
        (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det := by
      have hscale := Zeta3.det_scale_mem (q := q) (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ))
        (fun j => if q ≤ (j : ℕ) + (K - m) + 1 then 2 else 0)
        (fun k => cq2 q (k : ℕ)) fun j k => by
          refine V_Nmat_entry (q := q) c₁ c₂ c₃ u m K j k fun ℓ hℓ => ?_
          have hℓK : ℓ ≤ K := by have := (mem_Ico.mp hℓ).2; have := j.2; omega
          have hkK : (k : ℕ) < K := lt_of_lt_of_le k.2 hmK
          split_ifs with hbad
          · exact Zeta3.V_mono (V_Nclosed_small (q := q) (L := 1) hq2 c₁ c₂ c₃ u (by omega) (by omega)) (by omega)
          · have hℓq : ℓ < q := by have := (mem_Ico.mp hℓ).2; omega
            simpa using V_Nclosed_good hq2 c₁ c₂ c₃ u hKsq hℓq hkK
      have hsum_a : ∑ j : Fin m, (if q ≤ (j : ℕ) + (K - m) + 1 then 2 else 0) = 2 * Bp m K q := by
        rw [Finset.sum_ite, sum_const, sum_const_zero, add_zero, hbad_card, smul_eq_mul]; ring
      have hsum_b : ∑ k : Fin m, cq2 q (k : ℕ) = ∑ k ∈ range m, cq2 q k :=
        Fin.sum_univ_eq_sum_range (fun k => cq2 q k) m
      rwa [hsum_a, hsum_b] at hscale
    unfold eLarge2
    rcases le_total (2 * m) (min (2 * Bp m K q + (m - Bp m K q) + ∑ k ∈ range m, (cq2 q k - 1))
        (2 * Bp m K q + ∑ k ∈ range m, cq2 q k)) with hle | hle
    · rw [min_eq_left hle]; exact hB
    · rw [min_eq_right hle]
      rcases le_total (2 * Bp m K q + (m - Bp m K q) + ∑ k ∈ range m, (cq2 q k - 1))
          (2 * Bp m K q + ∑ k ∈ range m, cq2 q k) with hle2 | hle2
      · rw [min_eq_left hle2]; exact h1
      · rw [min_eq_right hle2]; exact h0

end oddPrime

/-! ## Global integrality `Drat m K * Ndet m K c₁ c₂ c₃ u ∈ ℤ` -/

theorem Drat_mul_det_mem (c₁ c₂ c₃ : ℤ) {m K : ℕ} (hmK : m ≤ K) (u : ℤ)
    (q : ℕ) [hq : Fact q.Prime] :
    Drat m K * (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det ∈ Zeta3.pIntRing q := by
  by_cases hq2 : q = 2
  · subst hq2
    unfold Drat
    rw [mul_assoc]
    exact mul_mem (natCast_mem (Zeta3.pIntRing 2) _) (val_two_Nmat_det c₁ c₂ c₃ hmK u)
  · unfold Drat
    have h2mem := two_zpow_mem (q := q) hq2 (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ))
    by_cases hqK : q ∈ ((range (K + 1)).filter Nat.Prime).erase 2
    · have hD : (Dodd m K : ℚ) = (q : ℚ) ^ Eexp2 m K q *
          ((∏ x ∈ (((range (K + 1)).filter Nat.Prime).erase 2).erase q, x ^ Eexp2 m K x : ℕ) : ℚ) := by
        rw [Dodd, ← Finset.mul_prod_erase _ _ hqK, Nat.cast_mul, Nat.cast_pow]
      rw [hD]
      have heq : (q : ℚ) ^ Eexp2 m K q *
          ((∏ x ∈ (((range (K + 1)).filter Nat.Prime).erase 2).erase q, x ^ Eexp2 m K x : ℕ) : ℚ) *
          (2 : ℚ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ)) *
          (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det =
          (((∏ x ∈ (((range (K + 1)).filter Nat.Prime).erase 2).erase q, x ^ Eexp2 m K x : ℕ) : ℚ) *
            (2 : ℚ) ^ (((2 * m * Nat.log 2 K : ℕ) : ℤ) - (V2 m : ℤ))) *
          ((q : ℚ) ^ Eexp2 m K q * (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det) := by ring
      rw [heq]
      exact mul_mem (mul_mem (natCast_mem (Zeta3.pIntRing q) _) h2mem)
        (val_odd_Nmat_det hq2 c₁ c₂ c₃ hmK u)
    · have hbig : K < q := by
        simp only [mem_erase, mem_filter, mem_range, not_and] at hqK
        by_contra h
        exact hqK hq2 (by omega) hq.out
      have h0 := val_odd_Nmat_det hq2 c₁ c₂ c₃ hmK u
      rw [Eexp2, if_pos hbig, pow_zero, one_mul] at h0
      exact mul_mem (mul_mem (natCast_mem (Zeta3.pIntRing q) _) h2mem) h0

/-- Casting `Nmat` from `ℚ` to `ℝ`. -/
theorem Nmat_rat_cast (c₁ c₂ c₃ : ℤ) (m K : ℕ) (u : ℤ) :
    ((Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det : ℝ) = Ndet m K c₁ c₂ c₃ u := by
  have hmat : (Rat.castHom ℝ).mapMatrix (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)) =
      Nmat (2 : ℝ) c₁ c₂ c₃ m K (u : ℝ) := by
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, Nmat, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    refine sum_congr rfl fun ℓ hℓ => ?_
    congr 1
    rw [Nfun_closed (2 : ℚ) (c₁ : ℚ) (c₂ : ℚ) (c₃ : ℚ) (u : ℚ) (mem_Ico.mp hℓ).1 (k : ℕ),
      Nfun_closed (2 : ℝ) (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) (u : ℝ) (mem_Ico.mp hℓ).1 (k : ℕ)]
    unfold Nclosed Tsum qc dcoef
    have hm0 : ∀ r : ℕ, ((m0val ((2 : ℚ) - 1)⁻¹ r : ℚ) : ℝ) = m0val ((2 : ℝ) - 1)⁻¹ r := by
      intro r; cases r <;> simp [m0val]
    have hm1 : ∀ r : ℕ, ((m1val ((2 : ℚ) - 1)⁻¹ r : ℚ) : ℝ) = m1val ((2 : ℝ) - 1)⁻¹ r := by
      intro r; cases r <;> simp [m1val]
    push_cast [hm0, hm1]
    rfl
  rw [Ndet, ← hmat, ← RingHom.map_det, Rat.coe_castHom]

/-- **Lemma 3.3(1) at `α = 2`**: `Drat m K * Ndet m K c₁ c₂ c₃ u ∈ ℤ` for all `c₁, c₂, c₃, u : ℤ`. -/
theorem Drat_mul_Ndet_int {m K : ℕ} (hmK : m ≤ K) (c₁ c₂ c₃ u : ℤ) :
    ∃ z : ℤ, (Drat m K : ℝ) * Ndet m K c₁ c₂ c₃ u = (z : ℝ) := by
  obtain ⟨z, hz⟩ := Zeta3.exists_int_of_forall_mem
    (Drat m K * (Nmat (2 : ℚ) c₁ c₂ c₃ m K (u : ℚ)).det)
    (fun q _ => Drat_mul_det_mem c₁ c₂ c₃ hmK u q)
  refine ⟨z, ?_⟩
  rw [← Nmat_rat_cast, ← Rat.cast_mul, hz, Rat.cast_intCast]

end FourNum.Denom
