module

public import Mathlib
public import HexagonProofs.EntryCongr

@[expose] public section

/-!
# Lemma 2: the denominator bound (A)

`DenomBound` is split into
* `DBval`: for every prime `q`, `q^{E(q)} · det 𝒩^{(N,m)}(X₀)` is `q`-integral (Lemmas 2.2–2.3), with
  the explicit exponent `E(q) = Eexp N m q`;
* `DBsize`: `log Δ = Σ_{q ≤ K} E(q) log q ≤ (κA + ε) m²` for `m = 8p`, `N = p` (Lemma 2.4).

This file proves `DenomBound` from these two statements.
-/

namespace Zeta3

open Finset Polynomial Matrix Filter

/-! ## The exponents -/

/-- The number of bad rows (`N + j + 1 ≥ q`) of `𝒩^{(N,m)}`. -/
def nBad (N m q : ℕ) : ℕ := min m (N + m + 1 - q)

/-- The column exponent `c_q(k)`. -/
def cq (q k : ℕ) : ℕ := if k < q then 0 else if k < 2 * q then 2 else 3

/-- `e_q = min_{b ∈ {0,1,3}} (b·#bad + Σ_k max(c_q(k), 3 - b))`. -/
def eLarge (N m q : ℕ) : ℕ :=
  min (3 * m) (min (nBad N m q + ∑ k ∈ range m, max (cq q k) 2)
    (3 * nBad N m q + ∑ k ∈ range m, cq q k))

/-- The exponent for small primes, `m (3 ⌊log_q K⌋ + 1)`. -/
def eSmall (N m q : ℕ) : ℕ := m * (3 * Nat.log q (N + m) + 1)

/-- The exponent `E(q)` of the prime `q` in the clearing integer. -/
def Eexp (N m q : ℕ) : ℕ :=
  if N + m < q then 0 else if q * q ≤ N + m ∨ q = 2 then eSmall N m q else eLarge N m q

/-- The clearing integer `Δ_{N,m} = ∏_{q ≤ K} q^{E(q)}`. -/
def Delta (N m : ℕ) : ℕ := ∏ q ∈ (range (N + m + 1)).filter Nat.Prime, q ^ Eexp N m q

/-- Lemmas 2.2–2.3: `q^{E(q)} det 𝒩(X₀)` is `q`-integral for every prime `q`. -/
def DBval (c : Coeffs) (N m : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (X0 : ℤ), (q : ℚ) ^ Eexp N m q * (D c N m).eval (X0 : ℚ) ∈ pIntRing q

/-- Lemma 2.4: the size of the clearing integer. -/
def DBsize : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, Nat.Prime p →
    Real.log (Delta p (8 * p)) ≤ (κA + ε) * ((8 * p : ℕ) : ℝ) ^ 2

/-! ## Determinants of scaled matrices -/

section scaling
variable {q : ℕ} [hq : Fact q.Prime]

theorem det_mem_of_entries {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ)
    (h : ∀ i j, M i j ∈ pIntRing q) : M.det ∈ pIntRing q := by
  set M' : Matrix n n (pIntRing q) := of fun i j => ⟨M i j, h i j⟩
  have e : M = (pIntRing q).subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [e, ← RingHom.map_det]
  exact (M'.det).2

/-- Scaling rows by `q^{a_i}` and columns by `q^{b_j}`. -/
theorem det_scale_mem {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ) (a b : n → ℕ)
    (h : ∀ i j, (q : ℚ) ^ (a i + b j) * M i j ∈ pIntRing q) :
    (q : ℚ) ^ (∑ i, a i + ∑ j, b j) * M.det ∈ pIntRing q := by
  have key : (diagonal (fun i => (q : ℚ) ^ a i) * M * diagonal (fun j => (q : ℚ) ^ b j)).det =
      (q : ℚ) ^ (∑ i, a i + ∑ j, b j) * M.det := by
    rw [det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, pow_add]
    ring
  rw [← key]
  apply det_mem_of_entries
  intro i j
  rw [mul_diagonal, diagonal_mul]
  convert h i j using 1
  ring

theorem pow_mul_mem_of_le {x : ℚ} {a a' : ℕ} (h : (q : ℚ) ^ a * x ∈ pIntRing q) (ha : a ≤ a') :
    (q : ℚ) ^ a' * x ∈ pIntRing q := by
  have e : (q : ℚ) ^ a' * x = (q : ℚ) ^ (a' - a) * ((q : ℚ) ^ a * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  rw [e]
  exact mul_mem (pow_mem (natCast_mem _ q) _) h

theorem not_dvd_den_of_mem {x : ℚ} (hx : x ∈ pIntRing q) : ¬ q ∣ x.den := by
  intro hd
  have h1 : ‖((x.den : ℕ) : ℚ_[q])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hd
  have h2 : ((x.num : ℤ) : ℚ_[q]) = (x : ℚ_[q]) * ((x.den : ℕ) : ℚ_[q]) := by
    have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have := congrArg (fun r : ℚ => (r : ℚ_[q])) e
    push_cast at this
    exact this
  have h3 : ‖((x.num : ℤ) : ℚ_[q])‖ < 1 := by
    rw [h2, norm_mul]
    calc ‖(x : ℚ_[q])‖ * ‖((x.den : ℕ) : ℚ_[q])‖ ≤ 1 * ‖((x.den : ℕ) : ℚ_[q])‖ :=
          mul_le_mul_of_nonneg_right (mem_pIntRing.mp hx) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h1
  have h4 : (q : ℤ) ∣ x.num := Padic.norm_intCast_lt_one_iff.mp h3
  have h5 : q ∣ x.num.natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]
    exact (dvd_abs _ _).mpr h4
  have h6 := Nat.dvd_gcd h5 hd
  rw [x.reduced.gcd_eq_one] at h6
  exact hq.out.one_lt.ne' (Nat.dvd_one.mp h6)

end scaling

/-- A rational that is `q`-integral for every prime `q` is an integer. -/
theorem exists_int_of_forall_mem (x : ℚ) (h : ∀ (q : ℕ) [Fact q.Prime], x ∈ pIntRing q) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, ?_⟩
  have hden : x.den = 1 := by
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have := Fact.mk hqp
    exact not_dvd_den_of_mem (h q) hqd
  exact ((Rat.den_eq_one_iff x).mp hden).symm

/-! ## From `DBval` and `DBsize` to `DenomBound` -/

theorem Delta_pos (N m : ℕ) : 0 < Delta N m :=
  Finset.prod_pos fun q hq => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp hq).2) _

theorem Delta_mul_mem (c : Coeffs) (N m : ℕ) (hv : DBval c N m) (X0 : ℤ) (q : ℕ) [hq : Fact q.Prime] :
    (Delta N m : ℚ) * (D c N m).eval (X0 : ℚ) ∈ pIntRing q := by
  by_cases hqK : q ∈ (range (N + m + 1)).filter Nat.Prime
  · have hΔ : (Delta N m : ℚ) = (q : ℚ) ^ (Eexp N m q) *
        ((∏ x ∈ ((range (N + m + 1)).filter Nat.Prime).erase q, x ^ Eexp N m x : ℕ) : ℚ) := by
      rw [Delta, ← Finset.mul_prod_erase _ _ hqK, Nat.cast_mul, Nat.cast_pow]
    rw [hΔ]
    have e : ∀ R ev : ℚ, (q : ℚ) ^ (Eexp N m q) * R * ev = R * ((q : ℚ) ^ (Eexp N m q) * ev) := by
      intro R ev
      ring
    rw [e]
    exact mul_mem (natCast_mem _ _) (hv q X0)
  · have hbig : N + m < q := by
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hqK
      by_contra h
      exact hqK (by omega) hq.out
    have h0 := hv q X0
    rw [Eexp, if_pos hbig, pow_zero, one_mul] at h0
    exact mul_mem (natCast_mem _ _) h0

theorem log_Delta (N m : ℕ) :
    Real.log (Delta N m) = ∑ q ∈ (range (N + m + 1)).filter Nat.Prime, (Eexp N m q : ℝ) * Real.log q := by
  rw [Delta, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun q _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro q hq
    have := (Finset.mem_filter.mp hq).2.pos
    positivity

/-- **(A) from Lemmas 2.2–2.4.** -/
theorem denomBound_of (c : Coeffs) (hv : ∀ p : ℕ, p.Prime → DBval c p (8 * p)) (hs : DBsize) :
    DenomBound c := by
  intro ε hε
  filter_upwards [hs ε hε] with p hp hpp
  refine ⟨Delta p (8 * p), Delta_pos _ _, hp hpp, fun X0 => ?_⟩
  exact exists_int_of_forall_mem _ fun q _ => Delta_mul_mem c p (8 * p) (hv p hpp) X0 q

end Zeta3
