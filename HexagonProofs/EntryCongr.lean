module

public import Mathlib
public import HexagonProofs.Lemma4
public import HexagonProofs.Lucas

@[expose] public section

/-!
# Lemma 4, Steps 1–2: the entrywise congruence

Reduction modulo `p` of `p`-integral rationals (`rd`), its ring-homomorphism properties on the
subring `pIntRing p`, and the bookkeeping lemmas used to reduce the entries of `p³ L(X₀)`.
-/

namespace Zeta3

open Finset Polynomial

section rd
variable {p : ℕ} [hp : Fact p.Prime]

/-- Lift of a rational to `ℤ_[p]` (junk value `0` if it is not `p`-integral). -/
noncomputable def lz (p : ℕ) [Fact p.Prime] (q : ℚ) : ℤ_[p] := by
  classical
  exact if h : q ∈ pIntRing p then Padic.lift (q : ℚ_[p]) (mem_pIntRing.mp h) else 0

/-- Reduction modulo `p` of a `p`-integral rational. -/
noncomputable def rd (p : ℕ) [Fact p.Prime] (q : ℚ) : ZMod p := PadicInt.toZMod (lz p q)

theorem lz_coe {q : ℚ} (hq : q ∈ pIntRing p) : ((lz p q : ℤ_[p]) : ℚ_[p]) = q := by
  rw [lz, dif_pos hq]
  rfl

theorem lz_add {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p) :
    lz p (q + r) = lz p q + lz p r := by
  apply PadicInt.ext
  rw [PadicInt.coe_add, lz_coe (add_mem hq hr), lz_coe hq, lz_coe hr, Rat.cast_add]

theorem lz_mul {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p) :
    lz p (q * r) = lz p q * lz p r := by
  apply PadicInt.ext
  rw [PadicInt.coe_mul, lz_coe (mul_mem hq hr), lz_coe hq, lz_coe hr, Rat.cast_mul]

theorem lz_intCast (z : ℤ) : lz p (z : ℚ) = (z : ℤ_[p]) := by
  apply PadicInt.ext
  rw [lz_coe (intCast_mem _ z), PadicInt.coe_intCast, Rat.cast_intCast]

theorem rd_add {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p) :
    rd p (q + r) = rd p q + rd p r := by
  rw [rd, lz_add hq hr, map_add]
  rfl

theorem rd_mul {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p) :
    rd p (q * r) = rd p q * rd p r := by
  rw [rd, lz_mul hq hr, map_mul]
  rfl

theorem rd_intCast (z : ℤ) : rd p (z : ℚ) = (z : ZMod p) := by
  rw [rd, lz_intCast, map_intCast]

theorem rd_natCast (n : ℕ) : rd p (n : ℚ) = (n : ZMod p) := by
  have := rd_intCast (p := p) (n : ℤ)
  push_cast at this
  exact this

theorem rd_zero : rd p 0 = 0 := by
  have := rd_intCast (p := p) 0
  push_cast at this
  exact this

theorem rd_one : rd p 1 = 1 := by
  have := rd_intCast (p := p) 1
  push_cast at this
  exact this

theorem rd_neg {q : ℚ} (hq : q ∈ pIntRing p) : rd p (-q) = -rd p q := by
  have h := rd_add hq (neg_mem hq)
  rw [add_neg_cancel, rd_zero] at h
  linear_combination -h

theorem rd_sub {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p) :
    rd p (q - r) = rd p q - rd p r := by
  rw [sub_eq_add_neg, rd_add hq (neg_mem hr), rd_neg hr, sub_eq_add_neg]

theorem rd_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ∈ pIntRing p) :
    rd p (∑ i ∈ s, f i) = ∑ i ∈ s, rd p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rd_zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      rd_add (hf a (mem_insert_self a s)) (sum_mem fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem rd_pow {q : ℚ} (hq : q ∈ pIntRing p) (n : ℕ) : rd p (q ^ n) = rd p q ^ n := by
  induction n with
  | zero => simpa using rd_one
  | succ n ih => rw [pow_succ, rd_mul (pow_mem hq n) hq, ih, pow_succ]

theorem rd_eq_zero {q : ℚ} (hq : ‖(q : ℚ_[p])‖ < 1) : rd p q = 0 := by
  have hq' : q ∈ pIntRing p := mem_pIntRing.mpr hq.le
  rw [rd, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits, PadicInt.norm_def, lz_coe hq']
  exact hq

theorem norm_sub_lt_one_of_rd {q r : ℚ} (hq : q ∈ pIntRing p) (hr : r ∈ pIntRing p)
    (h : rd p q = rd p r) : ‖((q - r : ℚ) : ℚ_[p])‖ < 1 := by
  have hk : lz p q - lz p r ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
    PadicInt.coe_sub, lz_coe hq, lz_coe hr] at hk
  rw [Rat.cast_sub]
  exact hk

theorem rd_p : rd p (p : ℚ) = 0 := by
  rw [rd_natCast, ZMod.natCast_self]

theorem natCast_inv_mem {n : ℕ} (hn : ¬ p ∣ n) : ((n : ℚ)⁻¹) ∈ pIntRing p := by
  rw [mem_pIntRing]
  apply Padic.norm_rat_le_one
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  rw [Rat.inv_natCast_den, if_neg hn0]
  exact hn

theorem rd_inv_natCast {n : ℕ} (hn : ¬ p ∣ n) : rd p ((n : ℚ)⁻¹) = ((n : ZMod p))⁻¹ := by
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    exact_mod_cast this
  have h1 : rd p ((n : ℚ)⁻¹) * (n : ZMod p) = 1 := by
    rw [← rd_natCast, ← rd_mul (natCast_inv_mem hn) (natCast_mem _ n), inv_mul_cancel₀ hn0, rd_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem not_dvd_of_lt_sq {n : ℕ} (hn : 0 < n) (hn2 : p * n < p ^ 2) : ¬ p ∣ n := by
  rintro ⟨n2, rfl⟩
  have hp0 := hp.out.pos
  have : n2 = 0 := by
    by_contra h
    have h1 : 1 ≤ n2 := Nat.pos_of_ne_zero h
    have : p * p ≤ p * (p * n2) := Nat.mul_le_mul_left p (by nlinarith)
    nlinarith
  subst this
  simp at hn

theorem pdiv_mem {n : ℕ} (hn : 0 < n) (hn2 : n < p ^ 2) : ((p : ℚ) / n) ∈ pIntRing p := by
  by_cases hd : p ∣ n
  · obtain ⟨n1, rfl⟩ := hd
    have hn1pos : 0 < n1 := Nat.pos_of_mul_pos_left hn
    have hn1 : ¬ p ∣ n1 := not_dvd_of_lt_sq hn1pos hn2
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have : (p : ℚ) / ((p * n1 : ℕ) : ℚ) = ((n1 : ℚ))⁻¹ := by
      push_cast
      field_simp
    rw [this]
    exact natCast_inv_mem hn1
  · rw [div_eq_mul_inv]
    exact mul_mem (natCast_mem _ p) (natCast_inv_mem hd)

theorem rd_pdiv {n : ℕ} (hn : 0 < n) (hn2 : n < p ^ 2) :
    rd p ((p : ℚ) / n) = if p ∣ n then (((n / p : ℕ) : ZMod p))⁻¹ else 0 := by
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    obtain ⟨n1, rfl⟩ := hd
    have hn1pos : 0 < n1 := Nat.pos_of_mul_pos_left hn
    have hn1 : ¬ p ∣ n1 := not_dvd_of_lt_sq hn1pos hn2
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have : (p : ℚ) / ((p * n1 : ℕ) : ℚ) = ((n1 : ℚ))⁻¹ := by
      push_cast
      field_simp
    rw [this, rd_inv_natCast hn1, Nat.mul_div_cancel_left _ hp.out.pos]
  · rw [if_neg hd, div_eq_mul_inv, rd_mul (natCast_mem _ p) (natCast_inv_mem hd), rd_p, zero_mul]

end rd

/-! ## Sums over `u` with `p ∣ u + 1` -/

theorem sum_range_dvd {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : 0 < p) (g : ℕ → M)
    (hg : ∀ u, ¬ p ∣ u + 1 → g u = 0) (k : ℕ) :
    ∑ u ∈ range k, g u = ∑ u1 ∈ range (k / p), g (u1 * p + (p - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.succ_div]
    by_cases h : p ∣ k + 1
    · rw [if_pos h, sum_range_succ]
      obtain ⟨c, hc⟩ := h
      have hc1 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · exact h0
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hk : k = p * c' + (p - 1) := by rw [mul_add, mul_one] at hc; omega
      have hkd : k / p = c' := by
        rw [hk, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hkd]
      congr 2
      rw [hk, mul_comm]
    · rw [if_neg h, hg k h, add_zero, add_zero]

/-! ## Step 1: reduction of the pieces of `p³ N_ℓ` -/

section pieces
variable {p : ℕ} [hp : Fact p.Prime]

theorem neg_one_pow_mp {R : Type*} [Ring R] (hodd : Odd p) (t1 : ℕ) :
    (-1 : R) ^ (t1 * p + (p - 1)) = (-1) ^ t1 := by
  have he : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
  rw [pow_add, Even.neg_one_pow he, mul_one, mul_comm, pow_mul, Odd.neg_one_pow hodd]

theorem rd_neg_one_pow (t : ℕ) : rd p ((-1 : ℚ) ^ t) = (-1 : ZMod p) ^ t := by
  have := rd_intCast (p := p) ((-1 : ℤ) ^ t)
  push_cast at this
  exact this

theorem neg_one_pow_mem (t : ℕ) : ((-1 : ℚ) ^ t) ∈ pIntRing p :=
  pow_mem (neg_mem (one_mem _)) t

theorem mp_succ (t1 : ℕ) : t1 * p + (p - 1) + 1 = (t1 + 1) * p := by
  have := hp.out.pos
  rw [add_mul, one_mul]
  omega

theorem rd_pdiv_dvd {n : ℕ} (hn : 0 < n) (hn2 : n < p ^ 2) :
    rd p ((p : ℚ) / ((n : ℕ) : ℚ)) = if p ∣ n then (((n / p : ℕ) : ZMod p))⁻¹ else 0 :=
  rd_pdiv hn hn2

theorem inv_succ_mem {i n : ℕ} (hi : i < n) (hn : n < p) : (((i + 1 : ℕ) : ℚ)⁻¹) ∈ pIntRing p :=
  natCast_inv_mem (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))

/-! ### Harmonic sums -/

omit hp in
theorem pH_eq (s A : ℕ) : (p : ℚ) ^ s * H s A = ∑ i ∈ range A, ((p : ℚ) / ((i + 1 : ℕ) : ℚ)) ^ s := by
  rw [H, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [div_pow]
  ring

theorem pH_mem (s : ℕ) {A : ℕ} (hA : A < p ^ 2) : (p : ℚ) ^ s * H s A ∈ pIntRing p := by
  rw [pH_eq]
  exact sum_mem fun i hi => pow_mem (pdiv_mem (Nat.succ_pos i) (by simp at hi; omega)) s

omit hp in
theorem H_eq_inv (s n : ℕ) : H s n = ∑ i ∈ range n, (((i + 1 : ℕ) : ℚ)⁻¹) ^ s := by
  rw [H]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [one_div, inv_pow]

theorem H_mem (s : ℕ) {n : ℕ} (hn : n < p) : H s n ∈ pIntRing p := by
  rw [H_eq_inv]
  exact sum_mem fun i hi => pow_mem (inv_succ_mem (by simpa using hi) hn) s

theorem rd_H (s : ℕ) {n : ℕ} (hn : n < p) :
    rd p (H s n) = ∑ i ∈ range n, (((i + 1 : ℕ) : ZMod p)⁻¹) ^ s := by
  rw [H_eq_inv, rd_sum _ _ (fun i hi => pow_mem (inv_succ_mem (by simpa using hi) hn) s)]
  refine sum_congr rfl fun i hi => ?_
  rw [rd_pow (inv_succ_mem (by simpa using hi) hn),
    rd_inv_natCast (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by simp at hi; omega))]

/-- `p³ H⁽³⁾_A ≡ H⁽³⁾_{⌊A/p⌋} (mod p)` for `A < p²`. -/
theorem rd_pH3 {A : ℕ} (hA : A < p ^ 2) : rd p ((p : ℚ) ^ 3 * H 3 A) = rd p (H 3 (A / p)) := by
  have hp0 := hp.out.pos
  have hAp : A / p < p := Nat.div_lt_of_lt_mul (by rw [← sq]; exact hA)
  have hmem : ∀ i ∈ range A, ((p : ℚ) / ((i + 1 : ℕ) : ℚ)) ^ 3 ∈ pIntRing p :=
    fun i hi => pow_mem (pdiv_mem (Nat.succ_pos i) (by simp at hi; omega)) 3
  rw [pH_eq, rd_sum _ _ hmem, rd_H 3 hAp]
  rw [Finset.sum_congr rfl (g := fun i => (if p ∣ i + 1 then (((i + 1) / p : ℕ) : ZMod p)⁻¹ else 0) ^ 3)
    (fun i hi => by
      rw [rd_pow (pdiv_mem (Nat.succ_pos i) (by simp at hi; omega)),
        rd_pdiv (Nat.succ_pos i) (by simp at hi; omega)])]
  rw [sum_range_dvd p hp0 _ (fun i h => by simp [h]) A]
  refine sum_congr rfl fun i1 _ => ?_
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0]

theorem rd_p_mul {q : ℚ} (hq : q ∈ pIntRing p) : rd p ((p : ℚ) * q) = 0 := by
  rw [rd_mul (natCast_mem _ p) hq, rd_p, zero_mul]

/-! ### `M₂` and `M₃` -/

omit hp in
theorem pM2b_eq (A : ℤ) (r : ℕ) : (p : ℚ) * M2b A r =
    ∑ t ∈ range (r + 1), (gbinom A (r - t) : ℚ) * (-1) ^ t * ((p : ℚ) / ((t + 1 : ℕ) : ℚ)) := by
  rw [M2b, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  push_cast
  ring

theorem pM2b_term_mem (A : ℤ) {r t : ℕ} (hr : r + 1 < p ^ 2) (ht : t ∈ range (r + 1)) :
    (gbinom A (r - t) : ℚ) * (-1) ^ t * ((p : ℚ) / ((t + 1 : ℕ) : ℚ)) ∈ pIntRing p :=
  mul_mem (mul_mem (intCast_mem _ _) (neg_one_pow_mem t))
    (pdiv_mem (Nat.succ_pos t) (by simp at ht; omega))

theorem pM2b_mem (A : ℤ) {r : ℕ} (hr : r + 1 < p ^ 2) : (p : ℚ) * M2b A r ∈ pIntRing p := by
  rw [pM2b_eq]
  exact sum_mem fun t ht => pM2b_term_mem A hr ht

theorem rd_pM2b (hodd : Odd p) (A : ℤ) {r : ℕ} (hr : r + 1 < p ^ 2) :
    rd p ((p : ℚ) * M2b A r) = ∑ t1 ∈ range ((r + 1) / p),
      (gbinom A (r - (t1 * p + (p - 1))) : ZMod p) * (-1) ^ t1 * ((t1 + 1 : ℕ) : ZMod p)⁻¹ := by
  have hp0 := hp.out.pos
  rw [pM2b_eq, rd_sum _ _ (fun t ht => pM2b_term_mem A hr ht)]
  rw [Finset.sum_congr rfl (g := fun t => (gbinom A (r - t) : ZMod p) * (-1) ^ t *
      (if p ∣ t + 1 then (((t + 1) / p : ℕ) : ZMod p)⁻¹ else 0)) (fun t ht => by
        have ht' : t + 1 < p ^ 2 := by simp at ht; omega
        rw [rd_mul (mul_mem (intCast_mem _ _) (neg_one_pow_mem t)) (pdiv_mem (Nat.succ_pos t) ht'),
          rd_mul (intCast_mem _ _) (neg_one_pow_mem t), rd_intCast, rd_neg_one_pow,
          rd_pdiv (Nat.succ_pos t) ht'])]
  rw [sum_range_dvd p hp0 _ (fun t h => by simp [h]) (r + 1)]
  refine sum_congr rfl fun t1 _ => ?_
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0, neg_one_pow_mp hodd]

theorem half_mem (h2 : p ≠ 2) : ((1 : ℚ) / 2) ∈ pIntRing p := by
  have e : ((1 : ℚ) / 2) = ((2 : ℕ) : ℚ)⁻¹ := by norm_num
  rw [e]
  exact natCast_inv_mem fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

theorem rd_half (h2 : p ≠ 2) : rd p ((1 : ℚ) / 2) = ((2 : ℕ) : ZMod p)⁻¹ := by
  have e : ((1 : ℚ) / 2) = ((2 : ℕ) : ℚ)⁻¹ := by norm_num
  rw [e]
  exact rd_inv_natCast fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

omit hp in
theorem p2M3b_eq (A : ℤ) (u : ℕ) : (p : ℚ) ^ 2 * M3b A u =
    -(1 / 2) * ∑ j ∈ range u,
      (-1) ^ j * ((p : ℚ) / ((j + 1 : ℕ) : ℚ)) * ((p : ℚ) * M2b A (u - (j + 1))) := by
  rw [M3b, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem p2M3b_term_mem (A : ℤ) {u j : ℕ} (hu : u < p ^ 2) (hj : j ∈ range u) :
    (-1) ^ j * ((p : ℚ) / ((j + 1 : ℕ) : ℚ)) * ((p : ℚ) * M2b A (u - (j + 1))) ∈ pIntRing p := by
  simp at hj
  exact mul_mem (mul_mem (neg_one_pow_mem j) (pdiv_mem (Nat.succ_pos j) (by omega)))
    (pM2b_mem A (by omega))

theorem p2M3b_mem (h2 : p ≠ 2) (A : ℤ) {u : ℕ} (hu : u < p ^ 2) :
    (p : ℚ) ^ 2 * M3b A u ∈ pIntRing p := by
  rw [p2M3b_eq]
  exact mul_mem (neg_mem (half_mem h2)) (sum_mem fun j hj => p2M3b_term_mem A hu hj)

theorem rd_p2M3b (hodd : Odd p) (h2 : p ≠ 2) (A : ℤ) {u : ℕ} (hu : u < p ^ 2) :
    rd p ((p : ℚ) ^ 2 * M3b A u) = -((2 : ℕ) : ZMod p)⁻¹ * ∑ j1 ∈ range (u / p),
      (-1) ^ j1 * ((j1 + 1 : ℕ) : ZMod p)⁻¹ *
        rd p ((p : ℚ) * M2b A (u - (j1 * p + (p - 1) + 1))) := by
  have hp0 := hp.out.pos
  rw [p2M3b_eq, rd_mul (neg_mem (half_mem h2)) (sum_mem fun j hj => p2M3b_term_mem A hu hj),
    rd_neg (half_mem h2), rd_half h2, rd_sum _ _ (fun j hj => p2M3b_term_mem A hu hj)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun j => (-1 : ZMod p) ^ j *
      (if p ∣ j + 1 then (((j + 1) / p : ℕ) : ZMod p)⁻¹ else 0) *
        rd p ((p : ℚ) * M2b A (u - (j + 1)))) (fun j hj => by
        have hj' : j + 1 < p ^ 2 := by simp at hj; omega
        rw [rd_mul (mul_mem (neg_one_pow_mem j) (pdiv_mem (Nat.succ_pos j) hj'))
            (pM2b_mem A (by simp at hj; omega)),
          rd_mul (neg_one_pow_mem j) (pdiv_mem (Nat.succ_pos j) hj'), rd_neg_one_pow,
          rd_pdiv (Nat.succ_pos j) hj'])]
  rw [sum_range_dvd p hp0 _ (fun j h => by simp [h]) u]
  refine sum_congr rfl fun j1 _ => ?_
  rw [neg_one_pow_mp hodd, mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0]

/-! ### `M_q` and `N_ℓ` -/

omit hp in
theorem p3Mq_eq (c : Coeffs) (N ℓ k : ℕ) : (p : ℚ) ^ 3 * Mq c N ℓ k =
    ∑ u ∈ range k, (gbinom (-(ℓ : ℤ)) (k - (u + 1)) : ℚ) * ((p : ℚ) / ((u + 1 : ℕ) : ℚ)) *
      ((c.c2 : ℚ) * ((p : ℚ) * ((p : ℚ) * M2b ((N + ℓ : ℕ) : ℤ) u)) +
        (c.c3 : ℚ) * ((p : ℚ) ^ 2 * M3b ((N + ℓ : ℕ) : ℤ) u)) := by
  rw [Mq, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  push_cast
  ring

theorem p3Mq_term_mem (h2 : p ≠ 2) (c : Coeffs) (N ℓ : ℕ) {k u : ℕ} (hk : k < p ^ 2)
    (hu : u ∈ range k) :
    (gbinom (-(ℓ : ℤ)) (k - (u + 1)) : ℚ) * ((p : ℚ) / ((u + 1 : ℕ) : ℚ)) *
      ((c.c2 : ℚ) * ((p : ℚ) * ((p : ℚ) * M2b ((N + ℓ : ℕ) : ℤ) u)) +
        (c.c3 : ℚ) * ((p : ℚ) ^ 2 * M3b ((N + ℓ : ℕ) : ℤ) u)) ∈ pIntRing p := by
  simp at hu
  exact mul_mem (mul_mem (intCast_mem _ _) (pdiv_mem (Nat.succ_pos u) (by omega)))
    (add_mem (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) (pM2b_mem _ (by omega))))
      (mul_mem (intCast_mem _ _) (p2M3b_mem h2 _ (by omega))))

theorem rd_p3Mq (h2 : p ≠ 2) (c : Coeffs) (N ℓ : ℕ) {k : ℕ} (hk : k < p ^ 2) :
    rd p ((p : ℚ) ^ 3 * Mq c N ℓ k) = ∑ u1 ∈ range (k / p),
      (gbinom (-(ℓ : ℤ)) (k - (u1 * p + (p - 1) + 1)) : ZMod p) * ((u1 + 1 : ℕ) : ZMod p)⁻¹ *
        ((c.c3 : ZMod p) * rd p ((p : ℚ) ^ 2 * M3b ((N + ℓ : ℕ) : ℤ) (u1 * p + (p - 1)))) := by
  have hp0 := hp.out.pos
  rw [p3Mq_eq, rd_sum _ _ (fun u hu => p3Mq_term_mem h2 c N ℓ hk hu)]
  rw [Finset.sum_congr rfl (g := fun u => (gbinom (-(ℓ : ℤ)) (k - (u + 1)) : ZMod p) *
      (if p ∣ u + 1 then (((u + 1) / p : ℕ) : ZMod p)⁻¹ else 0) *
        ((c.c3 : ZMod p) * rd p ((p : ℚ) ^ 2 * M3b ((N + ℓ : ℕ) : ℤ) u))) (fun u hu => by
        have hu' : u < k := by simpa using hu
        rw [rd_mul (mul_mem (intCast_mem _ _) (pdiv_mem (Nat.succ_pos u) (by omega)))
            (add_mem (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) (pM2b_mem _ (by omega))))
              (mul_mem (intCast_mem _ _) (p2M3b_mem h2 _ (by omega)))),
          rd_mul (intCast_mem _ _) (pdiv_mem (Nat.succ_pos u) (by omega)), rd_intCast,
          rd_pdiv (Nat.succ_pos u) (by omega),
          rd_add (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) (pM2b_mem _ (by omega))))
            (mul_mem (intCast_mem _ _) (p2M3b_mem h2 _ (by omega))),
          rd_mul (intCast_mem _ _) (mul_mem (natCast_mem _ p) (pM2b_mem _ (by omega))),
          rd_p_mul (pM2b_mem _ (by omega)), mul_zero, zero_add,
          rd_mul (intCast_mem _ _) (p2M3b_mem h2 _ (by omega)), rd_intCast])]
  rw [sum_range_dvd p hp0 _ (fun u h => by simp [h]) k]
  refine sum_congr rfl fun u1 _ => ?_
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0, ← mp_succ]

end pieces
/-! ## Step 2: Lucas and index bookkeeping -/

section lucas
variable {p : ℕ} [hp : Fact p.Prime]

theorem gbinom_zero_right (x : ℤ) : gbinom x 0 = 1 := by
  unfold gbinom
  split_ifs <;> simp

theorem gbinom_natCast (n k : ℕ) : gbinom (n : ℤ) k = (n.choose k : ℤ) := by
  unfold gbinom
  simp

omit hp in
theorem div_mp (hp0 : 0 < p) (u1 : ℕ) : (u1 * p + (p - 1)) / p = u1 := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]

omit hp in
theorem sub_mp (hp0 : 0 < p) {j1 u1 : ℕ} (h : j1 < u1) :
    u1 * p + (p - 1) - (j1 * p + (p - 1) + 1) = (u1 - j1 - 1) * p + (p - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, u1 = j1 + 1 + d := ⟨u1 - j1 - 1, by omega⟩
  have e1 : (j1 + 1 + d) * p = j1 * p + p + d * p := by ring
  have e2 : j1 + 1 + d - j1 - 1 = d := by omega
  rw [e1, e2]
  omega

omit hp in
theorem sub_mp2 (hp0 : 0 < p) {t1 s : ℕ} (h : t1 ≤ s) :
    s * p + (p - 1) - (t1 * p + (p - 1)) = (s - t1) * p := by
  obtain ⟨d, rfl⟩ : ∃ d, s = t1 + d := ⟨s - t1, by omega⟩
  have e1 : (t1 + d) * p = t1 * p + d * p := by ring
  have e2 : t1 + d - t1 = d := by omega
  rw [e1, e2]
  omega

omit hp in
theorem sub_mp3 (hp0 : 0 < p) {u1 k1 k0 : ℕ} (h : u1 < k1) :
    k1 * p + k0 - (u1 * p + (p - 1) + 1) = (k1 - (u1 + 1)) * p + k0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k1 = u1 + 1 + d := ⟨k1 - u1 - 1, by omega⟩
  have e1 : (u1 + 1 + d) * p = u1 * p + p + d * p := by ring
  have e2 : u1 + 1 + d - (u1 + 1) = d := by omega
  rw [e1, e2]
  omega

omit hp in
theorem div_kk (hp0 : 0 < p) {k1 k0 : ℕ} (hk0 : k0 < p) : (k1 * p + k0) / p = k1 := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hk0, zero_add]

omit hp in
/-- `-(ℓ₁p + r + 1) = -(ℓ₁+1)·p + (p-1-r)`. -/
theorem negl_div_mod (hp0 : 0 < p) {ℓ1 r : ℕ} (hr : r < p) :
    (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) / (p : ℤ) = -((ℓ1 : ℤ) + 1) ∧
      (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) % (p : ℤ) = ((p - 1 - r : ℕ) : ℤ) := by
  rw [Int.ediv_emod_unique (by exact_mod_cast hp0)]
  refine ⟨?_, by positivity, by omega⟩
  push_cast
  have : ((p - 1 - r : ℕ) : ℤ) = (p : ℤ) - 1 - r := by omega
  rw [this]
  ring

/-- Lucas for the outer binomials: `binom(-(ℓ₁p+r+1), s₁p+s₀) ≡ binom(-(ℓ₁+1), s₁) binom(p-1-r, s₀)`. -/
theorem gbinom_negl_lucas {ℓ1 r : ℕ} (hr : r < p) (s1 s0 : ℕ) (hs0 : s0 < p) :
    ((gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) (s1 * p + s0) : ℤ) : ZMod p) =
      (gbinom (-((ℓ1 : ℤ) + 1)) s1 : ZMod p) * (((p - 1 - r).choose s0 : ℕ) : ZMod p) := by
  obtain ⟨hd, hm⟩ := negl_div_mod (p := p) hp.out.pos (ℓ1 := ℓ1) hr
  rw [gbinom_lucas p _ s1 s0 hs0, hd, hm, gbinom_natCast]
  push_cast
  rfl

/-- Lucas for the inner binomials: `binom(A, s p) ≡ binom(⌊A/p⌋, s)`. -/
theorem gbinom_mul_p (A : ℤ) (s : ℕ) :
    ((gbinom A (s * p) : ℤ) : ZMod p) = (gbinom (A / p) s : ZMod p) := by
  have := gbinom_lucas p A s 0 hp.out.pos
  rw [add_zero, gbinom_zero_right, Int.cast_one, mul_one] at this
  exact this

omit hp in
theorem Binner_eq (Ne l1 u1 : ℕ) : Binner Ne l1 u1 = ∑ j ∈ range (u1 - 1), ∑ t ∈ range (u1 - (j + 1)),
    (-1) ^ j * (-1) ^ t * ((((j + 1 : ℕ) : ℚ)⁻¹ * ((t + 1 : ℕ) : ℚ)⁻¹) *
      (((Ne + l1).choose (u1 - (j + 1) - (t + 1)) : ℕ) : ℚ)) := by
  rw [Binner]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  push_cast
  rw [pow_add]
  field_simp

theorem Binner_term_mem {Ne l1 u1 j t : ℕ} (hu1 : u1 < p) (hj : j ∈ range (u1 - 1))
    (ht : t ∈ range (u1 - (j + 1))) :
    (-1) ^ j * (-1) ^ t * ((((j + 1 : ℕ) : ℚ)⁻¹ * ((t + 1 : ℕ) : ℚ)⁻¹) *
      (((Ne + l1).choose (u1 - (j + 1) - (t + 1)) : ℕ) : ℚ)) ∈ pIntRing p := by
  simp at hj ht
  exact mul_mem (mul_mem (neg_one_pow_mem j) (neg_one_pow_mem t))
    (mul_mem (mul_mem (inv_succ_mem (by omega : j < u1) hu1) (inv_succ_mem (by omega : t < u1) hu1))
      (natCast_mem _ _))

end lucas
/-! ## Matching with `B⁽⁰⁾` -/

/-- The bracket in the definition of `B⁽⁰⁾`. -/
def Inner (Ne l1 k1 : ℕ) : ℚ :=
  -(gbinom (-((l1 : ℤ) + 1)) k1 : ℚ) * H 3 (Ne + l1) -
    1 / 2 * ∑ u ∈ range k1, (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) / ((u : ℚ) + 1) *
      Binner Ne l1 (u + 1)

theorem B0_apply (m0 Ne : ℕ) (i1 k1 : Fin m0) : B0 m0 Ne i1 k1 = ∑ l1 ∈ range m0,
    (-1) ^ l1 * ((m0 - 1).choose l1 : ℚ) * (gbinom (-((l1 : ℤ) + 1)) i1 : ℚ) * Inner Ne l1 k1 :=
  rfl

section matching
variable {p : ℕ} [hp : Fact p.Prime]

theorem rd_Binner {Ne l1 u1 : ℕ} (hu1 : u1 < p) :
    rd p (Binner Ne l1 u1) = ∑ j ∈ range (u1 - 1), ∑ t ∈ range (u1 - (j + 1)),
      (-1 : ZMod p) ^ j * (-1) ^ t * ((((j + 1 : ℕ) : ZMod p)⁻¹ * ((t + 1 : ℕ) : ZMod p)⁻¹) *
        (((Ne + l1).choose (u1 - (j + 1) - (t + 1)) : ℕ) : ZMod p)) := by
  rw [Binner_eq, rd_sum _ _ (fun j hj => sum_mem fun t ht => Binner_term_mem hu1 hj ht)]
  refine sum_congr rfl fun j hj => ?_
  rw [rd_sum _ _ (fun t ht => Binner_term_mem hu1 hj ht)]
  refine sum_congr rfl fun t ht => ?_
  simp at hj ht
  have hj' : j < u1 := by omega
  have ht' : t < u1 := by omega
  rw [rd_mul (mul_mem (neg_one_pow_mem j) (neg_one_pow_mem t))
      (mul_mem (mul_mem (inv_succ_mem hj' hu1) (inv_succ_mem ht' hu1)) (natCast_mem _ _)),
    rd_mul (neg_one_pow_mem j) (neg_one_pow_mem t), rd_neg_one_pow, rd_neg_one_pow,
    rd_mul (mul_mem (inv_succ_mem hj' hu1) (inv_succ_mem ht' hu1)) (natCast_mem _ _),
    rd_mul (inv_succ_mem hj' hu1) (inv_succ_mem ht' hu1),
    rd_inv_natCast (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)),
    rd_inv_natCast (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) (by omega)), rd_natCast]

theorem Binner_mem {Ne l1 u1 : ℕ} (hu1 : u1 < p) : Binner Ne l1 u1 ∈ pIntRing p := by
  rw [Binner_eq]
  exact sum_mem fun j hj => sum_mem fun t ht => Binner_term_mem hu1 hj ht

/-- `p² M₃(A, u₁p + p - 1) ≡ -½ · Binner(⌊A/p⌋, u₁ + 1)`. -/
theorem rd_p2M3b_Binner (hodd : Odd p) (h2 : p ≠ 2) (A : ℤ) (Ne l1 u1 : ℕ)
    (hA : A / p = ((Ne + l1 : ℕ) : ℤ)) (hu1 : u1 + 1 < p) :
    rd p ((p : ℚ) ^ 2 * M3b A (u1 * p + (p - 1))) =
      -((2 : ℕ) : ZMod p)⁻¹ * rd p (Binner Ne l1 (u1 + 1)) := by
  have hp0 := hp.out.pos
  have hu : u1 * p + (p - 1) < p ^ 2 := by
    have : u1 * p + (p - 1) + 1 = (u1 + 1) * p := mp_succ u1
    have : (u1 + 1) * p < p * p := Nat.mul_lt_mul_of_pos_right hu1 hp0
    rw [sq]
    omega
  rw [rd_p2M3b hodd h2 A hu, div_mp hp0, rd_Binner hu1, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun j1 hj1 => ?_
  simp at hj1
  have hr : (u1 - j1 - 1) * p + (p - 1) + 1 < p ^ 2 := by
    rw [mp_succ (p := p) (u1 - j1 - 1)]
    have : (u1 - j1 - 1 + 1) * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp0
    rw [sq]
    exact this
  rw [sub_mp hp0 hj1, rd_pM2b hodd A hr, mp_succ (p := p) (u1 - j1 - 1), Nat.mul_div_cancel _ hp0]
  have hr2 : u1 + 1 - (j1 + 1) = u1 - j1 - 1 + 1 := by omega
  rw [hr2, Finset.mul_sum]
  refine sum_congr rfl fun t1 ht1 => ?_
  simp at ht1
  rw [sub_mp2 hp0 (by omega : t1 ≤ u1 - j1 - 1), gbinom_mul_p, hA, gbinom_natCast]
  rw [show u1 - j1 - 1 + 1 - (t1 + 1) = u1 - j1 - 1 - t1 by omega]
  push_cast
  ring

/-- `p³ M_q(ℓ₁p + r + 1, k₁p + k₀) ≡ V_{r,k₀} c₃ (-½ Σ_u binom(-(ℓ₁+1), k₁-u-1)/(u+1) · Binner)`. -/
theorem rd_p3Mq_B (hodd : Odd p) (h2 : p ≠ 2) (c : Coeffs) (N : ℕ) {ℓ1 r k1 k0 : ℕ} (Ne : ℕ)
    (hr : r < p) (hk0 : k0 < p) (hk1 : k1 < p) (hk : k1 * p + k0 < p ^ 2)
    (hA : ((N + (ℓ1 * p + r + 1) : ℕ) : ℤ) / p = ((Ne + ℓ1 : ℕ) : ℤ)) :
    rd p ((p : ℚ) ^ 3 * Mq c N (ℓ1 * p + r + 1) (k1 * p + k0)) =
      (((p - 1 - r).choose k0 : ℕ) : ZMod p) * (c.c3 : ZMod p) *
        (-((2 : ℕ) : ZMod p)⁻¹ * ∑ u ∈ range k1,
          (gbinom (-((ℓ1 : ℤ) + 1)) (k1 - (u + 1)) : ZMod p) * ((u + 1 : ℕ) : ZMod p)⁻¹ *
            rd p (Binner Ne ℓ1 (u + 1))) := by
  have hp0 := hp.out.pos
  rw [rd_p3Mq h2 c N _ hk, div_kk hp0 hk0, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun u1 hu1 => ?_
  simp at hu1
  rw [sub_mp3 hp0 hu1, gbinom_negl_lucas hr _ _ hk0,
    rd_p2M3b_Binner hodd h2 _ Ne ℓ1 u1 hA (by omega)]
  ring

theorem Inner_mem {Ne l1 k1 : ℕ} (h2 : p ≠ 2) (hn : Ne + l1 < p) (hk1 : k1 < p) :
    Inner Ne l1 k1 ∈ pIntRing p := by
  unfold Inner
  refine sub_mem (mul_mem (neg_mem (intCast_mem _ _)) (H_mem 3 hn))
    (mul_mem (half_mem h2) (sum_mem fun u hu => ?_))
  simp at hu
  have e : (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) / ((u : ℚ) + 1) =
      (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) * ((u + 1 : ℕ) : ℚ)⁻¹ := by
    push_cast
    rw [div_eq_mul_inv]
  rw [e]
  exact mul_mem (mul_mem (intCast_mem _ _) (inv_succ_mem hu hk1)) (Binner_mem (by omega))

theorem rd_Inner {Ne l1 k1 : ℕ} (h2 : p ≠ 2) (hn : Ne + l1 < p) (hk1 : k1 < p) :
    rd p (Inner Ne l1 k1) = -(gbinom (-((l1 : ℤ) + 1)) k1 : ZMod p) * rd p (H 3 (Ne + l1)) -
      ((2 : ℕ) : ZMod p)⁻¹ * ∑ u ∈ range k1,
        (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ZMod p) * ((u + 1 : ℕ) : ZMod p)⁻¹ *
          rd p (Binner Ne l1 (u + 1)) := by
  have hterm : ∀ u ∈ range k1, (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) / ((u : ℚ) + 1) *
      Binner Ne l1 (u + 1) = (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) *
        ((u + 1 : ℕ) : ℚ)⁻¹ * Binner Ne l1 (u + 1) := by
    intro u _
    push_cast
    rw [div_eq_mul_inv]
  have hmem : ∀ u ∈ range k1, (gbinom (-((l1 : ℤ) + 1)) (k1 - (u + 1)) : ℚ) *
      ((u + 1 : ℕ) : ℚ)⁻¹ * Binner Ne l1 (u + 1) ∈ pIntRing p := by
    intro u hu
    simp at hu
    exact mul_mem (mul_mem (intCast_mem _ _) (inv_succ_mem hu hk1)) (Binner_mem (by omega))
  unfold Inner
  rw [sum_congr rfl hterm, rd_sub (mul_mem (neg_mem (intCast_mem _ _)) (H_mem 3 hn))
      (mul_mem (half_mem h2) (sum_mem hmem)),
    rd_mul (neg_mem (intCast_mem _ _)) (H_mem 3 hn), rd_neg (intCast_mem _ _), rd_intCast,
    rd_mul (half_mem h2) (sum_mem hmem), rd_half h2, rd_sum _ _ hmem]
  congr 2
  refine sum_congr rfl fun u hu => ?_
  simp at hu
  rw [rd_mul (mul_mem (intCast_mem _ _) (inv_succ_mem hu hk1)) (Binner_mem (by omega)),
    rd_mul (intCast_mem _ _) (inv_succ_mem hu hk1), rd_intCast,
    rd_inv_natCast (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos u) (by omega))]

omit hp in
theorem p3Nl_eq (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) :
    (p : ℚ) ^ 3 * (Nl c N ℓ k).eval (X0 : ℚ) =
      (gbinom (-(ℓ : ℤ)) k : ℚ) * ((p : ℚ) * ((p : ℚ) ^ 2 * X0) -
        (c.c2 : ℚ) * ((p : ℚ) * ((p : ℚ) ^ 2 * H 2 (N + ℓ))) -
          (c.c3 : ℚ) * ((p : ℚ) ^ 3 * H 3 (N + ℓ))) + (p : ℚ) ^ 3 * Mq c N ℓ k := by
  simp only [Nl, eval_add, eval_mul, eval_C, eval_sub, eval_X]
  push_cast
  ring

theorem p3Mq_mem (h2 : p ≠ 2) (c : Coeffs) (N ℓ : ℕ) {k : ℕ} (hk : k < p ^ 2) :
    (p : ℚ) ^ 3 * Mq c N ℓ k ∈ pIntRing p := by
  rw [p3Mq_eq]
  exact sum_mem fun u hu => p3Mq_term_mem h2 c N ℓ hk hu

/-- **Step 1** for a single row `ℓ = ℓ₁p + r + 1`, column `k = k₁p + k₀`:
`p³ N_ℓ(X₀) ≡ V_{r,k₀} · c₃ · Inner(N_e, ℓ₁, k₁)`, where `N_e = ⌊(p+ℓ)/p⌋ - ℓ₁`. -/
theorem rd_p3Nl (hodd : Odd p) (h2 : p ≠ 2) (c : Coeffs) (X0 : ℤ) {ℓ1 r k1 k0 : ℕ} (Ne : ℕ)
    (hr : r < p) (hk0 : k0 < p) (hk1 : k1 < p) (hk : k1 * p + k0 < p ^ 2)
    (hA2 : p + (ℓ1 * p + r + 1) < p ^ 2) (hA : (p + (ℓ1 * p + r + 1)) / p = Ne + ℓ1)
    (hn : Ne + ℓ1 < p) :
    (p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) (k1 * p + k0)).eval (X0 : ℚ) ∈ pIntRing p ∧
    rd p ((p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) (k1 * p + k0)).eval (X0 : ℚ)) =
      (((p - 1 - r).choose k0 : ℕ) : ZMod p) * (c.c3 : ZMod p) * rd p (Inner Ne ℓ1 k1) := by
  have hX : (p : ℚ) ^ 2 * X0 ∈ pIntRing p := mul_mem (pow_mem (natCast_mem _ p) 2) (intCast_mem _ _)
  have hH2 := pH_mem (p := p) 2 hA2
  have hH3 := pH_mem (p := p) 3 hA2
  have hMq := p3Mq_mem (p := p) h2 c p (ℓ1 * p + r + 1) hk
  have hbr : (p : ℚ) * ((p : ℚ) ^ 2 * X0) - (c.c2 : ℚ) * ((p : ℚ) * ((p : ℚ) ^ 2 * H 2 (p + (ℓ1 * p + r + 1)))) -
      (c.c3 : ℚ) * ((p : ℚ) ^ 3 * H 3 (p + (ℓ1 * p + r + 1))) ∈ pIntRing p :=
    sub_mem (sub_mem (mul_mem (natCast_mem _ p) hX)
      (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) hH2))) (mul_mem (intCast_mem _ _) hH3)
  have hAz : ((p + (ℓ1 * p + r + 1) : ℕ) : ℤ) / p = ((Ne + ℓ1 : ℕ) : ℤ) := by
    rw [← Int.natCast_div, hA]
  rw [p3Nl_eq]
  refine ⟨add_mem (mul_mem (intCast_mem _ _) hbr) hMq, ?_⟩
  rw [rd_add (mul_mem (intCast_mem _ _) hbr) hMq, rd_mul (intCast_mem _ _) hbr,
    rd_sub (sub_mem (mul_mem (natCast_mem _ p) hX)
      (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) hH2))) (mul_mem (intCast_mem _ _) hH3),
    rd_sub (mul_mem (natCast_mem _ p) hX) (mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ p) hH2)),
    rd_p_mul hX, rd_mul (intCast_mem _ _) (mul_mem (natCast_mem _ p) hH2), rd_p_mul hH2,
    rd_mul (intCast_mem _ _) hH3, rd_pH3 hA2, hA,
    rd_p3Mq_B hodd h2 c p Ne hr hk0 hk1 hk hAz, rd_Inner h2 hn hk1]
  simp only [rd_intCast]
  rw [gbinom_negl_lucas hr _ _ hk0]
  ring

end matching
/-! ## The outer coefficients and the assembly -/

section final
variable {p : ℕ} [hp : Fact p.Prime]

theorem choose_pred_zmod {r : ℕ} (hr : r < p) : (((p - 1).choose r : ℕ) : ZMod p) = (-1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
    have h := Nat.choose_succ_succ (p - 1) r
    simp only [Nat.succ_eq_add_one, hp1] at h
    have hdvd : ((p.choose (r + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_self (Nat.succ_ne_zero r) hr)
    rw [h] at hdvd
    push_cast at hdvd
    rw [pow_succ, ← ih (by omega)]
    linear_combination hdvd

/-- `(-1)^ℓ binom(8p-1, ℓ) binom(-(ℓ+1), i) ≡ (-1)^{ℓ₁} binom(7, ℓ₁) binom(-(ℓ₁+1), i₁) V_{r,i₀}`
for `ℓ = ℓ₁p + r`, `i = i₁p + i₀`. -/
theorem coef_lucas (hodd : Odd p) {ℓ1 r : ℕ} (hr : r < p) (i1 i0 : ℕ) (hi0 : i0 < p) :
    (((-1) ^ (ℓ1 * p + r) * (((8 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
      gbinom (-(((ℓ1 * p + r : ℕ) : ℤ) + 1)) (i1 * p + i0) : ℤ) : ZMod p) =
    (-1) ^ ℓ1 * ((Nat.choose 7 ℓ1 : ℕ) : ZMod p) * (gbinom (-((ℓ1 : ℤ) + 1)) i1 : ZMod p) *
      (((p - 1 - r).choose i0 : ℕ) : ZMod p) := by
  have hp0 := hp.out.pos
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := 8 * p - 1) (k := ℓ1 * p + r) (p := p)
  have e : 8 * p - 1 = (p - 1) + 7 * p := by omega
  have hm1 : (8 * p - 1) % p = p - 1 := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hd1 : (8 * p - 1) / p = 7 := by
    rw [e, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
  have hm2 : (ℓ1 * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hm1, hd1, hm2, div_kk hp0 hr] at hL
  have hL' := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hL
  push_cast at hL'
  have hneg : -(((ℓ1 * p + r : ℕ) : ℤ) + 1) = -((ℓ1 * p + r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hneg, Int.cast_mul, Int.cast_mul, gbinom_negl_lucas hr i1 i0 hi0, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, hL', choose_pred_zmod hr, pow_add, mul_comm ℓ1 p, pow_mul,
    Odd.neg_one_pow hodd]
  have hsq : ((-1 : ZMod p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1) ^ ℓ1 * ((Nat.choose 7 ℓ1 : ℕ) : ZMod p) *
    (gbinom (-((ℓ1 : ℤ) + 1)) i1 : ZMod p) * (((p - 1 - r).choose i0 : ℕ) : ZMod p)) * hsq

omit hp in
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a q : ℕ) :
    ∑ ℓ ∈ range (a * q), f ℓ = ∑ ℓ1 ∈ range a, ∑ r ∈ range q, f (ℓ1 * q + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

omit hp in
theorem Lent_eq (c : Coeffs) (X0 : ℤ) (i k : Fin (8 * p)) :
    Lent c p X0 i k = ∑ ℓ ∈ range (8 * p),
      (((-1) ^ ℓ * (((8 * p - 1).choose ℓ : ℕ) : ℤ) * gbinom (-((ℓ : ℤ) + 1)) i : ℤ) : ℚ) *
        ((p : ℚ) ^ 3 * (Nl c p (ℓ + 1) k).eval (X0 : ℚ)) := by
  simp only [Lent, Lmat, Matrix.of_apply, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  push_cast
  ring

/-- `N_e(r)`: the block index, `1` for `ℓ₀ = r + 1 < p` and `2` for `ℓ₀ = p`. -/
def Ne (p r : ℕ) : ℕ := if r + 1 < p then 1 else 2

omit hp in
theorem Bblk_eq (ℓ : Fin p) : Bblk p ℓ = B0 8 (Ne p ℓ) := by
  unfold Bblk Ne
  split_ifs <;> rfl

omit hp in
theorem div_Ne (hp0 : 0 < p) {ℓ1 r : ℕ} (hr : r < p) :
    (p + (ℓ1 * p + r + 1)) / p = Ne p r + ℓ1 := by
  unfold Ne
  split_ifs with h
  · have e : p + (ℓ1 * p + r + 1) = (r + 1) + (ℓ1 + 1) * p := by ring
    rw [e, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt h]
    ring
  · have hr1 : r + 1 = p := by omega
    have e : p + (ℓ1 * p + r + 1) = 0 + (ℓ1 + 2) * p := by rw [add_assoc, hr1]; ring
    rw [e, Nat.add_mul_div_right _ _ hp0, Nat.zero_div]
    ring

theorem rd_B0 (h2 : p ≠ 2) {Ne' : ℕ} (hNe : Ne' + 8 ≤ p) (i1 k1 : Fin 8) :
    B0 8 Ne' i1 k1 ∈ pIntRing p ∧
    rd p (B0 8 Ne' i1 k1) = ∑ l1 ∈ range 8, (-1) ^ l1 * ((Nat.choose 7 l1 : ℕ) : ZMod p) *
      (gbinom (-((l1 : ℤ) + 1)) i1 : ZMod p) * rd p (Inner Ne' l1 k1) := by
  have hmem : ∀ l1 ∈ range 8, (-1) ^ l1 * (((8 - 1).choose l1 : ℕ) : ℚ) *
      (gbinom (-((l1 : ℤ) + 1)) i1 : ℚ) * Inner Ne' l1 k1 ∈ pIntRing p := by
    intro l1 hl1
    simp at hl1
    exact mul_mem (mul_mem (mul_mem (neg_one_pow_mem l1) (natCast_mem _ _)) (intCast_mem _ _))
      (Inner_mem h2 (by omega) (by omega))
  rw [B0_apply]
  refine ⟨sum_mem hmem, ?_⟩
  rw [rd_sum _ _ hmem]
  refine sum_congr rfl fun l1 hl1 => ?_
  simp at hl1
  rw [rd_mul (mul_mem (mul_mem (neg_one_pow_mem l1) (natCast_mem _ _)) (intCast_mem _ _))
      (Inner_mem h2 (by omega) (by omega)),
    rd_mul (mul_mem (neg_one_pow_mem l1) (natCast_mem _ _)) (intCast_mem _ _),
    rd_mul (neg_one_pow_mem l1) (natCast_mem _ _), rd_neg_one_pow, rd_natCast, rd_intCast]

end final

/-- **Steps 1–2 of Lemma 4** (the entrywise congruence), proved. -/
theorem entryCongr_holds : EntryCongr := by
  intro c p _ h9 X0 i1 k1 i0 k0
  have hpp : p.Prime := Fact.out
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  have h2 : p ≠ 2 := by omega
  have hp0 : 0 < p := by omega
  have hi : ((finProdFinEquiv (i1, i0) : Fin (8 * p)) : ℕ) = (i1 : ℕ) * p + i0 := by
    simp [finProdFinEquiv]
    ring
  have hk : ((finProdFinEquiv (k1, k0) : Fin (8 * p)) : ℕ) = (k1 : ℕ) * p + k0 := by
    simp [finProdFinEquiv]
    ring
  have hk1 : (k1 : ℕ) < p := by omega
  have hkk : (k1 : ℕ) * p + k0 < p ^ 2 := by
    have : (k1 : ℕ) * p + k0 < 8 * p := by
      have : (k1 : ℕ) ≤ 7 := by omega
      nlinarith [k0.2]
    nlinarith
  have hrow : ∀ ℓ1 < 8, ∀ r < p,
      (p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) ((k1 : ℕ) * p + k0)).eval (X0 : ℚ) ∈ pIntRing p ∧
      rd p ((p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) ((k1 : ℕ) * p + k0)).eval (X0 : ℚ)) =
        (((p - 1 - r).choose k0 : ℕ) : ZMod p) * (c.c3 : ZMod p) * rd p (Inner (Ne p r) ℓ1 k1) := by
    intro ℓ1 hℓ1 r hr
    have hA2 : p + (ℓ1 * p + r + 1) < p ^ 2 := by
      have : ℓ1 * p ≤ 7 * p := Nat.mul_le_mul_right p (by omega)
      nlinarith
    have hn : Ne p r + ℓ1 < p := by unfold Ne; split_ifs <;> omega
    exact rd_p3Nl hodd h2 c X0 (Ne p r) hr k0.2 hk1 hkk hA2 (div_Ne hp0 hr) hn
  -- the left-hand side
  have hcoef : ∀ ℓ1 r : ℕ, ((((-1) ^ (ℓ1 * p + r) * (((8 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
      gbinom (-(((ℓ1 * p + r : ℕ) : ℤ) + 1)) ((i1 : ℕ) * p + i0) : ℤ) : ℚ)) ∈ pIntRing p :=
    fun _ _ => intCast_mem _ _
  have hLsplit : Lent c p X0 (finProdFinEquiv (i1, i0)) (finProdFinEquiv (k1, k0)) =
      ∑ ℓ1 ∈ range 8, ∑ r ∈ range p,
        ((((-1) ^ (ℓ1 * p + r) * (((8 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
          gbinom (-(((ℓ1 * p + r : ℕ) : ℤ) + 1)) ((i1 : ℕ) * p + i0) : ℤ) : ℚ)) *
        ((p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) ((k1 : ℕ) * p + k0)).eval (X0 : ℚ)) := by
    rw [Lent_eq, hi, hk, sum_range_mul_split]
  have hLterm : ∀ ℓ1 ∈ range 8, ∀ r ∈ range p,
      ((((-1) ^ (ℓ1 * p + r) * (((8 * p - 1).choose (ℓ1 * p + r) : ℕ) : ℤ) *
          gbinom (-(((ℓ1 * p + r : ℕ) : ℤ) + 1)) ((i1 : ℕ) * p + i0) : ℤ) : ℚ)) *
        ((p : ℚ) ^ 3 * (Nl c p (ℓ1 * p + r + 1) ((k1 : ℕ) * p + k0)).eval (X0 : ℚ)) ∈ pIntRing p := by
    intro ℓ1 hℓ1 r hr
    simp at hℓ1 hr
    exact mul_mem (hcoef ℓ1 r) (hrow ℓ1 hℓ1 r hr).1
  have hLmem : Lent c p X0 (finProdFinEquiv (i1, i0)) (finProdFinEquiv (k1, k0)) ∈ pIntRing p := by
    rw [hLsplit]
    exact sum_mem fun ℓ1 hℓ1 => sum_mem fun r hr => hLterm ℓ1 hℓ1 r hr
  -- the right-hand side
  have hB : ∀ ℓ : Fin p, Bblk p ℓ i1 k1 ∈ pIntRing p ∧
      rd p (Bblk p ℓ i1 k1) = ∑ l1 ∈ range 8, (-1) ^ l1 * ((Nat.choose 7 l1 : ℕ) : ZMod p) *
        (gbinom (-((l1 : ℤ) + 1)) i1 : ZMod p) * rd p (Inner (Ne p ℓ) l1 k1) := by
    intro ℓ
    rw [Bblk_eq]
    exact rd_B0 h2 (by unfold Ne; split_ifs <;> omega) i1 k1
  have hRterm : ∀ ℓ ∈ (univ : Finset (Fin p)), Vq p ℓ i0 * Vq p ℓ k0 * Bblk p ℓ i1 k1 ∈ pIntRing p := by
    intro ℓ _
    rw [Vq_apply, Vq_apply]
    exact mul_mem (mul_mem (natCast_mem _ _) (natCast_mem _ _)) (hB ℓ).1
  have hRmem : Rent c p i1 k1 i0 k0 ∈ pIntRing p :=
    mul_mem (intCast_mem _ _) (sum_mem hRterm)
  refine ⟨mem_pIntRing.mp hLmem, norm_sub_lt_one_of_rd hLmem hRmem ?_⟩
  -- compare the reductions
  rw [hLsplit, rd_sum _ _ (fun ℓ1 hℓ1 => sum_mem fun r hr => hLterm ℓ1 hℓ1 r hr)]
  rw [Rent, rd_mul (intCast_mem _ _) (sum_mem hRterm), rd_intCast, rd_sum _ _ hRterm]
  rw [Finset.sum_congr rfl (fun ℓ1 hℓ1 => rd_sum _ _ (fun r hr => hLterm ℓ1 hℓ1 r hr))]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ ℓ1 ∈ range 8, rd p _)]
  refine sum_congr rfl fun ℓ _ => ?_
  have hℓ := ℓ.2
  rw [Vq_apply, Vq_apply, rd_mul (mul_mem (natCast_mem _ _) (natCast_mem _ _)) (hB ℓ).1,
    rd_mul (natCast_mem _ _) (natCast_mem _ _), rd_natCast, rd_natCast, (hB ℓ).2,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun ℓ1 hℓ1 => ?_
  simp at hℓ1
  rw [rd_mul (hcoef ℓ1 ℓ) (hrow ℓ1 hℓ1 ℓ hℓ).1, rd_intCast, (hrow ℓ1 hℓ1 ℓ hℓ).2,
    coef_lucas hodd hℓ i1 i0 i0.2]
  ring

/-- **Main theorem** with Lemma 4 fully formalized: only the denominator bound (A) and the
analytic bound (B) remain as hypotheses. -/
theorem main_AB (hden : ∀ c : Coeffs, DenomBound c) (hanal : ∀ c : Coeffs, AnalyticBound c) :
    LinearIndependent ℚ ![(1 : ℝ), Real.pi ^ 2, zeta3] :=
  main_refined ⟨hden, hanal, entryCongr_holds⟩
end Zeta3
