module

public import Mathlib
public import HexagonProofs.EntryCongr
public import HexagonProofs.FourNum.NVClosed

@[expose] public section

/-!
# NonVanishing, part 4a: reduction modulo `p` — the combinator `Cg` and the scalar pieces

`Cg p q z` means: the rational `q` is `p`-integral and `q ≡ z (mod p)`.  It is closed under the
ring operations and finite sums, so congruences of composite expressions are assembled
compositionally.  This file reduces the scalar pieces of `p² N_ℓ`:

* `p · H_A ≡ H_{⌊A/p⌋}` (`Cg_pharm`);
* `p² T(ℓ) ≡ T'(⌊ℓ/p⌋)` (`Cg_p2Tsum`), where `T'` has `c₁ = 0`;
* `p · m₁(s) ≡ H_{⌊(s-1)/p⌋} + H_{⌊s/p⌋}` (`Cg_pm1`).
-/

namespace FourNum.NV

open Finset Zeta3

section Cg
variable {p : ℕ} [hp : Fact p.Prime]

/-- `q` is `p`-integral and `q ≡ z (mod p)`. -/
def Cg (p : ℕ) [Fact p.Prime] (q : ℚ) (z : ZMod p) : Prop := q ∈ pIntRing p ∧ rd p q = z

theorem Cg_of_mem {q : ℚ} (h : q ∈ pIntRing p) : Cg p q (rd p q) := ⟨h, rfl⟩

theorem Cg.congr {q : ℚ} {z z' : ZMod p} (h : Cg p q z) (hz : z = z') : Cg p q z' := hz ▸ h

theorem Cg.of_eq {q q' : ℚ} {z : ZMod p} (h : Cg p q z) (hq : q = q') : Cg p q' z := hq ▸ h

theorem Cg.add {q q' : ℚ} {z z' : ZMod p} (h : Cg p q z) (h' : Cg p q' z') :
    Cg p (q + q') (z + z') := ⟨add_mem h.1 h'.1, by rw [rd_add h.1 h'.1, h.2, h'.2]⟩

theorem Cg.mul {q q' : ℚ} {z z' : ZMod p} (h : Cg p q z) (h' : Cg p q' z') :
    Cg p (q * q') (z * z') := ⟨mul_mem h.1 h'.1, by rw [rd_mul h.1 h'.1, h.2, h'.2]⟩

theorem Cg.neg {q : ℚ} {z : ZMod p} (h : Cg p q z) : Cg p (-q) (-z) :=
  ⟨neg_mem h.1, by rw [rd_neg h.1, h.2]⟩

theorem Cg.sub {q q' : ℚ} {z z' : ZMod p} (h : Cg p q z) (h' : Cg p q' z') :
    Cg p (q - q') (z - z') := ⟨sub_mem h.1 h'.1, by rw [rd_sub h.1 h'.1, h.2, h'.2]⟩

theorem Cg.pow {q : ℚ} {z : ZMod p} (h : Cg p q z) (n : ℕ) : Cg p (q ^ n) (z ^ n) :=
  ⟨pow_mem h.1 n, by rw [rd_pow h.1, h.2]⟩

theorem Cg.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod p}
    (h : ∀ i ∈ s, Cg p (f i) (g i)) : Cg p (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨sum_mem fun i hi => (h i hi).1, by
    rw [rd_sum _ _ fun i hi => (h i hi).1]
    exact sum_congr rfl fun i hi => (h i hi).2⟩

theorem Cg_natCast (n : ℕ) : Cg p (n : ℚ) (n : ZMod p) := ⟨natCast_mem _ n, rd_natCast n⟩

theorem Cg_intCast (n : ℤ) : Cg p (n : ℚ) (n : ZMod p) := ⟨intCast_mem _ n, rd_intCast n⟩

theorem Cg_zero : Cg p 0 0 := ⟨zero_mem _, rd_zero⟩

theorem Cg_one : Cg p 1 1 := ⟨one_mem _, rd_one⟩

theorem Cg_neg_one_pow (n : ℕ) : Cg p ((-1 : ℚ) ^ n) ((-1 : ZMod p) ^ n) :=
  ⟨neg_one_pow_mem n, rd_neg_one_pow n⟩

theorem Cg_inv_natCast {n : ℕ} (hn : ¬ p ∣ n) : Cg p ((n : ℚ)⁻¹) ((n : ZMod p)⁻¹) :=
  ⟨natCast_inv_mem hn, rd_inv_natCast hn⟩

theorem Cg_inv_succ {n : ℕ} (hn : n + 1 < p) : Cg p (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ZMod p)⁻¹) :=
  Cg_inv_natCast (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn)

theorem Cg_pdiv {n : ℕ} (hn : 0 < n) (hn2 : n < p ^ 2) :
    Cg p ((p : ℚ) / n) (if p ∣ n then (((n / p : ℕ) : ZMod p))⁻¹ else 0) :=
  ⟨pdiv_mem hn hn2, rd_pdiv hn hn2⟩

theorem Cg_p_mul {q : ℚ} (h : q ∈ pIntRing p) : Cg p ((p : ℚ) * q) 0 := ⟨mul_mem (natCast_mem _ p) h, rd_p_mul h⟩

theorem Cg_two_inv (h2 : p ≠ 2) : Cg p ((2 : ℚ)⁻¹) ((2 : ZMod p)⁻¹) := by
  have h := Cg_inv_natCast (p := p) (n := 2)
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  simpa using h

/-- Fermat: `x^(n p) = x^n` in `ZMod p`. -/
theorem zmod_pow_mul_p (x : ZMod p) (n : ℕ) : x ^ (n * p) = x ^ n := by
  rw [mul_comm, pow_mul, ZMod.pow_card]

end Cg

/-! ## Harmonic numbers -/

section harm
variable {p : ℕ} [hp : Fact p.Prime]

/-- `H_n` in `ZMod p`. -/
def Hz (p : ℕ) (n : ℕ) : ZMod p := ∑ i ∈ range n, (((i + 1 : ℕ) : ZMod p))⁻¹

theorem harmonic_eq (n : ℕ) : (harmonic n : ℚ) = ∑ i ∈ range n, (((i + 1 : ℕ) : ℚ))⁻¹ := by
  rw [harmonic]

theorem Cg_harmonic {n : ℕ} (hn : n < p) : Cg p (harmonic n : ℚ) (Hz p n) := by
  rw [harmonic_eq]
  exact Cg.sum _ fun i hi => Cg_inv_succ (by simp at hi; omega)

/-- `p H_A ≡ H_{⌊A/p⌋}` for `A < p²`. -/
theorem Cg_pharm {A : ℕ} (hA : A < p ^ 2) : Cg p ((p : ℚ) * harmonic A) (Hz p (A / p)) := by
  have hp0 := hp.out.pos
  have e : (p : ℚ) * harmonic A = ∑ i ∈ range A, (p : ℚ) / ((i + 1 : ℕ) : ℚ) := by
    rw [harmonic_eq, mul_sum]
    exact sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  rw [e]
  refine (Cg.sum _ fun i hi => Cg_pdiv (Nat.succ_pos i) (by simp at hi; omega)).congr ?_
  rw [sum_range_dvd p hp0 _ (fun i h => by simp [h]) A, Hz]
  refine sum_congr rfl fun i1 _ => ?_
  simp only [Nat.succ_eq_add_one]
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0]

end harm

/-! ## `T(ℓ)` -/

section tsum
variable {p : ℕ} [hp : Fact p.Prime]

/-- `T'(L) = ∑_{n ≤ L} (c₂/n² + c₃ H_{n-1}/n) 2^{-n}` in `ZMod p`. -/
def Tz (p : ℕ) (c2 c3 : ZMod p) (L : ℕ) : ZMod p :=
  ∑ i ∈ range L, (c2 * ((((i + 1 : ℕ) : ZMod p))⁻¹) ^ 2 + c3 * Hz p i * (((i + 1 : ℕ) : ZMod p))⁻¹) *
    ((2 : ZMod p)⁻¹) ^ (i + 1)

theorem Tsum_eq (c1 c2 c3 : ℚ) (ℓ : ℕ) : Tsum (2 : ℚ) c1 c2 c3 ℓ =
    ∑ i ∈ range ℓ, (c1 * (((i + 1 : ℕ) : ℚ))⁻¹ + c2 * ((((i + 1 : ℕ) : ℚ))⁻¹) ^ 2 +
      c3 * (harmonic i : ℚ) * (((i + 1 : ℕ) : ℚ))⁻¹) * ((2 : ℚ)⁻¹) ^ (i + 1) := by
  rw [Tsum, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1 i, Nat.add_sub_cancel]
  simp only [div_eq_mul_inv, inv_pow, Nat.cast_add, Nat.cast_one, Rat.cast_id]

/-- The small `T'(L)` (with `c₁ = 0`) for `L < p`. -/
theorem Cg_Tsum (h2 : p ≠ 2) (c2 c3 : ℤ) {L : ℕ} (hL : L < p) :
    Cg p (Tsum (2 : ℚ) 0 c2 c3 L) (Tz p c2 c3 L) := by
  rw [Tsum_eq]
  refine (Cg.sum _ fun i hi => ?_).congr rfl
  simp at hi
  have hi1 : i + 1 < p := by omega
  refine ((((Cg_zero.mul (Cg_inv_succ hi1)).add ((Cg_intCast c2).mul ((Cg_inv_succ hi1).pow 2))).add
    (((Cg_intCast c3).mul (Cg_harmonic (n := i) (by omega))).mul (Cg_inv_succ hi1))).mul
    ((Cg_two_inv h2).pow (i + 1))).of_eq (by push_cast; ring) |>.congr (by ring)

/-- `p² T(ℓ) ≡ T'(⌊ℓ/p⌋)` for `ℓ < p²`. -/
theorem Cg_p2Tsum (h2 : p ≠ 2) (c1 c2 c3 : ℤ) {ℓ : ℕ} (hℓ : ℓ < p ^ 2) :
    Cg p ((p : ℚ) ^ 2 * Tsum (2 : ℚ) c1 c2 c3 ℓ) (Tz p c2 c3 (ℓ / p)) := by
  have hp0 := hp.out.pos
  have e : (p : ℚ) ^ 2 * Tsum (2 : ℚ) c1 c2 c3 ℓ = ∑ i ∈ range ℓ,
      ((p : ℚ) * ((c1 : ℚ) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ))) + (c2 : ℚ) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ)) ^ 2 +
        (c3 : ℚ) * ((p : ℚ) * harmonic i) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ))) * ((2 : ℚ)⁻¹) ^ (i + 1) := by
    rw [Tsum_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    ring
  rw [e]
  have hterm : ∀ i ∈ range ℓ, Cg p
      (((p : ℚ) * ((c1 : ℚ) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ))) + (c2 : ℚ) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ)) ^ 2 +
        (c3 : ℚ) * ((p : ℚ) * harmonic i) * ((p : ℚ) / ((i + 1 : ℕ) : ℚ))) * ((2 : ℚ)⁻¹) ^ (i + 1))
      ((0 + (c2 : ZMod p) * (if p ∣ i + 1 then ((((i + 1) / p : ℕ) : ZMod p))⁻¹ else 0) ^ 2 +
        (c3 : ZMod p) * Hz p (i / p) * (if p ∣ i + 1 then ((((i + 1) / p : ℕ) : ZMod p))⁻¹ else 0)) *
          ((2 : ZMod p)⁻¹) ^ (i + 1)) := by
    intro i hi
    simp at hi
    have hd := Cg_pdiv (p := p) (Nat.succ_pos i) (by omega)
    exact (((Cg_p_mul (mul_mem (intCast_mem _ _) hd.1)).add ((Cg_intCast c2).mul (hd.pow 2))).add
      (((Cg_intCast c3).mul (Cg_pharm (by omega))).mul hd)).mul ((Cg_two_inv h2).pow (i + 1))
  refine (Cg.sum _ hterm).congr ?_
  rw [sum_range_dvd p hp0 _ (fun i h => by simp [h]) ℓ, Tz]
  refine sum_congr rfl fun i1 _ => ?_
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0, div_mp hp0,
    zmod_pow_mul_p]
  ring

end tsum

/-! ## `m₀` and `m₁` at `x = 1` -/

theorem two_sub_one_inv : ((2 : ℚ) - 1)⁻¹ = 1 := by norm_num

theorem m0val_one (s : ℕ) : m0val (1 : ℚ) s = if s = 0 then 1 else 2 := by
  cases s <;> simp [m0val] <;> norm_num

theorem m1val_one (s : ℕ) :
    m1val (1 : ℚ) s = if s = 0 then 0 else (harmonic (s - 1) : ℚ) + harmonic s := by
  cases s <;> simp [m1val]

section m1
variable {p : ℕ} [hp : Fact p.Prime]

/-- `m₀(s)` in `ZMod p`. -/
def m0z (p : ℕ) (s : ℕ) : ZMod p := if s = 0 then 1 else 2

/-- `m₁(s)` in `ZMod p` (small `s`). -/
def m1z (p : ℕ) (s : ℕ) : ZMod p := if s = 0 then 0 else Hz p (s - 1) + Hz p s

theorem Cg_m0 (s : ℕ) : Cg p (m0val (1 : ℚ) s) (m0z p s) := by
  rw [m0val_one, m0z]
  split_ifs
  · exact Cg_one
  · exact (Cg_natCast 2).congr (by norm_num)

/-- `p m₁(s) ≡ H_{⌊(s-1)/p⌋} + H_{⌊s/p⌋}` for `s < p²`. -/
theorem Cg_pm1 {s : ℕ} (hs : s < p ^ 2) :
    Cg p ((p : ℚ) * m1val (1 : ℚ) s) (if s = 0 then 0 else Hz p ((s - 1) / p) + Hz p (s / p)) := by
  rw [m1val_one]
  split_ifs with h
  · exact Cg_zero.of_eq (by simp)
  · exact ((Cg_pharm (by omega)).add (Cg_pharm hs)).of_eq (by ring)

theorem Cg_m1 {s : ℕ} (hs : s < p) : Cg p (m1val (1 : ℚ) s) (m1z p s) := by
  rw [m1val_one, m1z]
  split_ifs with h
  · exact Cg_zero
  · exact (Cg_harmonic (by omega)).add (Cg_harmonic hs)

end m1

end FourNum.NV
