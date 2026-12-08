module

public import Mathlib
public import HexagonProofs.FourNum.NVQc
public import HexagonProofs.FourNum.NVBlocks

@[expose] public section

/-!
# NonVanishing, part 4c: the row congruence (Lemma 5.1, entrywise)

For `ℓ = ℓ₁p + r + 1` (`0 ≤ r < p`) and `k = k₁p + k₀` (`0 ≤ k₀ < p`):

`p² N_ℓ((t choose k); ξ) ≡ C(p-1-r, k₀) · (2^{r+1} g₁(ℓ₁, k₁)  if r + 1 < p,
                                          g₀(ℓ₁+1, k₁)       if r + 1 = p)  (mod p)`,

where `g₁` is the row functional of `B^{(1)}` and `g₀` that of `ℳ_{m₀}^{(K₀)}(2; 0, c₂, c₃; 0)`.
-/

namespace FourNum.NV

open Finset Zeta3

section row
variable {p : ℕ} [hp : Fact p.Prime]

theorem Cg_two : Cg p (2 : ℚ) (2 : ZMod p) := (Cg_natCast 2).of_eq (by norm_num) |>.congr (by norm_num)

/-- Reduction of `g₁(ℓ₁, k₁)`. -/
def G1z (p : ℕ) (c2 c3 : ZMod p) (ℓ1 k1 : ℕ) : ZMod p :=
  -(2 : ZMod p) ^ ℓ1 * (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) k1 : ZMod p) * Tz p c2 c3 ℓ1
    + c3 * Hz p ℓ1 * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1
    - c3 * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * Hz p s1
    - c2 * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * ∑ j1 ∈ range s1, dz p s1 j1

/-- Reduction of `g₀(ℓ₁+1, k₁)`. -/
def G0z (p : ℕ) (c2 c3 : ZMod p) (ℓ1 k1 : ℕ) : ZMod p :=
  (2 : ZMod p) ^ (ℓ1 + 1) * (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) k1 : ZMod p) * (0 - Tz p c2 c3 (ℓ1 + 1))
    + (0 + c3 * Hz p (ℓ1 + 1)) * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * m0z p s1
    - c3 * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * m1z p s1
    - c2 * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * ∑ j1 ∈ range s1, dz p s1 j1 * m0z p j1

theorem Cg_g1 (h2 : p ≠ 2) (c2 c3 : ℤ) {ℓ1 k1 : ℕ} (hℓ1 : ℓ1 < p) (hk1 : k1 < p) :
    Cg p (g1 c2 c3 ℓ1 k1) (G1z p c2 c3 ℓ1 k1) := by
  unfold g1 G1z
  have hT := Cg_Tsum (p := p) h2 c2 c3 hℓ1
  have hA := ((Cg_two (p := p)).pow ℓ1).neg.mul
    (Cg_intCast (p := p) (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) k1))
  have hQ : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1) (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1) :=
    Cg.sum _ fun s1 _ => Cg_qc_small hk1 s1
  have hQH : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1 * (harmonic s1 : ℚ))
      (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * Hz p s1) :=
    Cg.sum _ fun s1 hs1 => (Cg_qc_small hk1 s1).mul (Cg_harmonic (by simp at hs1; omega))
  have hQD : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1 * ∑ j ∈ range s1, (dcoef s1 j : ℚ))
      (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * ∑ j1 ∈ range s1, dz p s1 j1) :=
    Cg.sum _ fun s1 hs1 => (Cg_qc_small hk1 s1).mul
      (Cg.sum _ fun j1 hj1 => Cg_dcoef (by simp at hs1; omega) (by simp at hj1; omega))
  exact (((hA.mul hT).add (((Cg_intCast c3).mul (Cg_harmonic hℓ1)).mul hQ)).sub
    ((Cg_intCast c3).mul hQH)).sub ((Cg_intCast c2).mul hQD)

theorem Cg_g0 (h2 : p ≠ 2) (c2 c3 : ℤ) {ℓ1 k1 : ℕ} (hℓ1 : ℓ1 + 1 < p) (hk1 : k1 < p) :
    Cg p (g0 c2 c3 (ℓ1 + 1) k1) (G0z p c2 c3 ℓ1 k1) := by
  unfold g0 Nclosed G0z
  simp only [two_sub_one_inv, Rat.cast_id]
  have hT := Cg_Tsum (p := p) h2 c2 c3 hℓ1
  have hA := ((Cg_two (p := p)).pow (ℓ1 + 1)).mul
    (Cg_intCast (p := p) (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) k1))
  have hQ : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1 * m0val (1 : ℚ) s1)
      (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * m0z p s1) :=
    Cg.sum _ fun s1 _ => (Cg_qc_small hk1 s1).mul (Cg_m0 s1)
  have hQ1 : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1 * m1val (1 : ℚ) s1)
      (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * m1z p s1) :=
    Cg.sum _ fun s1 hs1 => (Cg_qc_small hk1 s1).mul (Cg_m1 (by simp at hs1; omega))
  have hQD : Cg p (∑ s1 ∈ range k1, qc (ℓ1 + 1) k1 s1 *
        ∑ j ∈ range s1, dcoef s1 j * m0val (1 : ℚ) j)
      (∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * ∑ j1 ∈ range s1, dz p s1 j1 * m0z p j1) :=
    Cg.sum _ fun s1 hs1 => (Cg_qc_small hk1 s1).mul
      (Cg.sum _ fun j1 hj1 => (Cg_dcoef (by simp at hs1; omega) (by simp at hj1; omega)).mul
        (Cg_m0 j1))
  have h := (((hA.mul (Cg_zero.sub hT)).add
    ((Cg_zero.add ((Cg_intCast c3).mul (Cg_harmonic hℓ1))).mul hQ)).sub
    ((Cg_intCast c3).mul hQ1)).sub ((Cg_intCast c2).mul hQD)
  refine h.of_eq ?_
  push_cast
  ring
omit hp in
theorem qc_eq_zero {ℓ k s : ℕ} (h : k ≤ s) : (qc ℓ k s : ℚ) = 0 := by
  rw [qc, Ico_eq_empty (by omega), sum_empty]

theorem qcz_self (ℓ1 k1 : ℕ) : qcz p ℓ1 k1 k1 = 0 := by
  rw [qcz]
  exact sum_eq_zero fun u1 hu1 => by simp at hu1; rw [if_neg (by omega)]

/-- Sums `∑_{s<k} p·qc(ℓ,k,s) · F(s)`. -/
theorem Cg_qc_sum {ℓ1 r k1 k0 : ℕ} (hr : r < p) (hk0 : k0 < p) (hk1 : k1 < p) {F : ℕ → ℚ}
    {Fz : ℕ → ℕ → ZMod p} (hF : ∀ s1 < k1 + 1, ∀ s0 < p, Cg p (F (s1 * p + s0)) (Fz s1 s0)) :
    Cg p (∑ s ∈ range (k1 * p + k0), ((p : ℚ) * qc (ℓ1 * p + r + 1) (k1 * p + k0) s) * F s)
      ((((p - 1 - r).choose k0 : ℕ) : ZMod p) * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 *
        ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) * Fz s1 s0) := by
  have hp0 := hp.out.pos
  have hext : ∑ s ∈ range (k1 * p + k0), ((p : ℚ) * qc (ℓ1 * p + r + 1) (k1 * p + k0) s) * F s =
      ∑ s ∈ range ((k1 + 1) * p), ((p : ℚ) * qc (ℓ1 * p + r + 1) (k1 * p + k0) s) * F s := by
    refine sum_subset (fun x hx => by
      simp only [mem_range] at hx ⊢
      have : (k1 + 1) * p = k1 * p + p := by ring
      omega) fun s _ hs => ?_
    simp only [mem_range, not_lt] at hs
    rw [qc_eq_zero hs, mul_zero, zero_mul]
  rw [hext, sum_range_mul_split]
  refine (Cg.sum _ fun s1 hs1 => Cg.sum _ fun s0 hs0 =>
    (Cg_pqc hr hk0 (mem_range.mp hs0) hk1).mul (hF s1 (mem_range.mp hs1) s0 (mem_range.mp hs0))).congr ?_
  rw [sum_range_succ, qcz_self, mul_sum]
  simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun s1 _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun s0 _ => by ring

omit hp in
theorem div_row (hp0 : 0 < p) {ℓ1 r : ℕ} (hr : r < p) :
    (ℓ1 * p + r + 1) / p = if r + 1 < p then ℓ1 else ℓ1 + 1 := by
  split_ifs with h
  · rw [add_assoc, div_kk hp0 h]
  · have e : ℓ1 * p + r + 1 = (ℓ1 + 1) * p + 0 := by
      have : r + 1 = p := by omega
      rw [add_assoc, this]; ring
    rw [e, div_kk hp0 hp0]

/-- **Lemma 5.1, entrywise**: the row congruence. -/
theorem Cg_row (hodd : Odd p) (h2 : p ≠ 2) (c1 c2 c3 ξ : ℤ) {ℓ1 r k1 k0 : ℕ} (hr : r < p)
    (hk0 : k0 < p) (hk1 : k1 < p) (hℓ1 : ℓ1 + 1 < p) :
    Cg p ((p : ℚ) ^ 2 * Nclosed (2 : ℚ) c1 c2 c3 ξ (ℓ1 * p + r + 1) (k1 * p + k0))
      ((((p - 1 - r).choose k0 : ℕ) : ZMod p) *
        (if r + 1 < p then 2 ^ (r + 1) * G1z p c2 c3 ℓ1 k1 else G0z p c2 c3 ℓ1 k1)) := by
  have hp0 := hp.out.pos
  set ℓ := ℓ1 * p + r + 1 with hℓdef
  set k := k1 * p + k0 with hkdef
  have hℓ : ℓ < p ^ 2 := by
    have : ℓ ≤ (ℓ1 + 1) * p := by rw [hℓdef, add_mul, one_mul]; omega
    have : (ℓ1 + 1) * p < p * p := Nat.mul_lt_mul_of_pos_right hℓ1 hp0
    rw [sq]; omega
  have hk : k < p ^ 2 := by
    have : k < (k1 + 1) * p := by rw [hkdef, add_mul, one_mul]; omega
    have : (k1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p hk1
    rw [sq]; omega
  -- the three sums
  set S0 := ∑ s ∈ range k, qc ℓ k s * m0val (1 : ℚ) s with hS0
  have e1 : (p : ℚ) * S0 = ∑ s ∈ range k, ((p : ℚ) * qc ℓ k s) * m0val (1 : ℚ) s := by
    rw [hS0, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : (p : ℚ) ^ 2 * ∑ s ∈ range k, qc ℓ k s * m1val (1 : ℚ) s =
      ∑ s ∈ range k, ((p : ℚ) * qc ℓ k s) * ((p : ℚ) * m1val (1 : ℚ) s) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e3 : (p : ℚ) ^ 2 * ∑ s ∈ range k, qc ℓ k s * ∑ j ∈ range s, dcoef s j * m0val (1 : ℚ) j =
      ∑ s ∈ range k, ((p : ℚ) * qc ℓ k s) * ((p : ℚ) * ∑ j ∈ range s, dcoef s j * m0val (1 : ℚ) j) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hmain : (p : ℚ) ^ 2 * Nclosed (2 : ℚ) c1 c2 c3 ξ ℓ k =
      (2 : ℚ) ^ ℓ * (gbinom (-(ℓ : ℤ)) k : ℚ) * ((p : ℚ) * ((p : ℚ) * ξ)) -
        (2 : ℚ) ^ ℓ * (gbinom (-(ℓ : ℤ)) k : ℚ) * ((p : ℚ) ^ 2 * Tsum (2 : ℚ) c1 c2 c3 ℓ) +
        (p : ℚ) * ((c1 : ℚ) * ((p : ℚ) * S0)) + (c3 : ℚ) * ((p : ℚ) * harmonic ℓ) * ((p : ℚ) * S0) -
        (c3 : ℚ) * ((p : ℚ) ^ 2 * ∑ s ∈ range k, qc ℓ k s * m1val (1 : ℚ) s) -
        (c2 : ℚ) * ((p : ℚ) ^ 2 * ∑ s ∈ range k, qc ℓ k s *
          ∑ j ∈ range s, dcoef s j * m0val (1 : ℚ) j) := by
    simp only [Nclosed, two_sub_one_inv, hS0]
    push_cast
    ring
  -- reductions of the pieces
  have hS0c := Cg_qc_sum (ℓ1 := ℓ1) hr hk0 hk1 (F := fun s => m0val (1 : ℚ) s)
    (Fz := fun s1 s0 => m0z p (s1 * p + s0)) (fun s1 _ s0 _ => Cg_m0 _)
  rw [← e1] at hS0c
  have hS1c := Cg_qc_sum (ℓ1 := ℓ1) hr hk0 hk1 (F := fun s => (p : ℚ) * m1val (1 : ℚ) s)
    (Fz := fun s1 s0 => if s1 * p + s0 = 0 then (0 : ZMod p) else
      Hz p ((s1 * p + s0 - 1) / p) + Hz p ((s1 * p + s0) / p))
    (fun s1 hs1 s0 hs0 => Cg_pm1 (by
      have : s1 * p + s0 < (s1 + 1) * p := by rw [add_mul, one_mul]; omega
      have : (s1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      rw [sq]; omega))
  rw [← e2] at hS1c
  have hS2c := Cg_qc_sum (ℓ1 := ℓ1) hr hk0 hk1
    (F := fun s => (p : ℚ) * ∑ j ∈ range s, dcoef s j * m0val (1 : ℚ) j)
    (Fz := fun s1 s0 => ∑ j1 ∈ range s1, dz p s1 j1 * m0z p (j1 * p + s0))
    (fun s1 hs1 s0 hs0 => Cg_pD hodd hs0 (by omega))
  rw [← e3] at hS2c
  have hA : Cg p ((2 : ℚ) ^ ℓ * (gbinom (-(ℓ : ℤ)) k : ℚ))
      ((2 : ZMod p) ^ ℓ1 * 2 ^ (r + 1) * ((gbinom (-((ℓ1 : ℤ) + 1)) k1 : ZMod p) *
        (((p - 1 - r).choose k0 : ℕ) : ZMod p))) := by
    refine ((Cg_two.pow ℓ).mul (Cg_intCast _)).congr ?_
    rw [hℓdef, hkdef, gbinom_negl_lucas hr k1 k0 hk0, add_assoc, pow_add, zmod_pow_mul_p]
  have hxi : (p : ℚ) * ξ ∈ pIntRing p := mul_mem (natCast_mem _ p) (intCast_mem _ ξ)
  have htot := ((((hA.mul (Cg_p_mul hxi)).sub (hA.mul (Cg_p2Tsum h2 c1 c2 c3 hℓ))).add
    (Cg_p_mul (mul_mem (intCast_mem _ c1) hS0c.1))).add
    (((Cg_intCast c3).mul (Cg_pharm hℓ)).mul hS0c)).sub
    ((Cg_intCast c3).mul hS1c) |>.sub ((Cg_intCast c2).mul hS2c)
  rw [← hmain] at htot
  refine htot.congr ?_
  -- compare the reductions
  rw [hℓdef, div_row hp0 hr]
  simp only [sum_m0 hr, sum_m1 hr, sum_D hr]
  have aux : ∀ (a : ZMod p) (X : ℕ → ZMod p),
      ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * (a * X s1) = a * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * X s1 := by
    intro a X
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hgb : (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) k1 : ZMod p) = (gbinom (-((ℓ1 : ℤ) + 1)) k1 : ZMod p) := by
    push_cast; rfl
  by_cases h : r + 1 < p
  · simp only [if_pos h]
    rw [G1z, hgb]
    have : ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 * 2 ^ (r + 1) =
        2 ^ (r + 1) * ∑ s1 ∈ range k1, qcz p ℓ1 k1 s1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    simp only [mul_left_comm (qcz p ℓ1 k1 _) ((2 : ZMod p) ^ (r + 1)), ← mul_sum]
    ring
  · simp only [if_neg h]
    have hr' : r + 1 = p := by omega
    rw [G0z, hgb, hr', two_pow_p]
    ring

end row

end FourNum.NV
