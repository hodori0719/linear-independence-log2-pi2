module

public import Mathlib
public import HexagonProofs.Zeta3

@[expose] public section

/-!
# Lemma 4.1: Lucas' theorem for integer upper arguments

For a prime `p`, `x = x₁ p + x₀` with `0 ≤ x₀ < p` (that is, `x₁ = x / p`, `x₀ = x % p`) and `s₀ < p`:
`binom(x, s₁ p + s₀) ≡ binom(x₁, s₁) binom(x₀, s₀) (mod p)`, for every `x : ℤ`, negative included.

Route: `gbinom = Ring.choose`; Vandermonde (`Ring.add_choose_eq`) gives periodicity of `binom(·, s)` mod `p`
with period `p^E` whenever `s < p^E`; shifting `x` to a nonnegative integer reduces to Mathlib's Lucas.
-/

namespace Zeta3

open Finset

theorem gbinom_eq_choose (x : ℤ) (k : ℕ) : gbinom x k = Ring.choose x k := by
  unfold gbinom
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [Ring.choose_natCast]
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 0 < n ∧ x = -(n : ℤ) := ⟨x.natAbs, by omega, by omega⟩
    rw [Ring.choose_neg]
    have h1 : ((n : ℤ) + (k : ℤ) - 1) = ((n + k - 1 : ℕ) : ℤ) := by omega
    rw [h1, Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast]
    simp

/-- `p ∣ binom(p^E T, k)` for `0 < k < p^E`. -/
theorem choose_pow_mul_zmod (p : ℕ) [hp : Fact p.Prime] :
    ∀ (E T k : ℕ), 0 < k → k < p ^ E → (((p ^ E * T).choose k : ℕ) : ZMod p) = 0 := by
  intro E
  induction E with
  | zero => intro T k hk hk'; simp at hk'; omega
  | succ E ih =>
    intro T k hk hk'
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := p ^ (E + 1) * T) (k := k) (p := p)
    have e1 : p ^ (E + 1) * T = p * (p ^ E * T) := by rw [pow_succ']; ring
    have h1 : p ^ (E + 1) * T % p = 0 := by rw [e1]; exact Nat.mul_mod_right _ _
    have h2 : p ^ (E + 1) * T / p = p ^ E * T := by
      rw [e1]; exact Nat.mul_div_cancel_left _ hp.out.pos
    rw [h1, h2] at hL
    have hc : (((p ^ (E + 1) * T).choose k : ℕ) : ZMod p) =
        ((((Nat.choose 0 (k % p) * (p ^ E * T).choose (k / p) : ℕ) : ℤ) : ZMod p)) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hL
      exact_mod_cast this
    rw [hc]
    by_cases hkp : k % p = 0
    · have hdm := Nat.div_add_mod k p
      have hk1 : 0 < k / p := by
        rcases Nat.eq_zero_or_pos (k / p) with h | h
        · rw [h, mul_zero, zero_add, hkp] at hdm; omega
        · exact h
      have hk2 : k / p < p ^ E := by
        rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact hk'
      push_cast
      rw [ih T (k / p) hk1 hk2, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k % p)]; simp

/-- Periodicity: `binom(y + p^E T, s) ≡ binom(y, s) (mod p)` when `s < p^E`. -/
theorem choose_periodic (p : ℕ) [hp : Fact p.Prime] (y : ℤ) (E T s : ℕ) (hs : s < p ^ E) :
    ((Ring.choose (y + ((p ^ E * T : ℕ) : ℤ)) s : ℤ) : ZMod p) = ((Ring.choose y s : ℤ) : ZMod p) := by
  rw [Ring.add_choose_eq s (Commute.all _ _), Int.cast_sum]
  rw [Finset.sum_eq_single (s, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hab : a + b = s := by simpa using hab
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exfalso; apply hne; subst h; simp at hab; simp [hab]
      · exact h
    simp only at hab ⊢
    rw [Int.cast_mul, Ring.choose_natCast, Int.cast_natCast,
      choose_pow_mul_zmod p E T b hb (by omega), mul_zero]
  · intro h; exact absurd (by simp : (s, 0) ∈ antidiagonal s) h

/-- **Lemma 4.1** for `Ring.choose` on `ℤ`. -/
theorem choose_lucas (p : ℕ) [hp : Fact p.Prime] (x : ℤ) (s1 s0 : ℕ) (hs0 : s0 < p) :
    ((Ring.choose x (s1 * p + s0) : ℤ) : ZMod p) =
      ((Ring.choose (x / p) s1 : ℤ) : ZMod p) * ((Ring.choose (x % p) s0 : ℤ) : ZMod p) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp0 : 0 < p := hp.out.pos
  set s := s1 * p + s0 with hs
  have hsE : s < p ^ (s + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hp1) (Nat.pow_le_pow_right hp0 (by omega))
  have hs1 : s1 < p ^ s := lt_of_le_of_lt (by nlinarith) (Nat.lt_pow_self hp1)
  set T := x.natAbs with hT
  have hTle : T ≤ p ^ (s + 1) * T := Nat.le_mul_of_pos_left T (pow_pos hp0 _)
  have hpos : 0 ≤ x + ((p ^ (s + 1) * T : ℕ) : ℤ) := by
    have : ((T : ℕ) : ℤ) ≤ ((p ^ (s + 1) * T : ℕ) : ℤ) := by exact_mod_cast hTle
    rcases Int.natAbs_eq x with h | h <;> omega
  set n : ℕ := (x + ((p ^ (s + 1) * T : ℕ) : ℤ)).toNat with hn_def
  have hn : ((n : ℕ) : ℤ) = x + ((p ^ (s + 1) * T : ℕ) : ℤ) := Int.toNat_of_nonneg hpos
  have e1 : x + ((p ^ (s + 1) * T : ℕ) : ℤ) = x + (p : ℤ) * ((p ^ s * T : ℕ) : ℤ) := by
    push_cast; ring
  have hmod : (((n % p : ℕ) : ℤ)) = x % p := by
    rw [Int.natCast_mod, hn, e1, Int.add_mul_emod_self_left]
  have hdiv : (((n / p : ℕ) : ℤ)) = x / p + ((p ^ s * T : ℕ) : ℤ) := by
    rw [Int.natCast_div, hn, e1, Int.add_mul_ediv_left _ _ (by exact_mod_cast hp0.ne')]
  have hsm : s % p = s0 := by
    rw [hs, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs0]
  have hsd : s / p = s1 := by
    rw [hs, add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hs0, zero_add]
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := n) (k := s) (p := p)
  rw [hsm, hsd] at hL
  have hL' := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hL
  rw [← choose_periodic p x (s + 1) T s hsE, ← hn, Ring.choose_natCast]
  rw [hL']
  have c1 : ((((n % p).choose s0 : ℕ) : ℤ) : ZMod p) = ((Ring.choose (x % p) s0 : ℤ) : ZMod p) := by
    rw [← hmod, Ring.choose_natCast]
  have c2 : ((((n / p).choose s1 : ℕ) : ℤ) : ZMod p) = ((Ring.choose (x / p) s1 : ℤ) : ZMod p) := by
    rw [← choose_periodic p (x / p) s T s1 hs1, ← hdiv, Ring.choose_natCast]
  rw [Int.cast_mul, c1, c2]
  ring

/-- **Lemma 4.1** (Lucas' theorem for integer upper arguments), stated for `gbinom`. -/
theorem gbinom_lucas (p : ℕ) [Fact p.Prime] (x : ℤ) (s1 s0 : ℕ) (hs0 : s0 < p) :
    ((gbinom x (s1 * p + s0) : ℤ) : ZMod p) =
      ((gbinom (x / p) s1 : ℤ) : ZMod p) * ((gbinom (x % p) s0 : ℤ) : ZMod p) := by
  simp only [gbinom_eq_choose]
  exact choose_lucas p x s1 s0 hs0

end Zeta3
