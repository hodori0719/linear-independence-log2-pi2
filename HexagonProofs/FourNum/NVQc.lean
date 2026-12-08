module

public import Mathlib
public import HexagonProofs.FourNum.NVCg

@[expose] public section

/-!
# NonVanishing, part 4b: reduction of the `q_ℓ`-coefficients and of the `s₀`-sums

For `ℓ = ℓ₁p + r + 1`, `k = k₁p + k₀`, `s = s₁p + s₀`:

* `p · qc(ℓ, k, s) ≡ C(p-1-r, k₀) · C(r, p-1-s₀) · qc(ℓ₁+1, k₁, s₁)` (`Cg_pqc`, two Lucas steps);
* `p · ∑_{j<s} d(s,j) m₀(j) ≡ ∑_{j₁<s₁} d(s₁,j₁) m₀(j₁p + s₀)` (`Cg_pD`);
* the sums over `s₀` against `C(r, p-1-s₀)` (`sum_m0`, `sum_m1`, `sum_D`) produce the factor
  `2^{r+1}` for `r + 1 < p` and the small functionals for `r + 1 = p`.
-/

namespace FourNum.NV

open Finset Zeta3

section qc
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem qc_eq_range (ℓ k s : ℕ) : (qc ℓ k s : ℚ) = ∑ u ∈ range k,
    if s ≤ u then (gbinom (-(ℓ : ℤ)) (k - 1 - u) : ℚ) * (((u + 1 : ℕ) : ℚ))⁻¹ *
      (((ℓ - 1).choose (u - s) : ℕ) : ℚ) else 0 := by
  rw [qc, ← sum_filter]
  have h : (range k).filter (fun u => s ≤ u) = Ico s k := by
    ext u
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h]
  refine sum_congr rfl fun u _ => ?_
  push_cast
  rw [div_eq_mul_inv]

/-- `qc(ℓ₁+1, k₁, s₁)` in `ZMod p`. -/
def qcz (p ℓ1 k1 s1 : ℕ) : ZMod p := ∑ u1 ∈ range k1,
  if s1 ≤ u1 then (gbinom (-((ℓ1 + 1 : ℕ) : ℤ)) (k1 - 1 - u1) : ZMod p) *
    (((u1 + 1 : ℕ) : ZMod p))⁻¹ * ((ℓ1.choose (u1 - s1) : ℕ) : ZMod p) else 0

theorem Cg_qc_small {ℓ1 k1 : ℕ} (hk1 : k1 < p) (s1 : ℕ) :
    Cg p (qc (ℓ1 + 1) k1 s1) (qcz p ℓ1 k1 s1) := by
  rw [qc_eq_range, qcz]
  refine Cg.sum _ fun u hu => ?_
  simp only [mem_range] at hu
  split_ifs
  · exact (((Cg_intCast _).mul (Cg_inv_succ (by omega))).mul (Cg_natCast _)).of_eq (by simp)
  · exact Cg_zero

/-- Lucas' theorem in `ZMod p` for natural binomials. -/
theorem choose_lucas_zmod {a1 a0 b1 b0 : ℕ} (ha0 : a0 < p) (hb0 : b0 < p) :
    (((a1 * p + a0).choose (b1 * p + b0) : ℕ) : ZMod p) =
      ((a0.choose b0 : ℕ) : ZMod p) * ((a1.choose b1 : ℕ) : ZMod p) := by
  have hp0 := hp.out.pos
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := a1 * p + a0) (k := b1 * p + b0)
    (p := p)
  have m1 : (a1 * p + a0) % p = a0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha0]
  have m2 : (b1 * p + b0) % p = b0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb0]
  rw [m1, m2, div_kk hp0 ha0, div_kk hp0 hb0] at hL
  have hL' := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hL
  push_cast at hL'
  exact hL'

omit hp in
theorem le_mp_iff {s1 s0 u1 : ℕ} (hp0 : 0 < p) (hs0 : s0 < p) :
    s1 * p + s0 ≤ u1 * p + (p - 1) ↔ s1 ≤ u1 := by
  constructor
  · intro h
    by_contra hc
    have : (u1 + 1) * p ≤ s1 * p := Nat.mul_le_mul_right p (by omega)
    have e : (u1 + 1) * p = u1 * p + p := by ring
    omega
  · intro h
    have : s1 * p ≤ u1 * p := Nat.mul_le_mul_right p h
    omega

omit hp in
theorem sub_mp4 (hp0 : 0 < p) {k1 k0 u1 : ℕ} (h : u1 < k1) :
    k1 * p + k0 - 1 - (u1 * p + (p - 1)) = (k1 - 1 - u1) * p + k0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k1 = u1 + 1 + d := ⟨k1 - u1 - 1, by omega⟩
  have e1 : (u1 + 1 + d) * p = u1 * p + p + d * p := by ring
  have e2 : u1 + 1 + d - 1 - u1 = d := by omega
  rw [e1, e2]
  omega

omit hp in
theorem sub_mp5 (hp0 : 0 < p) {s1 s0 u1 : ℕ} (h : s1 ≤ u1) (hs0 : s0 < p) :
    u1 * p + (p - 1) - (s1 * p + s0) = (u1 - s1) * p + (p - 1 - s0) := by
  obtain ⟨d, rfl⟩ : ∃ d, u1 = s1 + d := ⟨u1 - s1, by omega⟩
  have e1 : (s1 + d) * p = s1 * p + d * p := by ring
  have e2 : s1 + d - s1 = d := by omega
  rw [e1, e2]
  omega

/-- `p · qc(ℓ₁p+r+1, k₁p+k₀, s₁p+s₀) ≡ C(p-1-r,k₀) C(r,p-1-s₀) qc(ℓ₁+1,k₁,s₁)`. -/
theorem Cg_pqc {ℓ1 r k1 k0 s1 s0 : ℕ} (hr : r < p) (hk0 : k0 < p) (hs0 : s0 < p)
    (hk1 : k1 < p) :
    Cg p ((p : ℚ) * qc (ℓ1 * p + r + 1) (k1 * p + k0) (s1 * p + s0))
      ((((p - 1 - r).choose k0 : ℕ) : ZMod p) * ((r.choose (p - 1 - s0) : ℕ) : ZMod p) *
        qcz p ℓ1 k1 s1) := by
  have hp0 := hp.out.pos
  have hk : k1 * p + k0 < p ^ 2 := by
    have : k1 * p + k0 < (k1 + 1) * p := by rw [add_mul, one_mul]; omega
    have : (k1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p hk1
    rw [sq]
    omega
  rw [qc_eq_range, mul_sum]
  have hterm : ∀ u ∈ range (k1 * p + k0), Cg p ((p : ℚ) * (if s1 * p + s0 ≤ u then
      (gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) (k1 * p + k0 - 1 - u) : ℚ) * (((u + 1 : ℕ) : ℚ))⁻¹ *
        (((ℓ1 * p + r + 1 - 1).choose (u - (s1 * p + s0)) : ℕ) : ℚ) else 0))
      (if s1 * p + s0 ≤ u then
        (gbinom (-((ℓ1 * p + r + 1 : ℕ) : ℤ)) (k1 * p + k0 - 1 - u) : ZMod p) *
          (if p ∣ u + 1 then ((((u + 1) / p : ℕ) : ZMod p))⁻¹ else 0) *
          (((ℓ1 * p + r + 1 - 1).choose (u - (s1 * p + s0)) : ℕ) : ZMod p) else 0) := by
    intro u hu
    simp only [mem_range] at hu
    by_cases hsu : s1 * p + s0 ≤ u
    · rw [if_pos hsu, if_pos hsu]
      exact (((Cg_intCast _).mul (Cg_pdiv (p := p) (n := u + 1) (Nat.succ_pos u) (by omega))).mul
        (Cg_natCast _)).of_eq (by simp only [div_eq_mul_inv]; ring)
    · rw [if_neg hsu, if_neg hsu]
      exact Cg_p_mul (zero_mem _)
  refine (Cg.sum _ hterm).congr ?_
  rw [sum_range_dvd p hp0 _ (fun u h => by simp [h]) _, div_kk hp0 hk0, qcz, mul_sum]
  refine sum_congr rfl fun u1 hu1 => ?_
  simp only [mem_range] at hu1
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0]
  by_cases hsu : s1 ≤ u1
  · rw [if_pos ((le_mp_iff hp0 hs0).mpr hsu), if_pos hsu, sub_mp4 hp0 hu1,
      gbinom_negl_lucas hr _ _ hk0, Nat.add_sub_cancel, sub_mp5 hp0 hsu hs0,
      choose_lucas_zmod hr (by omega)]
    push_cast
    ring
  · rw [if_neg (fun h => hsu ((le_mp_iff hp0 hs0).mp h)), if_neg hsu, mul_zero]

end qc

/-! ## The derivative sums -/

section dsum
variable {p : ℕ} [hp : Fact p.Prime]

/-- `d(s, j) = (-1)^{s-1-j}/(s-j)` in `ZMod p`. -/
def dz (p s j : ℕ) : ZMod p := (-1) ^ (s - 1 - j) * (((s - j : ℕ) : ZMod p))⁻¹

theorem Cg_dcoef {s j : ℕ} (hs : s < p) (hj : j < s) : Cg p (dcoef s j) (dz p s j) :=
  ((Cg_neg_one_pow _).mul (Cg_inv_natCast (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))).of_eq
    (by simp only [dcoef, div_eq_mul_inv])

omit hp in
theorem sub_mp6 (hp0 : 0 < p) {s1 s0 v1 : ℕ} (h : v1 < s1) :
    s1 * p + s0 - 1 - (v1 * p + (p - 1)) = (s1 - 1 - v1) * p + s0 := by
  obtain ⟨d, rfl⟩ : ∃ d, s1 = v1 + 1 + d := ⟨s1 - v1 - 1, by omega⟩
  have e1 : (v1 + 1 + d) * p = v1 * p + p + d * p := by ring
  have e2 : v1 + 1 + d - 1 - v1 = d := by omega
  rw [e1, e2]
  omega

/-- `p · ∑_{j<s} d(s,j) m₀(j) ≡ ∑_{j₁<s₁} d(s₁,j₁) m₀(j₁p + s₀)` for `s = s₁p + s₀`. -/
theorem Cg_pD (hodd : Odd p) {s1 s0 : ℕ} (hs0 : s0 < p) (hs1 : s1 < p) :
    Cg p ((p : ℚ) * ∑ j ∈ range (s1 * p + s0), dcoef (s1 * p + s0) j * m0val (1 : ℚ) j)
      (∑ j1 ∈ range s1, dz p s1 j1 * m0z p (j1 * p + s0)) := by
  have hp0 := hp.out.pos
  have hs : s1 * p + s0 < p ^ 2 := by
    have : s1 * p + s0 < (s1 + 1) * p := by rw [add_mul, one_mul]; omega
    have : (s1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p hs1
    rw [sq]
    omega
  set s := s1 * p + s0 with hsdef
  rw [mul_sum]
  have hterm : ∀ j ∈ range s, Cg p ((p : ℚ) * (dcoef s j * m0val (1 : ℚ) j))
      ((-1) ^ (s - 1 - j) * (if p ∣ s - j then (((s - j) / p : ℕ) : ZMod p)⁻¹ else 0) * m0z p j) := by
    intro j hj
    simp only [mem_range] at hj
    exact (((Cg_neg_one_pow _).mul (Cg_pdiv (n := s - j) (by omega) (by omega))).mul
      (Cg_m0 j)).of_eq (by simp only [dcoef, div_eq_mul_inv]; ring)
  refine (Cg.sum _ hterm).congr ?_
  rw [← sum_range_reflect]
  rw [sum_congr rfl (g := fun v => (-1 : ZMod p) ^ v *
      (if p ∣ v + 1 then (((v + 1) / p : ℕ) : ZMod p)⁻¹ else 0) * m0z p (s - 1 - v))
    (fun v hv => by
      simp only [mem_range] at hv
      rw [show s - 1 - (s - 1 - v) = v by omega, show s - (s - 1 - v) = v + 1 by omega])]
  rw [sum_range_dvd p hp0 _ (fun v h => by simp [h]) s, hsdef, div_kk hp0 hs0,
    ← sum_range_reflect]
  refine sum_congr rfl fun v1 hv1 => ?_
  simp only [mem_range] at hv1
  rw [mp_succ, if_pos (dvd_mul_left p _), Nat.mul_div_cancel _ hp0, neg_one_pow_mp hodd,
    sub_mp6 hp0 (by omega : s1 - 1 - v1 < s1), dz, show s1 - 1 - v1 + 1 = s1 - v1 by omega,
    show s1 - 1 - (s1 - 1 - v1) = v1 by omega]

end dsum

/-! ## The sums over `s₀` -/

section s0sum
variable {p : ℕ} [hp : Fact p.Prime]

theorem sumE {r : ℕ} (hr : r < p) :
    ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) = 2 ^ r := by
  rw [← sum_range_reflect]
  rw [sum_congr rfl (g := fun t => ((r.choose t : ℕ) : ZMod p)) (fun t ht => by
    simp only [mem_range] at ht
    rw [show p - 1 - (p - 1 - t) = t by omega])]
  have h : ∑ t ∈ range p, ((r.choose t : ℕ) : ZMod p) = ∑ t ∈ range (r + 1), ((r.choose t : ℕ) : ZMod p) := by
    symm
    refine sum_subset (fun x hx => by simp at hx ⊢; omega) fun t _ ht => ?_
    simp only [mem_range, not_lt] at ht
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [h, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  rfl

theorem E0 {r : ℕ} (hr : r < p) :
    ((r.choose (p - 1 - 0) : ℕ) : ZMod p) = if r + 1 < p then 0 else 1 := by
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [show p - 1 - 0 = r by omega, Nat.choose_self, Nat.cast_one]

theorem two_pow_p : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2

theorem sum_m0 {r : ℕ} (hr : r < p) (s1 : ℕ) :
    ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) * m0z p (s1 * p + s0) =
      if r + 1 < p then 2 ^ (r + 1) else m0z p s1 := by
  have hp0 := hp.out.pos
  have hv : ∀ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) * m0z p (s1 * p + s0) =
      ((r.choose (p - 1 - s0) : ℕ) : ZMod p) * 2 -
        (if s0 = 0 then ((r.choose (p - 1 - 0) : ℕ) : ZMod p) * (if s1 = 0 then 1 else 0) else 0) := by
    intro s0 _
    unfold m0z
    by_cases h0 : s0 = 0
    · subst h0
      by_cases h1 : s1 = 0
      · subst h1
        rw [if_pos (by simp), if_pos rfl, if_pos rfl]
        ring
      · have : s1 * p + 0 ≠ 0 := by
          have := Nat.mul_pos (Nat.pos_of_ne_zero h1) hp0; omega
        rw [if_neg this, if_pos rfl, if_neg h1]
        ring
    · have : s1 * p + s0 ≠ 0 := by omega
      rw [if_neg this, if_neg h0]
      ring
  rw [sum_congr rfl hv, sum_sub_distrib, ← sum_mul, sumE hr, sum_ite_eq' (range p) 0,
    if_pos (mem_range.mpr hp0), E0 hr]
  simp only [m0z]
  by_cases h : r + 1 < p
  · simp only [if_pos h, zero_mul, sub_zero]
    ring
  · have hr' : r = p - 1 := by omega
    have h2 : (2 : ZMod p) ^ r * 2 = 2 := by
      rw [hr', ← pow_succ, Nat.sub_add_cancel hp0, two_pow_p]
    simp only [if_neg h, one_mul]
    rw [h2]
    split_ifs <;> ring

theorem pm1_value {s1 s0 : ℕ} (hs0 : s0 < p) :
    (if s1 * p + s0 = 0 then (0 : ZMod p) else Hz p ((s1 * p + s0 - 1) / p) + Hz p ((s1 * p + s0) / p)) =
      if s0 = 0 then m1z p s1 else 2 * Hz p s1 := by
  have hp0 := hp.out.pos
  unfold m1z
  by_cases h0 : s0 = 0
  · subst h0
    by_cases h1 : s1 = 0
    · subst h1; simp
    · have hne : s1 * p + 0 ≠ 0 := by
        have := Nat.mul_pos (Nat.pos_of_ne_zero h1) hp0; omega
      have e1 : (s1 * p + 0 - 1) / p = s1 - 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, s1 = t + 1 := ⟨s1 - 1, by omega⟩
        have e : (t + 1) * p + 0 - 1 = t * p + (p - 1) := by
          have : (t + 1) * p = t * p + p := by ring
          omega
        rw [e, div_mp hp0]
        rfl
      rw [if_neg hne, e1, add_zero, Nat.mul_div_cancel _ hp0, if_pos rfl, if_neg h1]
  · have hne : s1 * p + s0 ≠ 0 := by omega
    have e1 : (s1 * p + s0 - 1) / p = s1 := by
      rw [show s1 * p + s0 - 1 = s1 * p + (s0 - 1) by omega, div_kk hp0 (by omega)]
    rw [if_neg hne, e1, div_kk hp0 hs0, if_neg h0]
    ring

theorem sum_m1 {r : ℕ} (hr : r < p) (s1 : ℕ) :
    ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) *
      (if s1 * p + s0 = 0 then (0 : ZMod p) else Hz p ((s1 * p + s0 - 1) / p) + Hz p ((s1 * p + s0) / p)) =
      if r + 1 < p then 2 ^ (r + 1) * Hz p s1 else m1z p s1 := by
  have hp0 := hp.out.pos
  have hv : ∀ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) *
      (if s1 * p + s0 = 0 then (0 : ZMod p) else Hz p ((s1 * p + s0 - 1) / p) + Hz p ((s1 * p + s0) / p)) =
      ((r.choose (p - 1 - s0) : ℕ) : ZMod p) * (2 * Hz p s1) +
        (if s0 = 0 then ((r.choose (p - 1 - 0) : ℕ) : ZMod p) * (m1z p s1 - 2 * Hz p s1) else 0) := by
    intro s0 hs0
    simp only [mem_range] at hs0
    rw [pm1_value hs0]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl hv, sum_add_distrib, ← sum_mul, sumE hr, sum_ite_eq' (range p) 0,
    if_pos (mem_range.mpr hp0), E0 hr]
  split_ifs with h1
  · ring
  · have : r = p - 1 := by omega
    have h2p : (2 : ZMod p) ^ r * 2 = 2 := by
      rw [this, ← pow_succ, Nat.sub_add_cancel hp0, two_pow_p]
    linear_combination Hz p s1 * h2p

theorem sum_D {r : ℕ} (hr : r < p) (s1 : ℕ) :
    ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) *
      ∑ j1 ∈ range s1, dz p s1 j1 * m0z p (j1 * p + s0) =
      if r + 1 < p then 2 ^ (r + 1) * ∑ j1 ∈ range s1, dz p s1 j1
      else ∑ j1 ∈ range s1, dz p s1 j1 * m0z p j1 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have h : ∀ j1 ∈ range s1, ∑ s0 ∈ range p, ((r.choose (p - 1 - s0) : ℕ) : ZMod p) *
      (dz p s1 j1 * m0z p (j1 * p + s0)) =
      dz p s1 j1 * (if r + 1 < p then 2 ^ (r + 1) else m0z p j1) := by
    intro j1 _
    rw [← sum_m0 hr j1, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h]
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · rfl

end s0sum

end FourNum.NV
