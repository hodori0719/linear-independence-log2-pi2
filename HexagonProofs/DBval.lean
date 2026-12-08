module

public import Mathlib
public import HexagonProofs.DenomBound

@[expose] public section

/-!
# Lemmas 2.2–2.3: valuations of the entries of `𝒩` and the scaling argument

`V q e x` says `v_q(x) ≥ -e`, i.e. `q^e x` is `q`-integral. We bound `v_q` of every entry of
`𝒩^{(N,m)}(X₀)` (Lemma 2.2) and deduce `DBval` by scaling rows and columns (Lemma 2.3).
-/

namespace Zeta3

open Finset Polynomial Matrix Filter

section val
variable {q : ℕ} [hq : Fact q.Prime]

/-- `v_q(x) ≥ -e`. -/
def V (q : ℕ) [Fact q.Prime] (e : ℕ) (x : ℚ) : Prop := (q : ℚ) ^ e * x ∈ pIntRing q

theorem V_mono {e e' : ℕ} {x : ℚ} (h : V q e x) (he : e ≤ e') : V q e' x :=
  pow_mul_mem_of_le h he

theorem V_of_mem {x : ℚ} (h : x ∈ pIntRing q) (e : ℕ) : V q e x :=
  mul_mem (pow_mem (natCast_mem _ q) e) h

theorem V_zero {e : ℕ} : V q e 0 := by
  unfold V
  rw [mul_zero]
  exact zero_mem _

theorem V_add {e : ℕ} {x y : ℚ} (hx : V q e x) (hy : V q e y) : V q e (x + y) := by
  unfold V at *
  rw [mul_add]
  exact add_mem hx hy

theorem V_neg {e : ℕ} {x : ℚ} (hx : V q e x) : V q e (-x) := by
  unfold V at *
  rw [mul_neg]
  exact neg_mem hx

theorem V_sub {e : ℕ} {x y : ℚ} (hx : V q e x) (hy : V q e y) : V q e (x - y) := by
  rw [sub_eq_add_neg]
  exact V_add hx (V_neg hy)

theorem V_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {e : ℕ} (h : ∀ i ∈ s, V q e (f i)) :
    V q e (∑ i ∈ s, f i) := by
  unfold V at *
  rw [mul_sum]
  exact sum_mem h

theorem V_mul {a b : ℕ} {x y : ℚ} (hx : V q a x) (hy : V q b y) : V q (a + b) (x * y) := by
  unfold V at *
  have e : (q : ℚ) ^ (a + b) * (x * y) = ((q : ℚ) ^ a * x) * ((q : ℚ) ^ b * y) := by ring
  rw [e]
  exact mul_mem hx hy

theorem V_mem_mul {e : ℕ} {z x : ℚ} (hz : z ∈ pIntRing q) (hx : V q e x) : V q e (z * x) := by
  have := V_mul (V_of_mem hz 0) hx
  rwa [zero_add] at this

theorem V_int_mul {e : ℕ} (z : ℤ) {x : ℚ} (hx : V q e x) : V q e ((z : ℚ) * x) :=
  V_mem_mul (intCast_mem _ z) hx

theorem V_pow {e : ℕ} {x : ℚ} (h : V q e x) (s : ℕ) : V q (s * e) (x ^ s) := by
  induction s with
  | zero =>
    unfold V
    rw [zero_mul, pow_zero, pow_zero, mul_one]
    exact one_mem _
  | succ s ih =>
    rw [pow_succ, Nat.succ_mul]
    exact V_mul ih h

/-- `v_q(1/n) ≥ -L` when `0 < n < q^{L+1}`. -/
theorem V_inv_nat (L : ℕ) : ∀ {n : ℕ}, 0 < n → n < q ^ (L + 1) → V q L ((n : ℚ)⁻¹) := by
  induction L with
  | zero =>
    intro n hn h
    unfold V
    rw [pow_zero, one_mul]
    exact natCast_inv_mem (Nat.not_dvd_of_pos_of_lt hn (by simpa using h))
  | succ L ih =>
    intro n hn h
    by_cases hd : q ∣ n
    · obtain ⟨n1, rfl⟩ := hd
      have hn1 : 0 < n1 := Nat.pos_of_mul_pos_left hn
      have h1 : n1 < q ^ (L + 1) := by
        rw [pow_succ' q (L + 1)] at h
        exact Nat.lt_of_mul_lt_mul_left h
      have := ih hn1 h1
      unfold V at this ⊢
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
      have e : (q : ℚ) ^ (L + 1) * (((q * n1 : ℕ) : ℚ))⁻¹ = (q : ℚ) ^ L * (n1 : ℚ)⁻¹ := by
        rw [Nat.cast_mul, mul_inv, pow_succ, mul_assoc, mul_inv_cancel_left₀ hq0]
      rw [e]
      exact this
    · unfold V
      exact mul_mem (pow_mem (natCast_mem _ q) _) (natCast_inv_mem hd)

theorem V_inv_succ (L : ℕ) {i : ℕ} (h : i + 1 < q ^ (L + 1)) : V q L ((((i + 1 : ℕ) : ℚ))⁻¹) :=
  V_inv_nat L (Nat.succ_pos i) h

theorem V_half_one : V q 1 ((1 : ℚ) / 2) := by
  have e : ((1 : ℚ) / 2) = ((2 : ℕ) : ℚ)⁻¹ := by norm_num
  rw [e]
  apply V_inv_nat 1 (by norm_num)
  have := hq.out.two_le
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ q ^ 2 := Nat.pow_le_pow_left this 2

theorem V_half_odd (h2 : q ≠ 2) (e : ℕ) : V q e ((1 : ℚ) / 2) := V_of_mem (half_mem h2) e

end val

/-! ## The pieces of `N_{ℓ,k}` -/

section pieces
variable {q : ℕ} [hq : Fact q.Prime]

theorem V_H (s : ℕ) {n L : ℕ} (h : n < q ^ (L + 1)) : V q (s * L) (H s n) := by
  rw [H_eq_inv]
  refine V_sum _ _ fun i hi => V_pow (V_inv_succ L ?_) s
  simp at hi
  omega

theorem M2b_eq_inv (A : ℤ) (r : ℕ) : M2b A r =
    ∑ t ∈ range (r + 1), ((gbinom A (r - t) : ℤ) : ℚ) * (-1) ^ t * (((t + 1 : ℕ) : ℚ))⁻¹ := by
  rw [M2b]
  refine sum_congr rfl fun t _ => ?_
  push_cast
  ring

theorem V_M2b (A : ℤ) {r L : ℕ} (h : r + 1 < q ^ (L + 1)) : V q L (M2b A r) := by
  rw [M2b_eq_inv]
  refine V_sum _ _ fun t ht => ?_
  simp at ht
  exact V_mem_mul (mul_mem (intCast_mem _ _) (neg_one_pow_mem t)) (V_inv_succ L (by omega))

theorem M3b_eq_inv (A : ℤ) (r : ℕ) : M3b A r =
    -(1 / 2) * ∑ j ∈ range r, (-1) ^ j * ((((j + 1 : ℕ) : ℚ))⁻¹ * M2b A (r - (j + 1))) := by
  rw [M3b]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The general bound for `𝓜₃`: `v_q ≥ -(d + 2L)` when `r < q^{L+1}`, `v_q(1/2) ≥ -d`. -/
theorem V_M3b (A : ℤ) {r L d : ℕ} (h2 : 0 < r → V q d ((1 : ℚ) / 2)) (h : r < q ^ (L + 1)) :
    V q (d + (L + L)) (M3b A r) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rw [M3b_eq_inv, range_zero, sum_empty, mul_zero]
    exact V_zero
  rw [M3b_eq_inv, neg_mul]
  refine V_neg (V_mul (h2 hr) (V_sum _ _ fun j hj => ?_))
  simp at hj
  exact V_mem_mul (neg_one_pow_mem j) (V_mul (V_inv_succ L (by omega)) (V_M2b A (by omega)))

/-- The middle bound for `𝓜₃`: `v_q ≥ -1` when `q` is odd and `r + 1 < 2q`. -/
theorem two_mul_le_sq : 2 * q ≤ q ^ (1 + 1) := by
  simp only [pow_succ, pow_zero, one_mul]
  exact Nat.mul_le_mul_right q hq.out.two_le

theorem V_M3b_mid (h2 : q ≠ 2) (A : ℤ) {r : ℕ} (h : r + 1 < 2 * q) : V q 1 (M3b A r) := by
  have hq2 := two_mul_le_sq (q := q)
  rw [M3b_eq_inv, neg_mul]
  refine V_neg (V_mem_mul (half_mem h2) (V_sum _ _ fun j hj => ?_))
  simp at hj
  refine V_mem_mul (neg_one_pow_mem j) ?_
  by_cases hjq : j + 1 < q
  · have := V_mul (V_inv_succ 0 (q := q) (i := j) (by rw [zero_add, pow_one]; exact hjq))
      (V_M2b A (L := 1) (r := r - (j + 1)) (by omega))
    rwa [zero_add] at this
  · have := V_mul (V_inv_succ 1 (q := q) (i := j) (by omega))
      (V_M2b A (L := 0) (r := r - (j + 1)) (by rw [zero_add, pow_one]; omega))
    rwa [add_zero] at this

theorem Nl_eval_eq (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) : (Nl c N ℓ k).eval (X0 : ℚ) =
    (gbinom (-(ℓ : ℤ)) k : ℚ) * ((X0 : ℚ) - ((c.c2 : ℚ) * H 2 (N + ℓ) + (c.c3 : ℚ) * H 3 (N + ℓ)))
      + Mq c N ℓ k := by
  simp [Nl]

theorem Mq_eq_inv (c : Coeffs) (N ℓ k : ℕ) : Mq c N ℓ k =
    ∑ u ∈ range k, (gbinom (-(ℓ : ℤ)) (k - (u + 1)) : ℚ) *
      ((c.c2 : ℚ) * ((((u + 1 : ℕ) : ℚ))⁻¹ * M2b ((N + ℓ : ℕ) : ℤ) u) +
        (c.c3 : ℚ) * ((((u + 1 : ℕ) : ℚ))⁻¹ * M3b ((N + ℓ : ℕ) : ℤ) u)) := by
  rw [Mq]
  refine sum_congr rfl fun u _ => ?_
  push_cast
  ring

/-- Assembling `N_{ℓ,k}(X₀)` from bounds on its pieces. -/
theorem V_Nl (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) {e : ℕ}
    (hF : V q e ((X0 : ℚ) - ((c.c2 : ℚ) * H 2 (N + ℓ) + (c.c3 : ℚ) * H 3 (N + ℓ))))
    (hM2 : ∀ u < k, V q e ((((u + 1 : ℕ) : ℚ))⁻¹ * M2b ((N + ℓ : ℕ) : ℤ) u))
    (hM3 : ∀ u < k, V q e ((((u + 1 : ℕ) : ℚ))⁻¹ * M3b ((N + ℓ : ℕ) : ℤ) u)) :
    V q e ((Nl c N ℓ k).eval (X0 : ℚ)) := by
  rw [Nl_eval_eq, Mq_eq_inv]
  refine V_add (V_int_mul _ hF) (V_sum _ _ fun u hu => V_int_mul _ ?_)
  simp at hu
  exact V_add (V_int_mul _ (hM2 u hu)) (V_int_mul _ (hM3 u hu))

theorem V_F (c : Coeffs) (n : ℕ) (X0 : ℤ) {L : ℕ} (h : n < q ^ (L + 1)) :
    V q (3 * L) ((X0 : ℚ) - ((c.c2 : ℚ) * H 2 n + (c.c3 : ℚ) * H 3 n)) := by
  refine V_sub (V_of_mem (intCast_mem _ _) _) (V_add (V_int_mul _ ?_) (V_int_mul _ (V_H 3 h)))
  exact V_mono (V_H 2 h) (by omega)

end pieces

/-! ## Lemma 2.2 for `N_{ℓ,k}` -/

section entries
variable {q : ℕ} [hq : Fact q.Prime]

/-- (i), (iii): every prime, `L = ⌊log_q K⌋`: `v_q ≥ -(3L + 1)`; if `q` is odd, `v_q ≥ -3L`. -/
theorem V_Nl_small (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) {K L d : ℕ} (hK : K < q ^ (L + 1))
    (hℓ : N + ℓ ≤ K) (hk : k ≤ K) (h2 : 1 < k → V q d ((1 : ℚ) / 2)) :
    V q (d + 3 * L) ((Nl c N ℓ k).eval (X0 : ℚ)) := by
  refine V_Nl c N ℓ k X0 (V_mono (V_F c _ X0 (L := L) (by omega)) (by omega)) (fun u hu => ?_)
    (fun u hu => ?_)
  · have := V_mul (V_inv_succ L (q := q) (i := u) (by omega)) (V_M2b ((N + ℓ : ℕ) : ℤ) (L := L)
      (r := u) (by omega))
    exact V_mono this (by omega)
  · have := V_mul (V_inv_succ L (q := q) (i := u) (by omega))
      (V_M3b ((N + ℓ : ℕ) : ℤ) (r := u) (L := L) (d := d) (fun hu0 => h2 (by omega)) (by omega))
    exact V_mono this (by omega)

/-- (ii), general part: `q` odd, `q² > K`: `v_q ≥ -3`. -/
theorem V_Nl_large (h2 : q ≠ 2) (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) {K : ℕ} (hK : K < q ^ 2)
    (hℓ : N + ℓ ≤ K) (hk : k ≤ K) : V q 3 ((Nl c N ℓ k).eval (X0 : ℚ)) := by
  have := V_Nl_small (q := q) (L := 1) (d := 0) c N ℓ k X0 hK hℓ hk
    (fun _ => V_half_odd h2 0)
  rwa [zero_add, mul_one] at this

/-- (ii), good rows: `q` odd, `q² > K`, `N + ℓ < q`: `v_q ≥ -c_q(k)`. -/
theorem V_Nl_good (h2 : q ≠ 2) (c : Coeffs) (N ℓ k : ℕ) (X0 : ℤ) {K : ℕ} (hK : K < q ^ 2)
    (hℓ : N + ℓ < q) (hℓK : N + ℓ ≤ K) (hk : k ≤ K) : V q (cq q k) ((Nl c N ℓ k).eval (X0 : ℚ)) := by
  have hF : V q 0 ((X0 : ℚ) - ((c.c2 : ℚ) * H 2 (N + ℓ) + (c.c3 : ℚ) * H 3 (N + ℓ))) := by
    have := V_F (q := q) (L := 0) c (N + ℓ) X0 (by rw [zero_add, pow_one]; exact hℓ)
    rwa [mul_zero] at this
  unfold cq
  split_ifs with hk1 hk2
  · -- `k < q`
    refine V_Nl c N ℓ k X0 hF (fun u hu => ?_) (fun u hu => ?_)
    · have := V_mul (V_inv_succ 0 (q := q) (i := u) (by rw [zero_add, pow_one]; omega))
        (V_M2b ((N + ℓ : ℕ) : ℤ) (L := 0) (r := u) (by rw [zero_add, pow_one]; omega))
      exact V_mono this (by norm_num)
    · have := V_mul (V_inv_succ 0 (q := q) (i := u) (by rw [zero_add, pow_one]; omega))
        (V_M3b ((N + ℓ : ℕ) : ℤ) (r := u) (L := 0) (d := 0) (fun _ => V_half_odd h2 0)
          (by rw [zero_add, pow_one]; omega))
      exact V_mono this (by norm_num)
  · -- `q ≤ k < 2q`
    have hq2 := two_mul_le_sq (q := q)
    refine V_Nl c N ℓ k X0 (V_mono hF (by omega)) (fun u hu => ?_) (fun u hu => ?_)
    · exact V_mono (V_mul (V_inv_succ 1 (q := q) (i := u) (by omega))
        (V_M2b ((N + ℓ : ℕ) : ℤ) (L := 1) (r := u) (by omega))) (by norm_num)
    · exact V_mono (V_mul (V_inv_succ 1 (q := q) (i := u) (by omega))
        (V_M3b_mid h2 ((N + ℓ : ℕ) : ℤ) (r := u) (by omega))) (by norm_num)
  · -- `k ≥ 2q`
    exact V_Nl_large h2 c N ℓ k X0 hK hℓK hk
end entries

/-! ## Lemma 2.3: scaling -/

section assembly

theorem cq_le (q k : ℕ) : cq q k ≤ 3 := by
  unfold cq
  split_ifs <;> omega

theorem card_bad (N m q : ℕ) : ((range m).filter (fun j => q ≤ N + j + 1)).card = nBad N m q := by
  have e : (range m).filter (fun j => q ≤ N + j + 1) = Ico (q - (N + 1)) m := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e, Nat.card_Ico, nBad]
  omega

variable {q : ℕ} [hq : Fact q.Prime]

theorem D_eval (c : Coeffs) (N m : ℕ) (x : ℚ) :
    (D c N m).eval x = ((Nmat c N m).map (eval x)).det := by
  rw [D, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]

theorem Nmat_eval (c : Coeffs) (N m : ℕ) (j k : Fin m) (X0 : ℤ) :
    (Nmat c N m j k).eval (X0 : ℚ) = ∑ ℓ ∈ range ((j : ℕ) + 1),
      ((-1) ^ ℓ * (((j : ℕ).choose ℓ : ℕ) : ℚ)) * (Nl c N (ℓ + 1) k).eval (X0 : ℚ) := by
  simp only [Nmat, Matrix.of_apply, eval_finsetSum, eval_mul, eval_C]

theorem V_Nmat (c : Coeffs) (N m : ℕ) (j k : Fin m) (X0 : ℤ) {e : ℕ}
    (h : ∀ ℓ < (j : ℕ) + 1, V q e ((Nl c N (ℓ + 1) k).eval (X0 : ℚ))) :
    V q e ((Nmat c N m j k).eval (X0 : ℚ)) := by
  rw [Nmat_eval]
  exact V_sum _ _ fun ℓ hℓ =>
    V_mem_mul (mul_mem (neg_one_pow_mem ℓ) (natCast_mem _ _)) (h ℓ (mem_range.mp hℓ))

/-- Scaling rows by `q^{a_j}` and columns by `q^{b_k}`. -/
theorem V_det (c : Coeffs) (N m : ℕ) (X0 : ℤ) (a b : Fin m → ℕ)
    (h : ∀ j k : Fin m, V q (a j + b k) ((Nmat c N m j k).eval (X0 : ℚ))) :
    V q (∑ j, a j + ∑ k, b k) ((D c N m).eval (X0 : ℚ)) := by
  unfold V
  rw [D_eval]
  exact det_scale_mem _ a b fun j k => h j k

/-- Lemma 2.3 for `max(2, √K) < q ≤ K`, one choice of `b`. -/
theorem V_large_b (c : Coeffs) (N m : ℕ) (X0 : ℤ) (h2 : q ≠ 2) (hqq : N + m < q ^ 2) {b : ℕ}
    (hb : b ≤ 3) :
    V q (b * nBad N m q + ∑ k ∈ range m, max (cq q k) (3 - b)) ((D c N m).eval (X0 : ℚ)) := by
  have hent : ∀ j k : Fin m, V q ((if q ≤ N + (j : ℕ) + 1 then b else 0) + max (cq q k) (3 - b))
      ((Nmat c N m j k).eval (X0 : ℚ)) := by
    intro j k
    have hj := j.2
    have hk := k.2
    refine V_Nmat c N m j k X0 fun ℓ hℓ => ?_
    split_ifs with hbad
    · have hv := V_Nl_large h2 c N (ℓ + 1) k X0 hqq (by omega) (by omega)
      have hm := le_max_right (cq q k) (3 - b)
      exact V_mono hv (by omega)
    · have hv := V_Nl_good h2 c N (ℓ + 1) k X0 hqq (by omega) (by omega) (by omega)
      have hm := le_max_left (cq q k) (3 - b)
      exact V_mono hv (by omega)
  have := V_det c N m X0 (fun j => if q ≤ N + (j : ℕ) + 1 then b else 0)
    (fun k => max (cq q k) (3 - b)) hent
  refine V_mono this (le_of_eq ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j => if q ≤ N + j + 1 then b else 0) m,
    Fin.sum_univ_eq_sum_range (fun k => max (cq q k) (3 - b)) m, Finset.sum_ite, sum_const_zero,
    add_zero, sum_const, smul_eq_mul, card_bad]
  ring

theorem V_large (c : Coeffs) (N m : ℕ) (X0 : ℤ) (h2 : q ≠ 2) (hqq : N + m < q ^ 2) :
    V q (eLarge N m q) ((D c N m).eval (X0 : ℚ)) := by
  have h0 := V_large_b c N m X0 h2 hqq (b := 0) (by norm_num)
  have h1 := V_large_b c N m X0 h2 hqq (b := 1) (by norm_num)
  have h3 := V_large_b c N m X0 h2 hqq (b := 3) le_rfl
  have e0 : 0 * nBad N m q + ∑ k ∈ range m, max (cq q k) (3 - 0) = 3 * m := by
    have : ∀ k ∈ range m, max (cq q k) (3 - 0) = 3 := fun k _ => by
      have := cq_le q k
      omega
    rw [zero_mul, zero_add, sum_congr rfl this, sum_const, card_range, smul_eq_mul, mul_comm]
  have e1 : 1 * nBad N m q + ∑ k ∈ range m, max (cq q k) (3 - 1) =
      nBad N m q + ∑ k ∈ range m, max (cq q k) 2 := by
    rw [one_mul]
  have e3 : 3 * nBad N m q + ∑ k ∈ range m, max (cq q k) (3 - 3) =
      3 * nBad N m q + ∑ k ∈ range m, cq q k := by
    congr 1
    exact sum_congr rfl fun k _ => by omega
  rcases (show eLarge N m q = 3 * m ∨
      eLarge N m q = nBad N m q + ∑ k ∈ range m, max (cq q k) 2 ∨
      eLarge N m q = 3 * nBad N m q + ∑ k ∈ range m, cq q k by unfold eLarge; omega)
    with h | h | h
  · rw [h]
    exact V_mono h0 e0.le
  · rw [h]
    exact V_mono h1 e1.le
  · rw [h]
    exact V_mono h3 e3.le

/-- **Lemmas 2.2–2.3.** -/
theorem dbval_holds (c : Coeffs) (N m : ℕ) : DBval c N m := by
  intro q hq X0
  show V q (Eexp N m q) ((D c N m).eval (X0 : ℚ))
  unfold Eexp
  split_ifs with h1 h2
  · -- `q > K`: no scaling
    have hent : ∀ j k : Fin m, V q (0 + 0) ((Nmat c N m j k).eval (X0 : ℚ)) := by
      intro j k
      have hj := j.2
      have hk := k.2
      refine V_Nmat c N m j k X0 fun ℓ hℓ => ?_
      have := V_Nl_small c N (ℓ + 1) k X0 (K := N + m) (L := 0) (d := 0)
        (by rw [zero_add, pow_one]; exact h1) (by omega) (by omega)
        (fun hk1 => V_half_odd (by omega) 0)
      exact V_mono this (by norm_num)
    exact V_mono (V_det c N m X0 (fun _ => 0) (fun _ => 0) hent) (by simp)
  · -- `q ≤ max(2, √K)`: scale every column by `q^{3L+1}`
    have hent : ∀ j k : Fin m, V q (0 + (3 * Nat.log q (N + m) + 1))
        ((Nmat c N m j k).eval (X0 : ℚ)) := by
      intro j k
      have hj := j.2
      have hk := k.2
      refine V_Nmat c N m j k X0 fun ℓ hℓ => ?_
      have := V_Nl_small c N (ℓ + 1) k X0 (K := N + m) (L := Nat.log q (N + m)) (d := 1)
        (Nat.lt_pow_succ_log_self hq.out.one_lt _) (by omega) (by omega) (fun _ => V_half_one)
      exact V_mono this (by omega)
    refine V_mono (V_det c N m X0 (fun _ => 0) (fun _ => 3 * Nat.log q (N + m) + 1) hent) ?_
    simp [eSmall]
  · -- `max(2, √K) < q ≤ K`
    simp only [not_or, not_le] at h2
    exact V_large c N m X0 h2.2 (by rw [pow_two]; exact h2.1)

end assembly

/-- **(A) modulo the prime-sum estimate**: `DenomBound` follows from `DBsize`. -/
theorem denomBound_of_size (c : Coeffs) (hs : DBsize) : DenomBound c :=
  denomBound_of c (fun p _ => dbval_holds c p (8 * p)) hs
end Zeta3
