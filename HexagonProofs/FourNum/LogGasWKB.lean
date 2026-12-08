module

public import Mathlib
public import HexagonProofs.FourNum.LogGasSeries

@[expose] public section

/-!
# Log-gas reduction, part 2: W–K–B operator factorisation, Hilbert's inequality, Cauchy–Binet

Lemma 4.1 of the paper at `α = 2`:
* Lagrange partial-fraction identities for `w₀(K, i, t) = t^i / D_K(t)`, `w₁ = -w₀'`, and the
  discrete Hilbert sum `∑_{n ≠ r} w₀(K, i, n) / (r - n)` (proved by elementary real partial
  fractions, without complex contour integration).
* Finite-truncation matrices `Wmat m K N`, `Kmat c₁ c₂ c₃ N`, `Bmat m N` with
  `Wmat * Kmat * Bmat → Hmat` entrywise as `N → ∞`.
* Schur's trigonometric proof of the discrete Hilbert inequality `‖H_disc‖ ≤ π`.
* Finite Gram/spectral determinant bound and Cauchy–Binet (`det(A Aᵀ) = (1/m!) ∑_f det(A_f)²`),
  yielding the uniform supremum bound `abs_det_Hmat_le` over injective `f : Fin m → ℕ × Bool`.
-/

open Polynomial Finset Filter Topology Matrix

namespace FourNum.LogGas

/-! ## 1. `w₀`, `w₁`, and the three rational/partial-fraction identities -/

/-- `w₀(K, i, t) = t^i / D_K(t)`. -/
noncomputable def w0 (K i : ℕ) (t : ℝ) : ℝ := t ^ i / Dpoly K t

/-- `w₁(K, i, t) = -d/dt (t^i / D_K(t))`. -/
noncomputable def w1 (K i : ℕ) (t : ℝ) : ℝ :=
  (t ^ i * ∑ ℓ ∈ Ico 1 (K + 1), (t + (ℓ : ℝ))⁻¹ - (i : ℝ) * t ^ (i - 1)) / Dpoly K t

theorem hasDerivAt_Dpoly (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Dpoly K) (Dpoly K t * ∑ ℓ ∈ Ico 1 (K + 1), (t + (ℓ : ℝ))⁻¹) t := by
  induction K with
  | zero =>
    have h0 : Dpoly 0 = fun _ => (1 : ℝ) := by funext x; simp [Dpoly]
    rw [h0]
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ K ih =>
    have h1 : Dpoly (K + 1) = fun x => Dpoly K x * (x + ((K + 1 : ℕ) : ℝ)) := by
      funext x; unfold Dpoly
      rw [Finset.prod_Ico_succ_top (by omega)]
    rw [h1]
    have hd : HasDerivAt (fun x : ℝ => Dpoly K x * (x + ((K + 1 : ℕ) : ℝ)))
        ((Dpoly K t * ∑ ℓ ∈ Ico 1 (K + 1), (t + (ℓ : ℝ))⁻¹) * (t + ((K + 1 : ℕ) : ℝ)) +
          Dpoly K t * 1) t :=
      ih.mul ((hasDerivAt_id t).add_const ((K + 1 : ℕ) : ℝ))
    convert hd using 1
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hpos : t + ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]

theorem hasDerivAt_w0 (K i : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (w0 K i) (-w1 K i t) t := by
  have hnum : HasDerivAt (fun x : ℝ => x ^ i) ((i : ℝ) * t ^ (i - 1)) t := by
    cases i with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ i' => simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (i' + 1) t
  have hden := hasDerivAt_Dpoly K ht
  have hDne : Dpoly K t ≠ 0 := (Dpoly_pos ht.le).ne'
  have hq := hnum.div hden hDne
  have heq : w0 K i = fun x => x ^ i / Dpoly K x := rfl
  rw [heq]
  convert hq using 1
  unfold w1
  field_simp [hDne]
  ring

theorem prod_Ico_sub_eq_DpolyDeriv {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    ∏ r ∈ (Ico 1 (K + 1)).erase m, (-(m : ℝ) + (r : ℝ)) = DpolyDeriv K m := by
  have hsplit : (Ico 1 (K + 1)).erase m = Ico 1 m ∪ Ico (m + 1) (K + 1) := by
    ext r; simp only [mem_erase, mem_Ico, mem_union]; omega
  have hdisj : Disjoint (Ico 1 m) (Ico (m + 1) (K + 1)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    rw [mem_Ico] at hr1 hr2; omega
  rw [hsplit, prod_union hdisj]
  have hL : ∏ r ∈ Ico 1 m, (-(m : ℝ) + (r : ℝ)) =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
    have h1 : ∏ r ∈ Ico 1 m, (-(m : ℝ) + (r : ℝ)) =
        ∏ r ∈ Ico 1 m, (-1 : ℝ) * ((m - r : ℕ) : ℝ) := by
      refine prod_congr rfl fun r hr => ?_
      rw [mem_Ico] at hr
      rw [Nat.cast_sub (by omega)]; ring
    rw [h1, prod_mul_distrib, prod_const, Nat.card_Ico]
    congr 1
    have h2 : ∏ r ∈ Ico 1 m, ((m - r : ℕ) : ℝ) = ∏ u ∈ range (m - 1), ((u + 1 : ℕ) : ℝ) := by
      refine prod_bij (fun r _ => m - r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr; rw [mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Ico] at hr₁ hr₂; omega
      · intro u hu; rw [mem_range] at hu; exact ⟨m - 1 - u, mem_Ico.mpr (by omega), by omega⟩
      · intro r hr; rw [mem_Ico] at hr; congr 1; omega
    rw [h2]
    clear h1 h2
    induction (m - 1) with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hR : ∏ r ∈ Ico (m + 1) (K + 1), (-(m : ℝ) + (r : ℝ)) = ((K - m).factorial : ℝ) := by
    have h2 : ∏ r ∈ Ico (m + 1) (K + 1), (-(m : ℝ) + (r : ℝ)) =
        ∏ u ∈ range (K - m), ((u + 1 : ℕ) : ℝ) := by
      refine prod_bij (fun r _ => r - m - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr; rw [mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Ico] at hr₁ hr₂; omega
      · intro u hu; rw [mem_range] at hu; exact ⟨u + m + 1, mem_Ico.mpr (by omega), by omega⟩
      · intro r hr; rw [mem_Ico] at hr
        have : ((r - m - 1 + 1 : ℕ) : ℝ) = (r : ℝ) - (m : ℝ) := by
          have e : r - m - 1 + 1 = r - m := by omega
          rw [e, Nat.cast_sub (by omega)]
        rw [this]; ring
    rw [h2]
    clear h2
    induction (K - m) with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [hL, hR, DpolyDeriv]

/-- Lagrange interpolation at `-1, …, -K`:
`∑_{ℓ=1}^K ((-ℓ)^i / D_K'(-ℓ)) / (t + ℓ) = t^i / D_K(t)` for `i < K`, `t > 0`. -/
theorem sum_lagrange_inv {K i : ℕ} (hi : i < K) {t : ℝ} (ht : 0 < t) :
    ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (t + (ℓ : ℝ)) = w0 K i t := by
  set P : ℝ[X] := ∑ ℓ ∈ Ico 1 (K + 1),
      C ((-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ) *
        ∏ r ∈ (Ico 1 (K + 1)).erase ℓ, (X + C (r : ℝ)) with hP
  have hdegP : P.natDegree < K := by
    rw [hP]
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun ℓ hℓ => ?_⟩
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    have hmon : ∀ r ∈ (Ico 1 (K + 1)).erase ℓ, (X + C (r : ℝ)).Monic :=
      fun r _ => monic_X_add_C _
    rw [natDegree_prod_of_monic _ _ hmon]
    simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hℓ, Nat.card_Ico]
    omega
  have hQdeg : (P - X ^ i).natDegree < K := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt hdegP ?_)
    rw [natDegree_X_pow]; exact hi
  have hQeval : ∀ m ∈ Ico 1 (K + 1), (P - X ^ i).eval (-(m : ℝ)) = 0 := by
    intro m hm
    rw [eval_sub, eval_pow, eval_X, hP, eval_finsetSum]
    have hterm : ∀ ℓ ∈ Ico 1 (K + 1),
        (C ((-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ) *
          ∏ r ∈ (Ico 1 (K + 1)).erase ℓ, (X + C (r : ℝ))).eval (-(m : ℝ)) =
        if ℓ = m then (-(m : ℝ)) ^ i else 0 := by
      intro ℓ hℓ
      simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
      by_cases hlm : ℓ = m
      · subst hlm
        simp only [↓reduceIte]
        rw [prod_Ico_sub_eq_DpolyDeriv (mem_Ico.mp hℓ).1 (by have := (mem_Ico.mp hℓ).2; omega),
          div_mul_cancel₀ _ (DpolyDeriv_ne_zero K ℓ)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlm)]
        have hmem : m ∈ (Ico 1 (K + 1)).erase ℓ := mem_erase.mpr ⟨Ne.symm hlm, hm⟩
        rw [prod_eq_zero hmem (by ring), mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq' (Ico 1 (K + 1)) m]
    simp [hm]
  have hPeq : P = X ^ i := by
    by_contra hne
    have hQne : P - X ^ i ≠ 0 := sub_ne_zero.mpr hne
    set S : Finset ℝ := (Ico 1 (K + 1)).image (fun m : ℕ => -(m : ℝ))
    have hScard : S.card = K := by
      rw [card_image_of_injective _ (fun a b h => Nat.cast_injective (neg_inj.mp h)), Nat.card_Ico]
      omega
    have hsub : S.val ⊆ (P - X ^ i).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      exact (mem_roots hQne).mpr (hQeval m hm)
    have hle : S.card ≤ (P - X ^ i).roots.card := by
      have hnd : S.val.Nodup := S.nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
    have hbound := card_roots' (P - X ^ i)
    omega
  have hev := congrArg (fun Q : ℝ[X] => Q.eval t) hPeq
  simp only [eval_pow, eval_X] at hev
  unfold w0
  rw [← hev, hP, eval_finsetSum, sum_div]
  refine sum_congr rfl fun ℓ hℓ => ?_
  simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
  have hpos : t + (ℓ : ℝ) ≠ 0 := by have := (mem_Ico.mp hℓ).1; positivity
  rw [Dpoly, ← Finset.mul_prod_erase (Ico 1 (K + 1)) (fun r => t + (r : ℝ)) hℓ]
  have hprod_ne : ∏ r ∈ (Ico 1 (K + 1)).erase ℓ, (t + (r : ℝ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun r hr => ?_
    have := (mem_Ico.mp (mem_of_mem_erase hr)).1
    positivity
  field_simp [hpos, hprod_ne]

/-- Differentiating `sum_lagrange_inv`:
`∑_{ℓ=1}^K ((-ℓ)^i / D_K'(-ℓ)) / (t + ℓ)² = w₁(K, i, t)` for `i < K`, `t > 0`. -/
theorem sum_lagrange_inv_sq {K i : ℕ} (hi : i < K) {t : ℝ} (ht : 0 < t) :
    ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (t + (ℓ : ℝ)) ^ 2 = w1 K i t := by
  have hdL : HasDerivAt (fun x : ℝ => ∑ ℓ ∈ Ico 1 (K + 1),
      (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (x + (ℓ : ℝ)))
      (∑ ℓ ∈ Ico 1 (K + 1), -((-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (t + (ℓ : ℝ)) ^ 2)) t := by
    refine HasDerivAt.fun_sum fun ℓ hℓ => ?_
    have hpos : t + (ℓ : ℝ) ≠ 0 := by have := (mem_Ico.mp hℓ).1; positivity
    have hinv := ((hasDerivAt_id t).add_const (ℓ : ℝ)).inv hpos
    have hm := hinv.const_mul ((-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ)
    have hfun : (fun x : ℝ => (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (x + (ℓ : ℝ))) =
        fun x => (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ * (id x + (ℓ : ℝ))⁻¹ := by
      funext x; rw [div_eq_mul_inv]; rfl
    rw [hfun]
    convert hm using 1
    simp only [id]
    ring
  have hdR : HasDerivAt (w0 K i) (-w1 K i t) t := hasDerivAt_w0 K i ht
  have heq : (fun x : ℝ => ∑ ℓ ∈ Ico 1 (K + 1),
      (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (x + (ℓ : ℝ))) =ᶠ[𝓝 t] w0 K i := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact sum_lagrange_inv hi hx
  have hderiv := (hdL.congr_of_eventuallyEq heq.symm).unique hdR
  rw [sum_neg_distrib] at hderiv
  linarith

theorem w0_le_inv_sq {K i : ℕ} (hiK : i + 2 ≤ K) (n : ℕ) :
    w0 K i ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  unfold w0 Dpoly
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hDge : ((n + 1 : ℕ) : ℝ) ^ K ≤ ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ K = ∏ _ℓ ∈ Ico 1 (K + 1), ((n + 1 : ℕ) : ℝ) := by
          rw [prod_const, Nat.card_Ico]; simp
      _ ≤ ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := by
          gcongr with ℓ _
          linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hDpos : 0 < ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) :=
    prod_pos fun ℓ _ => by positivity
  rw [div_le_div_iff₀ hDpos (by positivity)]
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (i + 2) ≤ ((n + 1 : ℕ) : ℝ) ^ K :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) hiK
  calc ((n + 1 : ℕ) : ℝ) ^ i * ((n + 1 : ℕ) : ℝ) ^ 2
      = ((n + 1 : ℕ) : ℝ) ^ (i + 2) := (pow_add _ _ _).symm
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ K := hpow
    _ ≤ ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := hDge
    _ = 1 * ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := (one_mul _).symm

theorem w0_nonneg (K i : ℕ) (n : ℕ) : 0 ≤ w0 K i ((n + 1 : ℕ) : ℝ) :=
  div_nonneg (by positivity) (Dpoly_pos (by positivity)).le

theorem summable_w0 {K i : ℕ} (hiK : i + 2 ≤ K) :
    Summable fun n : ℕ => w0 K i ((n + 1 : ℕ) : ℝ) := by
  refine Summable.of_nonneg_of_le (w0_nonneg K i) (w0_le_inv_sq hiK) ?_
  simpa [Nat.cast_add, Nat.cast_one] using summable_inv_sq_succ

theorem summable_w0_div_sub {K i : ℕ} (hiK : i + 2 ≤ K) (r : ℕ) :
    Summable fun n : ℕ =>
      if n = r then (0 : ℝ) else w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) := by
  refine Summable.of_norm_bounded (summable_w0 hiK) fun n => ?_
  by_cases hnr : n = r
  · subst hnr; simp only [↓reduceIte, norm_zero]; exact w0_nonneg K i n
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hnr), Real.norm_eq_abs, abs_div,
      abs_of_nonneg (w0_nonneg K i n)]
    have hge1 : (1 : ℝ) ≤ |(r : ℝ) - (n : ℝ)| := by
      have hne : (r : ℤ) - (n : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |(r : ℤ) - (n : ℤ)| := Int.one_le_abs hne
      exact_mod_cast h1
    exact div_le_self (w0_nonneg K i n) hge1

theorem sum_range_inv_add (ℓ R : ℕ) :
    ∑ n ∈ range R, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) =
      (harmonic (R + ℓ) : ℝ) - (harmonic ℓ : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih, show R + 1 + ℓ = (R + ℓ) + 1 by omega, harmonic_succ]
    push_cast; ring

theorem sum_range_inv_sub_eq {r R : ℕ} (hrR : r < R) :
    ∑ n ∈ (range R).erase r, (1 : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) =
      (harmonic r : ℝ) - (harmonic (R - 1 - r) : ℝ) := by
  have hsplit : (range R).erase r = range r ∪ Ico (r + 1) R := by
    ext n; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range r) (Ico (r + 1) R) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [hsplit, sum_union hdisj]
  have hL : ∑ n ∈ range r, (1 : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) = (harmonic r : ℝ) := by
    have h1 : ∑ n ∈ range r, (1 : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) =
        ∑ u ∈ range r, (1 : ℝ) / ((u + 1 : ℕ) : ℝ) := by
      refine sum_bij (fun n _ => r - 1 - n) ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_range] at hn ⊢; omega
      · intro n₁ h₁ n₂ h₂ h; rw [mem_range] at h₁ h₂; omega
      · intro u hu; rw [mem_range] at hu; exact ⟨r - 1 - u, mem_range.mpr (by omega), by omega⟩
      · intro n hn; rw [mem_range] at hn
        congr 1; have : (r - 1 - n + 1 : ℕ) = r - n := by omega
        rw [this, Nat.cast_sub (by omega)]
    rw [h1]
    have := sum_range_inv_add 0 r
    simpa [harmonic_zero] using this
  have hR : ∑ n ∈ Ico (r + 1) R, (1 : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) =
      -(harmonic (R - 1 - r) : ℝ) := by
    have h1 : ∑ n ∈ Ico (r + 1) R, (1 : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) =
        -∑ u ∈ range (R - 1 - r), (1 : ℝ) / ((u + 1 : ℕ) : ℝ) := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun n _ => n - r - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_Ico] at hn; rw [mem_range]; omega
      · intro n₁ h₁ n₂ h₂ h; rw [mem_Ico] at h₁ h₂; omega
      · intro u hu; rw [mem_range] at hu; exact ⟨u + r + 1, mem_Ico.mpr (by omega), by omega⟩
      · intro n hn; rw [mem_Ico] at hn
        have : ((n - r - 1 + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
          have e : n - r - 1 + 1 = n - r := by omega
          rw [e, Nat.cast_sub (by omega)]
        rw [this, ← div_neg]; congr 1; ring
    rw [h1]
    have := sum_range_inv_add 0 (R - 1 - r)
    simpa [harmonic_zero] using this
  rw [hL, hR]; ring

theorem tendsto_harmonic_diff (ℓ r : ℕ) :
    Tendsto (fun R : ℕ => (harmonic (R + ℓ) : ℝ) - (harmonic (R - 1 - r) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℕ => ((ℓ + r + 1 : ℕ) : ℝ) / ((R - r : ℕ) : ℝ))
      atTop (𝓝 0) by
    have h1 : Tendsto (fun n : ℕ => ((ℓ + r + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact h1.comp (tendsto_sub_atTop_nat r))
  filter_upwards [eventually_ge_atTop (r + 2)] with R hR
  have h1 := sum_range_inv_add (R - 1 - r) (ℓ + r + 1)
  have heq : ℓ + r + 1 + (R - 1 - r) = R + ℓ := by omega
  rw [heq] at h1
  rw [← h1, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun n _ => by positivity)]
  calc ∑ n ∈ range (ℓ + r + 1), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + ((R - 1 - r : ℕ) : ℝ))
      ≤ ∑ _n ∈ range (ℓ + r + 1), (1 : ℝ) / ((R - r : ℕ) : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have hpos : (0 : ℝ) < ((R - r : ℕ) : ℝ) := by
          have : 0 < R - r := by omega
          positivity
        gcongr
        exact_mod_cast (show R - r ≤ (n + 1) + (R - 1 - r) by omega)
    _ = ((ℓ + r + 1 : ℕ) : ℝ) / ((R - r : ℕ) : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Elementary real proof of the discrete Hilbert / harmonic-sum identity:
`∑_{n ≠ r} w₀(K, i, n+1) / (r - n) = H_r w₀(K, i, r+1) - ∑_ℓ ((-ℓ)^i/D_K'(-ℓ)) H_ℓ/(r+1+ℓ) - w₁(K, i, r+1)`. -/
theorem hasSum_w0_div_sub {K i : ℕ} (hiK : i + 2 ≤ K) (r : ℕ) :
    HasSum (fun n : ℕ =>
        if n = r then (0 : ℝ) else w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)))
      ((harmonic r : ℝ) * w0 K i ((r + 1 : ℕ) : ℝ) -
        ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ * (harmonic ℓ : ℝ) /
          (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) -
        w1 K i ((r + 1 : ℕ) : ℝ)) := by
  have hs := summable_w0_div_sub hiK r
  have ht1 := hs.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun R : ℕ => ∑ n ∈ range R,
      if n = r then (0 : ℝ) else w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)))
      atTop (𝓝 ((harmonic r : ℝ) * w0 K i ((r + 1 : ℕ) : ℝ) -
        ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ * (harmonic ℓ : ℝ) /
          (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) -
        w1 K i ((r + 1 : ℕ) : ℝ))) := by
    have hlim : Tendsto (fun R : ℕ =>
        ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) *
          ((harmonic r : ℝ) - (harmonic ℓ : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) +
            ((harmonic (R + ℓ) : ℝ) - (harmonic (R - 1 - r) : ℝ)))) atTop
        (𝓝 (∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) *
          ((harmonic r : ℝ) - (harmonic ℓ : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) + 0))) :=
      tendsto_finsetSum _ fun ℓ _ =>
        tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_harmonic_diff ℓ r))
    have hval : ∑ ℓ ∈ Ico 1 (K + 1),
          (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) *
            ((harmonic r : ℝ) - (harmonic ℓ : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) + 0) =
        (harmonic r : ℝ) * w0 K i ((r + 1 : ℕ) : ℝ) -
          ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ * (harmonic ℓ : ℝ) /
            (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) -
          w1 K i ((r + 1 : ℕ) : ℝ) := by
      rw [← sum_lagrange_inv (by omega : i < K) (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)),
        ← sum_lagrange_inv_sq (by omega : i < K) (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)),
        mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun ℓ _ => ?_
      have hpos : ((r + 1 : ℕ) : ℝ) + (ℓ : ℝ) ≠ 0 := by positivity
      field_simp [hpos, DpolyDeriv_ne_zero K ℓ]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop r] with R hR
    have hsub : ∑ n ∈ range R,
        (if n = r then (0 : ℝ) else w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ))) =
        ∑ n ∈ (range R).erase r, w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (mem_range.mpr hR)]
      simp only [↓reduceIte, zero_add]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_right_iff.mpr (fun h => absurd h (mem_erase.mp hn).1)]
    rw [hsub]
    have hlag : ∀ n ∈ (range R).erase r,
        w0 K i ((n + 1 : ℕ) : ℝ) / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) =
        ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ i / DpolyDeriv K ℓ / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) *
          (1 / (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) + 1 / (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ))) := by
      intro n hn
      rw [← sum_lagrange_inv (by omega : i < K) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
        sum_div]
      refine sum_congr rfl fun ℓ _ => ?_
      have hne1 : ((r : ℕ) : ℝ) - ((n : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm (mem_erase.mp hn).1))
      have hne2 : ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ) ≠ 0 := by positivity
      have hne3 : ((r + 1 : ℕ) : ℝ) + (ℓ : ℝ) ≠ 0 := by positivity
      have hsum : (((r : ℕ) : ℝ) - ((n : ℕ) : ℝ)) + (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) =
          ((r + 1 : ℕ) : ℝ) + (ℓ : ℝ) := by push_cast; ring
      field_simp [hne1, hne2, hne3, DpolyDeriv_ne_zero K ℓ]
      linear_combination -(-(ℓ : ℝ)) ^ i * hsum
    rw [sum_congr rfl hlag, sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← mul_sum, sum_add_distrib, sum_range_inv_sub_eq hR]
    have h1 : ∑ n ∈ (range R).erase r, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) =
        (harmonic (R + ℓ) : ℝ) - (harmonic ℓ : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := by
      have := Finset.add_sum_erase (range R) (fun n => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)))
        (mem_range.mpr hR)
      rw [sum_range_inv_add] at this
      linarith
    rw [h1]
    ring
  have heq := tendsto_nhds_unique ht1 ht2
  rw [← heq]
  exact hs.hasSum

/-! ## 2. Finite-truncation matrices `Wmat`, `Kmat`, `Bmat` and convergence to `Hmat` -/

/-- Truncated `W_K` matrix of size `m × (N + N)`. -/
noncomputable def Wmat (m K N : ℕ) : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun i col => match col with
    | Sum.inl n => w0 K (i : ℕ) (((n : ℕ) + 1 : ℕ) : ℝ)
    | Sum.inr n => w1 K (i : ℕ) (((n : ℕ) + 1 : ℕ) : ℝ)

/-- Truncated `B(2)` matrix of size `(N + N) × m`. -/
noncomputable def Bmat (m N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ :=
  Matrix.of fun row k => match row with
    | Sum.inl r => (2 : ℝ)⁻¹ ^ ((r : ℕ) + 1) * (binomP (k : ℕ) : ℝ[X]).eval (((r : ℕ) + 1 : ℕ) : ℝ)
    | Sum.inr r => (2 : ℝ)⁻¹ ^ ((r : ℕ) + 1) *
        (Polynomial.derivative (binomP (k : ℕ) : ℝ[X])).eval (((r : ℕ) + 1 : ℕ) : ℝ)

/-- Truncated `K_op` matrix of size `(N + N) × (N + N)`. -/
noncomputable def Kmat (c₁ c₂ c₃ : ℤ) (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun row col => match row, col with
    | Sum.inl n, Sum.inl r =>
      if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
      else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))
    | Sum.inl n, Sum.inr r => if n = r then -(c₂ : ℝ) else 0
    | Sum.inr n, Sum.inl r => if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0
    | Sum.inr _, Sum.inr _ => 0

/-- Helper: double partial sums `∑_{n<N} ∑_{r<N} a_n b_r c_{n,r}` converge to `∑' r, b_r * ∑' n, a_n c_{n,r}`
when `|c_{n,r}| ≤ 1` and `∑ |a_n| < ∞`, `∑ |b_r| < ∞`. -/
theorem tendsto_double_sum_bounded {a b : ℕ → ℝ} {c : ℕ → ℕ → ℝ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun r => ‖b r‖)
    (hc : ∀ n r, |c n r| ≤ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ∑ r ∈ range N, a n * c n r * b r) atTop
      (𝓝 (∑' r : ℕ, b r * ∑' n : ℕ, a n * c n r)) := by
  have hinner : ∀ r, Summable fun n => a n * c n r := fun r =>
    Summable.of_norm_bounded ha fun n => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc n r)
  have houter : Summable fun r => b r * ∑' n : ℕ, a n * c n r := by
    refine Summable.of_norm_bounded (hb.mul_left (∑' n, ‖a n‖)) fun r => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hts : |∑' n, a n * c n r| ≤ ∑' n, ‖a n‖ := by
      have h1 : ‖∑' n, a n * c n r‖ ≤ ∑' n, ‖a n * c n r‖ :=
        norm_tsum_le_tsum_norm (Summable.of_norm_bounded ha fun n => by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hc n r))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (Summable.tsum_le_tsum (fun n => ?_) ?_ ha)
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hc n r)
      · exact Summable.of_norm_bounded ha fun n => by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hc n r)
    calc |b r| * |∑' n, a n * c n r| ≤ |b r| * ∑' n, ‖a n‖ :=
          mul_le_mul_of_nonneg_left hts (abs_nonneg _)
      _ = (∑' n, ‖a n‖) * ‖b r‖ := by rw [Real.norm_eq_abs]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set SA := ∑' n, ‖a n‖
  set SB := ∑' r, ‖b r‖
  have hB : Tendsto (fun N => SB - ∑ r ∈ range N, ‖b r‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := SB)).sub hb.hasSum.tendsto_sum_nat
    simpa [SB] using this
  have hA' : Tendsto (fun N => SA - ∑ n ∈ range N, ‖a n‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := SA)).sub ha.hasSum.tendsto_sum_nat
    simpa [SA] using this
  have hSA : 0 ≤ SA := tsum_nonneg fun n => norm_nonneg _
  have hSB : 0 ≤ SB := tsum_nonneg fun r => norm_nonneg _
  have hcomb : Tendsto (fun N => SB * (SA - ∑ n ∈ range N, ‖a n‖) +
      SA * (SB - ∑ r ∈ range N, ‖b r‖)) atTop (𝓝 0) := by
    simpa using (hA'.const_mul SB).add (hB.const_mul SA)
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hcomb) ε hε
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hswap : ∑ n ∈ range N, ∑ r ∈ range N, a n * c n r * b r =
      ∑ r ∈ range N, b r * ∑ n ∈ range N, a n * c n r := by
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  rw [hswap]
  have hsplit_out := houter.sum_add_tsum_nat_add N
  have hdiff : (∑ r ∈ range N, b r * ∑ n ∈ range N, a n * c n r) -
      (∑' r, b r * ∑' n, a n * c n r) =
      -(∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r) -
      (∑' r, b (r + N) * ∑' n, a n * c n (r + N)) := by
    rw [← hsplit_out]
    have h1 : ∀ r ∈ range N,
        b r * ∑ n ∈ range N, a n * c n r - b r * ∑' n, a n * c n r =
          -(b r * ∑' n, a (n + N) * c (n + N) r) := by
      intro r _
      have := (hinner r).sum_add_tsum_nat_add N
      linear_combination b r * this
    have h2 : (∑ r ∈ range N, b r * ∑ n ∈ range N, a n * c n r) -
        ∑ r ∈ range N, b r * ∑' n, a n * c n r =
        -∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r := by
      rw [← sum_sub_distrib, sum_congr rfl h1, sum_neg_distrib]
    linarith
  rw [hdiff]
  have hbd1 : |∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r| ≤
      SB * (SA - ∑ n ∈ range N, ‖a n‖) := by
    have htail_a : ∑' n, ‖a (n + N)‖ = SA - ∑ n ∈ range N, ‖a n‖ := by
      have := ha.sum_add_tsum_nat_add N; linarith
    calc |∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r|
        ≤ ∑ r ∈ range N, |b r * ∑' n, a (n + N) * c (n + N) r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range N, ‖b r‖ * (SA - ∑ n ∈ range N, ‖a n‖) := by
          refine sum_le_sum fun r _ => ?_
          rw [abs_mul, ← Real.norm_eq_abs (b r)]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← htail_a]
          have hsn : Summable fun n => ‖a (n + N)‖ := (summable_nat_add_iff N).mpr ha
          have hsn' : Summable fun n => ‖a (n + N) * c (n + N) r‖ :=
            Summable.of_norm_bounded hsn fun n => by
              rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (hc (n + N) r)
          have hle := norm_tsum_le_tsum_norm hsn'
          rw [Real.norm_eq_abs] at hle
          refine hle.trans (Summable.tsum_le_tsum (fun n => ?_) hsn' hsn)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hc (n + N) r)
      _ = (∑ r ∈ range N, ‖b r‖) * (SA - ∑ n ∈ range N, ‖a n‖) := (sum_mul _ _ _).symm
      _ ≤ SB * (SA - ∑ n ∈ range N, ‖a n‖) := by
          have hle1 : ∑ r ∈ range N, ‖b r‖ ≤ SB :=
            hb.sum_le_tsum (range N) fun r _ => norm_nonneg _
          have hnn : 0 ≤ SA - ∑ n ∈ range N, ‖a n‖ := by
            linarith [ha.sum_le_tsum (range N) fun n _ => norm_nonneg _]
          exact mul_le_mul_of_nonneg_right hle1 hnn
  have hbd2 : |∑' r, b (r + N) * ∑' n, a n * c n (r + N)| ≤
      SA * (SB - ∑ r ∈ range N, ‖b r‖) := by
    have htail_b : ∑' r, ‖b (r + N)‖ = SB - ∑ r ∈ range N, ‖b r‖ := by
      have := hb.sum_add_tsum_nat_add N; linarith
    have hsb : Summable fun r => ‖b (r + N)‖ := (summable_nat_add_iff N).mpr hb
    have hsb' : Summable fun r => ‖b (r + N) * ∑' n, a n * c n (r + N)‖ := by
      refine Summable.of_norm_bounded (hsb.mul_left SA) fun r => ?_
      rw [norm_norm, Real.norm_eq_abs, abs_mul]
      have hsn' : Summable fun n => ‖a n * c n (r + N)‖ :=
        Summable.of_norm_bounded ha fun n => by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hc n (r + N))
      have hts : |∑' n, a n * c n (r + N)| ≤ SA := by
        have h1 := norm_tsum_le_tsum_norm hsn'
        rw [Real.norm_eq_abs] at h1
        refine h1.trans (Summable.tsum_le_tsum (fun n => ?_) hsn' ha)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hc n (r + N))
      calc |b (r + N)| * |∑' n, a n * c n (r + N)| ≤ |b (r + N)| * SA :=
            mul_le_mul_of_nonneg_left hts (abs_nonneg _)
        _ = SA * ‖b (r + N)‖ := by rw [Real.norm_eq_abs]; ring
    have hle := norm_tsum_le_tsum_norm hsb'
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [← htail_b, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun r => ?_) hsb' (hsb.mul_left SA)
    rw [Real.norm_eq_abs, abs_mul]
    have hsn' : Summable fun n => ‖a n * c n (r + N)‖ :=
      Summable.of_norm_bounded ha fun n => by
        rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hc n (r + N))
    have hts : |∑' n, a n * c n (r + N)| ≤ SA := by
      have h1 := norm_tsum_le_tsum_norm hsn'
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (Summable.tsum_le_tsum (fun n => ?_) hsn' ha)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc n (r + N))
    calc |b (r + N)| * |∑' n, a n * c n (r + N)| ≤ |b (r + N)| * SA :=
          mul_le_mul_of_nonneg_left hts (abs_nonneg _)
      _ = SA * ‖b (r + N)‖ := by rw [Real.norm_eq_abs]; ring
  have hlt := hN0 N hN
  rw [Real.dist_eq, sub_zero] at hlt
  have htri : |-(∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r) -
      (∑' r, b (r + N) * ∑' n, a n * c n (r + N))| ≤
      |∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r| +
      |∑' r, b (r + N) * ∑' n, a n * c n (r + N)| := by
    calc |-(∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r) -
            (∑' r, b (r + N) * ∑' n, a n * c n (r + N))|
        ≤ |-(∑ r ∈ range N, b r * ∑' n, a (n + N) * c (n + N) r)| +
            |∑' r, b (r + N) * ∑' n, a n * c n (r + N)| := abs_sub _ _
      _ = _ := by rw [abs_neg]
  have hnn : 0 ≤ SB * (SA - ∑ n ∈ range N, ‖a n‖) + SA * (SB - ∑ r ∈ range N, ‖b r‖) := by
    have h1 : 0 ≤ SA - ∑ n ∈ range N, ‖a n‖ := by
      linarith [ha.sum_le_tsum (range N) fun n _ => norm_nonneg _]
    have h2 : 0 ≤ SB - ∑ r ∈ range N, ‖b r‖ := by
      linarith [hb.sum_le_tsum (range N) fun r _ => norm_nonneg _]
    positivity
  rw [abs_of_nonneg hnn] at hlt
  linarith

theorem summable_norm_inv_two_pow_mul_poly (P : ℝ[X]) :
    Summable fun n : ℕ => ‖(2 : ℝ)⁻¹ ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)‖ := by
  have h1 : ∀ n : ℕ, ‖(2 : ℝ)⁻¹ ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)‖ ≤
      ∑ k ∈ range (P.natDegree + 1),
        |P.coeff k| * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ k) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), P.eval_eq_sum_range]
    calc (2 : ℝ)⁻¹ ^ (n + 1) * |∑ k ∈ range (P.natDegree + 1), P.coeff k * ((n + 1 : ℕ) : ℝ) ^ k|
        ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ∑ k ∈ range (P.natDegree + 1),
            |P.coeff k * ((n + 1 : ℕ) : ℝ) ^ k| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ k ∈ range (P.natDegree + 1),
            |P.coeff k| * ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ k) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 ?_
  exact summable_sum fun k _ => (summable_inv_two_pow_mul_pow k).mul_left _

/-- Entrywise convergence `Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N → Hmat c₁ c₂ c₃ m K (Xtrue)`
for `m < K`. -/
theorem tendsto_WKB_Hmat {m K : ℕ} (hmK : m < K) (c₁ c₂ c₃ : ℤ) (i k : Fin m) :
    Tendsto (fun N : ℕ => (Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N) i k) atTop
      (𝓝 (Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃) i k)) := by
  have hiK : (i : ℕ) + 2 ≤ K := by have := i.2; omega
  have hiK' : (i : ℕ) < K := by omega
  set b0 : ℕ → ℝ := fun r => (2 : ℝ)⁻¹ ^ (r + 1) * (binomP (k : ℕ) : ℝ[X]).eval ((r + 1 : ℕ) : ℝ)
  set b1 : ℕ → ℝ := fun r => (2 : ℝ)⁻¹ ^ (r + 1) *
    (Polynomial.derivative (binomP (k : ℕ) : ℝ[X])).eval ((r + 1 : ℕ) : ℝ)
  -- Expand `(W * K * B)_{i, k}` into 4 sums over `range N`
  have hexpand : ∀ N : ℕ, (Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N) i k =
      ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * ∑ n ∈ range N, w0 K i ((n + 1 : ℕ) : ℝ) * b0 n +
      (c₃ : ℝ) * ∑ n ∈ range N, ∑ r ∈ range N,
        w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r -
      (c₂ : ℝ) * ∑ n ∈ range N, w0 K i ((n + 1 : ℕ) : ℝ) * b1 n +
      ((c₂ : ℝ) - (c₃ : ℝ)) * ∑ n ∈ range N, w1 K i ((n + 1 : ℕ) : ℝ) * b0 n := by
    intro N
    simp only [Matrix.mul_apply, Wmat, Kmat, Bmat, Matrix.of_apply, Fintype.sum_sum_type]
    have h1 : ∀ r : Fin N,
        (∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
            (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
              else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) +
          ∑ n : Fin N, w1 K i ((n + 1 : ℕ) : ℝ) * (if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0)) *
          b0 r =
        ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (w0 K i ((r + 1 : ℕ) : ℝ) * b0 r) +
        (c₃ : ℝ) * ∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
          (if (n : ℕ) = (r : ℕ) then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r +
        ((c₂ : ℝ) - (c₃ : ℝ)) * (w1 K i ((r + 1 : ℕ) : ℝ) * b0 r) := by
      intro r
      have hA : ∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
            else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) =
          ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * w0 K i ((r + 1 : ℕ) : ℝ) +
          (c₃ : ℝ) * ∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
            (if (n : ℕ) = (r : ℕ) then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) := by
        rw [mul_sum, ← Finset.add_sum_erase _ _ (mem_univ r)]
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (mem_univ r)]
        simp only [↓reduceIte, mul_zero, zero_add]
        congr 1
        · ring
        · refine sum_congr rfl fun n hn => ?_
          have hne : n ≠ r := (mem_erase.mp hn).1
          have hne' : (n : ℕ) ≠ (r : ℕ) := Fin.val_ne_of_ne hne
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
            ite_eq_right_iff.mpr (fun h => absurd h hne')]
          ring
      have hB : ∑ n : Fin N, w1 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0) =
          ((c₂ : ℝ) - (c₃ : ℝ)) * w1 K i ((r + 1 : ℕ) : ℝ) := by
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        ring
      rw [hA, hB]
      rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, sum_mul]
    have h2 : ∀ r : Fin N,
        (∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) * (if n = r then -(c₂ : ℝ) else 0) +
          ∑ n : Fin N, w1 K i ((n + 1 : ℕ) : ℝ) * 0) * b1 r =
        -(c₂ : ℝ) * (w0 K i ((r + 1 : ℕ) : ℝ) * b1 r) := by
      intro r
      simp only [mul_zero, sum_const_zero, add_zero, mul_ite, sum_ite_eq', mem_univ, ite_true]
      ring
    change (∑ r : Fin N,
        (∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
            (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
              else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) +
          ∑ n : Fin N, w1 K i ((n + 1 : ℕ) : ℝ) * (if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0)) *
          b0 r) +
      (∑ r : Fin N,
        (∑ n : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) * (if n = r then -(c₂ : ℝ) else 0) +
          ∑ n : Fin N, w1 K i ((n + 1 : ℕ) : ℝ) * 0) * b1 r) = _
    simp_rw [h1, h2, sum_add_distrib, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun r => w0 K i ((r + 1 : ℕ) : ℝ) * b0 r) N,
      Fin.sum_univ_eq_sum_range (fun r => w1 K i ((r + 1 : ℕ) : ℝ) * b0 r) N,
      Fin.sum_univ_eq_sum_range (fun r => w0 K i ((r + 1 : ℕ) : ℝ) * b1 r) N]
    have hdbl : (∑ r : Fin N, ∑ n : Fin N,
        w0 K i ((n + 1 : ℕ) : ℝ) *
          (if (n : ℕ) = (r : ℕ) then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r) =
        ∑ n ∈ range N, ∑ r ∈ range N,
          w0 K i ((n + 1 : ℕ) : ℝ) *
            (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r := by
      rw [sum_comm]
      rw [Fin.sum_univ_eq_sum_range (fun n => ∑ r : Fin N, w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = (r : ℕ) then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r) N]
      refine sum_congr rfl fun n _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun r => w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * b0 r) N
    rw [hdbl]
    ring
  -- Summability of the 4 terms
  have hw0_norm : Summable fun n : ℕ => ‖w0 K i ((n + 1 : ℕ) : ℝ)‖ := by
    refine (summable_w0 hiK).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (w0_nonneg K i n)]
  have hb0_norm : Summable fun r : ℕ => ‖b0 r‖ := summable_norm_inv_two_pow_mul_poly _
  have hb1_norm : Summable fun r : ℕ => ‖b1 r‖ := summable_norm_inv_two_pow_mul_poly _
  have hw1_bd : ∀ n : ℕ, |w1 K i ((n + 1 : ℕ) : ℝ)| ≤ ((K + i : ℕ) : ℝ) := by
    intro n
    unfold w1
    have hD1 : (1 : ℝ) ≤ Dpoly K ((n + 1 : ℕ) : ℝ) := by
      unfold Dpoly
      calc (1 : ℝ) = ∏ _ℓ ∈ Ico 1 (K + 1), (1 : ℝ) := by simp
        _ ≤ ∏ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)) := by
            gcongr with ℓ hℓ
            have := (mem_Ico.mp hℓ).1; exact_mod_cast (show 1 ≤ n + 1 + ℓ by omega)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hterm1 : ((n + 1 : ℕ) : ℝ) ^ (i : ℕ) / Dpoly K ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have := w0_le_inv_sq hiK n
      unfold w0 at this
      have hinv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      exact this.trans hinv
    have hterm2 : ((n + 1 : ℕ) : ℝ) ^ ((i : ℕ) - 1) / Dpoly K ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      refine le_trans ?_ hterm1
      gcongr
      exact Nat.sub_le _ _
    have hsum_inv : ∑ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ))⁻¹ ≤ K := by
      calc ∑ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ))⁻¹
          ≤ ∑ _ℓ ∈ Ico 1 (K + 1), (1 : ℝ) := sum_le_sum fun ℓ _ => by
            rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
        _ = K := by simp [Nat.card_Ico]
    rw [sub_div, abs_le]
    have hnn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (i : ℕ) * (∑ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ))⁻¹) /
        Dpoly K ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) (by linarith)
    have hnn2 : 0 ≤ ((i : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ((i : ℕ) - 1) /
        Dpoly K ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (by positivity) (by linarith)
    have hu1 : ((n + 1 : ℕ) : ℝ) ^ (i : ℕ) * (∑ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ))⁻¹) /
        Dpoly K ((n + 1 : ℕ) : ℝ) ≤ K := by
      rw [mul_div_right_comm]
      calc ((n + 1 : ℕ) : ℝ) ^ (i : ℕ) / Dpoly K ((n + 1 : ℕ) : ℝ) *
            ∑ ℓ ∈ Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) + (ℓ : ℝ))⁻¹
          ≤ 1 * K := mul_le_mul hterm1 hsum_inv (sum_nonneg fun _ _ => by positivity) zero_le_one
        _ = K := one_mul _
    have hu2 : ((i : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ((i : ℕ) - 1) /
        Dpoly K ((n + 1 : ℕ) : ℝ) ≤ (i : ℕ) := by
      rw [mul_div_assoc]
      calc ((i : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((i : ℕ) - 1) / Dpoly K ((n + 1 : ℕ) : ℝ))
          ≤ ((i : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hterm2 (Nat.cast_nonneg _)
        _ = (i : ℕ) := mul_one _
    rw [Nat.cast_add]
    constructor <;> linarith
  have hs1 : Summable fun n : ℕ => w0 K i ((n + 1 : ℕ) : ℝ) * b0 n :=
    Summable.of_norm_bounded hb0_norm fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0_nonneg K i n), ← Real.norm_eq_abs]
      have hle : w0 K i ((n + 1 : ℕ) : ℝ) ≤ 1 := (w0_le_inv_sq hiK n).trans (by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hs3 : Summable fun n : ℕ => w0 K i ((n + 1 : ℕ) : ℝ) * b1 n :=
    Summable.of_norm_bounded hb1_norm fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0_nonneg K i n), ← Real.norm_eq_abs]
      have hle : w0 K i ((n + 1 : ℕ) : ℝ) ≤ 1 := (w0_le_inv_sq hiK n).trans (by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hs4 : Summable fun n : ℕ => w1 K i ((n + 1 : ℕ) : ℝ) * b0 n :=
    Summable.of_norm_bounded (hb0_norm.mul_left ((K + i : ℕ) : ℝ)) fun n => by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (b0 n)]
      exact mul_le_mul_of_nonneg_right (hw1_bd n) (norm_nonneg _)
  have ht2 := tendsto_double_sum_bounded hw0_norm hb0_norm (c := fun n r =>
    if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) fun n r => by
    by_cases hnr : n = r
    · simp [hnr]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnr), one_div, abs_inv]
      rw [inv_le_one_iff₀]; right
      have hne : (n : ℤ) - (r : ℤ) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs hne
  have hlim := ((((hs1.hasSum.tendsto_sum_nat.const_mul ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2)).add
      (ht2.const_mul (c₃ : ℝ))).sub
      (hs3.hasSum.tendsto_sum_nat.const_mul (c₂ : ℝ))).add
      (hs4.hasSum.tendsto_sum_nat.const_mul ((c₂ : ℝ) - (c₃ : ℝ))))
  -- Show the limit equals `Hmat c₁ c₂ c₃ m K (Xtrue c₁ c₂ c₃) i k`
  have hH_sum : HasSum (fun r : ℕ =>
      ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (w0 K i ((r + 1 : ℕ) : ℝ) * b0 r) +
      (c₃ : ℝ) * (b0 r * ∑' n : ℕ, w0 K i ((n + 1 : ℕ) : ℝ) *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) -
      (c₂ : ℝ) * (w0 K i ((r + 1 : ℕ) : ℝ) * b1 r) +
      ((c₂ : ℝ) - (c₃ : ℝ)) * (w1 K i ((r + 1 : ℕ) : ℝ) * b0 r))
      (Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃) i k) := by
    have hH0 : HasSum (fun r : ℕ =>
        ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ (i : ℕ) / DpolyDeriv K ℓ *
          ((2 : ℝ)⁻¹ ^ (r + 1) *
            ((((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2 + (c₃ : ℝ) * (harmonic ℓ : ℝ) -
              (c₃ : ℝ) * (harmonic r : ℝ)) * (binomP (k : ℕ) : ℝ[X]).eval ((r + 1 : ℕ) : ℝ)) /
                ((r + 1 : ℕ) + (ℓ : ℝ)) +
              (c₂ : ℝ) * ((binomP (k : ℕ) : ℝ[X]).eval ((r + 1 : ℕ) : ℝ) /
                (((r + 1 : ℕ) + (ℓ : ℝ)) ^ 2) -
                (Polynomial.derivative (binomP (k : ℕ) : ℝ[X])).eval ((r + 1 : ℕ) : ℝ) /
                  ((r + 1 : ℕ) + (ℓ : ℝ))))))
        (Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃) i k) := by
      unfold Hmat; simp only [Matrix.of_apply]
      exact hasSum_sum fun ℓ hℓ =>
        (Nfun_Xtrue_eq_tsum c₁ c₂ c₃ ℓ (mem_Ico.mp hℓ).1 (binomP (k : ℕ))).mul_left _
    refine hH0.congr_fun fun r => ?_
    have hts : (∑' n : ℕ, w0 K i ((n + 1 : ℕ) : ℝ) *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) =
        -((harmonic r : ℝ) * w0 K i ((r + 1 : ℕ) : ℝ) -
          ∑ ℓ ∈ Ico 1 (K + 1), (-(ℓ : ℝ)) ^ (i : ℕ) / DpolyDeriv K ℓ * (harmonic ℓ : ℝ) /
            (((r + 1 : ℕ) : ℝ) + (ℓ : ℝ)) -
          w1 K i ((r + 1 : ℕ) : ℝ)) := by
      have hneg := (hasSum_w0_div_sub hiK r).neg.tsum_eq
      rw [← hneg]
      congr 1; funext n
      by_cases hnr : n = r
      · simp [hnr]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hnr),
          ite_eq_right_iff.mpr (fun h => absurd h hnr), ← div_neg]
        ring
    rw [hts]
    have hL1 := sum_lagrange_inv hiK' (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))
    have hL2 := sum_lagrange_inv_sq hiK' (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))
    rw [← hL1, ← hL2]
    simp only [b0, b1]
    simp only [mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    ring
  have hlim_eq :
      ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑' n, w0 K i ((n + 1 : ℕ) : ℝ) * b0 n) +
      (c₃ : ℝ) * (∑' r, b0 r * ∑' n, w0 K i ((n + 1 : ℕ) : ℝ) *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) -
      (c₂ : ℝ) * (∑' n, w0 K i ((n + 1 : ℕ) : ℝ) * b1 n) +
      ((c₂ : ℝ) - (c₃ : ℝ)) * (∑' n, w1 K i ((n + 1 : ℕ) : ℝ) * b0 n) =
      Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃) i k := by
    have houter2 : Summable fun r : ℕ => b0 r * ∑' n : ℕ, w0 K i ((n + 1 : ℕ) : ℝ) *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) := by
      refine Summable.of_norm_bounded (hb0_norm.mul_left (∑' n, ‖w0 K i ((n + 1 : ℕ) : ℝ)‖)) fun r => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hsn' : Summable fun n => ‖w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))‖ :=
        Summable.of_norm_bounded hw0_norm fun n => by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          by_cases hnr : n = r
          · simp [hnr]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hnr), one_div, abs_inv, inv_le_one_iff₀]
            right; have hne : (n : ℤ) - (r : ℤ) ≠ 0 := by omega
            exact_mod_cast Int.one_le_abs hne
      have hle := norm_tsum_le_tsum_norm hsn'
      rw [Real.norm_eq_abs] at hle
      have hts : |∑' n, w0 K i ((n + 1 : ℕ) : ℝ) *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))| ≤
          ∑' n, ‖w0 K i ((n + 1 : ℕ) : ℝ)‖ := by
        refine hle.trans (Summable.tsum_le_tsum (fun n => ?_) hsn' hw0_norm)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        by_cases hnr : n = r
        · simp [hnr]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hnr), one_div, abs_inv, inv_le_one_iff₀]
          right; have hne : (n : ℤ) - (r : ℤ) ≠ 0 := by omega
          exact_mod_cast Int.one_le_abs hne
      calc |b0 r| * |∑' n, w0 K i ((n + 1 : ℕ) : ℝ) *
            (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))|
          ≤ |b0 r| * ∑' n, ‖w0 K i ((n + 1 : ℕ) : ℝ)‖ :=
            mul_le_mul_of_nonneg_left hts (abs_nonneg _)
        _ = (∑' n, ‖w0 K i ((n + 1 : ℕ) : ℝ)‖) * ‖b0 r‖ := by rw [Real.norm_eq_abs]; ring
    have hcomb := (((hs1.hasSum.mul_left ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2)).add
      (houter2.hasSum.mul_left (c₃ : ℝ))).sub
      (hs3.hasSum.mul_left (c₂ : ℝ))).add
      (hs4.hasSum.mul_left ((c₂ : ℝ) - (c₃ : ℝ)))
    exact hcomb.unique hH_sum
  rw [hlim_eq] at hlim
  exact hlim.congr fun N => (hexpand N).symm

theorem tendsto_det_WKB {m K : ℕ} (hmK : m < K) (c₁ c₂ c₃ : ℤ) :
    Tendsto (fun N : ℕ => (Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N).det) atTop
      (𝓝 (Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃)).det) := by
  have hmat : Tendsto (fun N : ℕ => Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N) atTop
      (𝓝 (Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => tendsto_WKB_Hmat hmK c₁ c₂ c₃ i k
  exact (continuous_id.matrix_det.tendsto _).comp hmat

/-! ## 3. Schur's trigonometric proof of the discrete Hilbert inequality -/

theorem integral_pi_sub_mul_sin_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * Real.sin ((k : ℝ) * θ) =
      if k = 0 then 0 else 2 * Real.pi / (k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    -- Antiderivative of `(π - θ) sin(k θ)` is `-(π - θ) cos(k θ) / k - sin(k θ) / k²`
    have hd : ∀ θ : ℝ, HasDerivAt
        (fun x : ℝ => -(Real.pi - x) * Real.cos ((k : ℝ) * x) / (k : ℝ) -
          Real.sin ((k : ℝ) * x) / (k : ℝ) ^ 2)
        ((Real.pi - θ) * Real.sin ((k : ℝ) * θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => -(Real.pi - x)) 1 θ := by
        have h1' : HasDerivAt (fun x : ℝ => x - Real.pi) 1 θ := (hasDerivAt_id θ).sub_const Real.pi
        have heq : (fun x : ℝ => -(Real.pi - x)) = fun x => x - Real.pi := by funext x; ring
        rw [heq]; exact h1'
      have h2 : HasDerivAt (fun x : ℝ => Real.cos ((k : ℝ) * x))
          (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ := by
        have := (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
        simpa [Function.comp_def] using this
      have h3 : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ := by
        have := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
        simpa [Function.comp_def] using this
      have h4 := ((h1.mul h2).div_const (k : ℝ)).sub (h3.div_const ((k : ℝ) ^ 2))
      convert h4 using 1
      field_simp [hkr]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((by fun_prop : Continuous fun θ : ℝ => (Real.pi - θ) * Real.sin ((k : ℝ) * θ)).intervalIntegrable _ _)]
    have hsin0 : Real.sin ((k : ℝ) * 0) = 0 := by simp
    have hcos0 : Real.cos ((k : ℝ) * 0) = 1 := by simp
    have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = (2 * k : ℤ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    have hcos2 : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      rw [show (k : ℝ) * (2 * Real.pi) = (k : ℤ) * (2 * Real.pi) by rfl]
      exact Real.cos_int_mul_two_pi k
    rw [hsin0, hcos0, hsin2, hcos2]
    ring

theorem integral_cos_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
        (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ := by
        have := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
        simpa [Function.comp_def] using this
      convert h1 using 1
      field_simp [hkr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((k : ℝ) * θ)).intervalIntegrable _ _)]
    have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = (2 * k : ℤ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    simp [hsin2]

/-- Discrete Hilbert inequality: `|∑_{n ≠ r} a_n b_r / (n - r)| ≤ π ‖a‖₂ ‖b‖₂`. -/
theorem hilbert_bilinear_le (N : ℕ) (a b : Fin N → ℝ) :
    |∑ n : Fin N, ∑ r : Fin N,
        a n * b r * (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))| ≤
      Real.pi * Real.sqrt (∑ n : Fin N, a n ^ 2) * Real.sqrt (∑ r : Fin N, b r ^ 2) := by
  set Sa : ℝ → ℝ := fun θ => ∑ n : Fin N, a n * Real.sin (((n : ℕ) : ℝ) * θ)
  set Ca : ℝ → ℝ := fun θ => ∑ n : Fin N, a n * Real.cos (((n : ℕ) : ℝ) * θ)
  set Sb : ℝ → ℝ := fun θ => ∑ r : Fin N, b r * Real.sin (((r : ℕ) : ℝ) * θ)
  set Cb : ℝ → ℝ := fun θ => ∑ r : Fin N, b r * Real.cos (((r : ℕ) : ℝ) * θ)
  have hcont : ∀ f : ℝ → ℝ, (f = Sa ∨ f = Ca ∨ f = Sb ∨ f = Cb) → Continuous f := by
    intro f hf; rcases hf with rfl | rfl | rfl | rfl <;> fun_prop
  have hSa : Continuous Sa := hcont _ (Or.inl rfl)
  have hCa : Continuous Ca := hcont _ (Or.inr (Or.inl rfl))
  have hSb : Continuous Sb := hcont _ (Or.inr (Or.inr (Or.inl rfl)))
  have hCb : Continuous Cb := hcont _ (Or.inr (Or.inr (Or.inr rfl)))
  -- Express bilinear form as `(1 / (2π)) ∫_0^{2π} (π - θ) (Sa Cb - Ca Sb) dθ`
  have hident : (2 * Real.pi) * ∑ n : Fin N, ∑ r : Fin N,
        a n * b r * (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ) := by
    have hpt : ∀ θ : ℝ, (Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ) =
        ∑ n : Fin N, ∑ r : Fin N,
          (a n * b r) * ((Real.pi - θ) * Real.sin ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ)) := by
      intro θ
      have h1 : Sa θ * Cb θ = ∑ n : Fin N, ∑ r : Fin N,
          a n * b r * (Real.sin (((n : ℕ) : ℝ) * θ) * Real.cos (((r : ℕ) : ℝ) * θ)) := by
        simp only [Sa, Cb, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => sum_congr rfl fun r _ => by ring
      have h2 : Ca θ * Sb θ = ∑ n : Fin N, ∑ r : Fin N,
          a n * b r * (Real.cos (((n : ℕ) : ℝ) * θ) * Real.sin (((r : ℕ) : ℝ) * θ)) := by
        simp only [Ca, Sb, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => sum_congr rfl fun r _ => by ring
      rw [h1, h2, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have hsin : Real.sin ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ) =
          Real.sin (((n : ℕ) : ℝ) * θ) * Real.cos (((r : ℕ) : ℝ) * θ) -
          Real.cos (((n : ℕ) : ℝ) * θ) * Real.sin (((r : ℕ) : ℝ) * θ) := by
        rw [← Real.sin_sub]; congr 1; push_cast; ring
      rw [hsin]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      ((by fun_prop : Continuous fun θ : ℝ => ∑ r : Fin N,
        (a n * b r) * ((Real.pi - θ) * Real.sin ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ))).intervalIntegrable _ _))]
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun r _ =>
      ((by fun_prop : Continuous fun θ : ℝ =>
        (a n * b r) * ((Real.pi - θ) * Real.sin ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ))).intervalIntegrable _ _))]
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pi_sub_mul_sin_int]
    by_cases hnr : n = r
    · subst hnr; simp
    · have hne : ((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) ≠ 0 := by
        have := Fin.val_ne_of_ne hnr; omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnr),
        ite_eq_right_iff.mpr (fun h => absurd h hne)]
      push_cast; ring
  -- Parseval for `a` and `b`
  have hparseval : ∀ c : Fin N → ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((∑ n : Fin N, c n * Real.sin (((n : ℕ) : ℝ) * θ)) ^ 2 +
         (∑ n : Fin N, c n * Real.cos (((n : ℕ) : ℝ) * θ)) ^ 2) =
      2 * Real.pi * ∑ n : Fin N, c n ^ 2 := by
    intro c
    have hpt : ∀ θ : ℝ,
        (∑ n : Fin N, c n * Real.sin (((n : ℕ) : ℝ) * θ)) ^ 2 +
        (∑ n : Fin N, c n * Real.cos (((n : ℕ) : ℝ) * θ)) ^ 2 =
        ∑ n : Fin N, ∑ r : Fin N,
          (c n * c r) * Real.cos ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ) := by
      intro θ
      simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
      have hcos : Real.cos ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ) =
          Real.cos (((n : ℕ) : ℝ) * θ) * Real.cos (((r : ℕ) : ℝ) * θ) +
          Real.sin (((n : ℕ) : ℝ) * θ) * Real.sin (((r : ℕ) : ℝ) * θ) := by
        rw [← Real.cos_sub]; congr 1; push_cast; ring
      rw [hcos]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      ((by fun_prop : Continuous fun θ : ℝ => ∑ r : Fin N,
        (c n * c r) * Real.cos ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ)).intervalIntegrable _ _))]
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun r _ =>
      ((by fun_prop : Continuous fun θ : ℝ =>
        (c n * c r) * Real.cos ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ)).intervalIntegrable _ _))]
    have hterm : ∀ r : Fin N,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (c n * c r) * Real.cos ((((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) * θ) =
        if r = n then 2 * Real.pi * c n ^ 2 else 0 := by
      intro r
      rw [intervalIntegral.integral_const_mul, integral_cos_int]
      by_cases hrn : r = n
      · subst hrn; simp; ring
      · have hne : ((n : ℕ) : ℤ) - ((r : ℕ) : ℤ) ≠ 0 := by
          have := Fin.val_ne_of_ne (Ne.symm hrn); omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hrn),
          ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    rw [sum_congr rfl (fun r _ => hterm r), sum_ite_eq' univ n]
    simp
  -- Pointwise bound + integral Cauchy–Schwarz (via `2 uv ≤ t u² + t⁻¹ v²`)
  set NA := Real.sqrt (∑ n : Fin N, a n ^ 2)
  set NB := Real.sqrt (∑ r : Fin N, b r ^ 2)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases hNA0 : NA = 0
  · have ha0 : ∀ n : Fin N, a n = 0 := by
      have hsq : ∑ n : Fin N, a n ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNA0
        rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by norm_num)] at this
        exact this
      intro n
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp hsq n (mem_univ n)
      exact sq_eq_zero_iff.mp this
    simp [ha0, hNA0]
  by_cases hNB0 : NB = 0
  · have hb0 : ∀ r : Fin N, b r = 0 := by
      have hsq : ∑ r : Fin N, b r ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNB0
        rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by norm_num)] at this
        exact this
      intro r
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hsq r (mem_univ r)
      exact sq_eq_zero_iff.mp this
    simp [hb0, hNB0]
  have hNApos : 0 < NA := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNA0)
  have hNBpos : 0 < NB := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNB0)
  have hbound : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ)| ≤
      Real.pi * (2 * Real.pi * NA * NB) := by
    have hpt_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |(Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ)| ≤
          Real.pi * ((NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2) +
            (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2)) := by
      intro θ hθ
      rw [abs_mul]
      have hpi : |Real.pi - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hcs : |Sa θ * Cb θ - Ca θ * Sb θ| ≤
          (NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2) + (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2) := by
        have h1 : (Sa θ * Cb θ - Ca θ * Sb θ) ^ 2 ≤ (Sa θ ^ 2 + Ca θ ^ 2) * (Sb θ ^ 2 + Cb θ ^ 2) := by
          nlinarith [sq_nonneg (Sa θ * Sb θ + Ca θ * Cb θ)]
        have h2 : |Sa θ * Cb θ - Ca θ * Sb θ| ≤
            Real.sqrt (Sa θ ^ 2 + Ca θ ^ 2) * Real.sqrt (Sb θ ^ 2 + Cb θ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt h1
        have h3 : Real.sqrt (Sa θ ^ 2 + Ca θ ^ 2) * Real.sqrt (Sb θ ^ 2 + Cb θ ^ 2) ≤
            (NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2) + (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2) := by
          set u := Real.sqrt (Sa θ ^ 2 + Ca θ ^ 2)
          set v := Real.sqrt (Sb θ ^ 2 + Cb θ ^ 2)
          have hu : u ^ 2 = Sa θ ^ 2 + Ca θ ^ 2 := Real.sq_sqrt (by positivity)
          have hv : v ^ 2 = Sb θ ^ 2 + Cb θ ^ 2 := Real.sq_sqrt (by positivity)
          rw [← hu, ← hv]
          have hsq : 0 ≤ (Real.sqrt (NB / NA) * u - Real.sqrt (NA / NB) * v) ^ 2 := sq_nonneg _
          have hsq1 : Real.sqrt (NB / NA) ^ 2 = NB / NA := Real.sq_sqrt (by positivity)
          have hsq2 : Real.sqrt (NA / NB) ^ 2 = NA / NB := Real.sq_sqrt (by positivity)
          have hmul : Real.sqrt (NB / NA) * Real.sqrt (NA / NB) = 1 := by
            rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm NB NA,
              div_self (by positivity), Real.sqrt_one]
          have hsq' : 0 ≤ (NB / NA) * u ^ 2 - 2 * u * v + (NA / NB) * v ^ 2 := by
            linear_combination hsq + u ^ 2 * hsq1 + v ^ 2 * hsq2 - 2 * u * v * hmul
          have hd1 : NB / (2 * NA) = (NB / NA) / 2 := by ring
          have hd2 : NA / (2 * NB) = (NA / NB) / 2 := by ring
          rw [hd1, hd2]
          linarith
        exact h2.trans h3
      exact mul_le_mul hpi hcs (abs_nonneg _) (by positivity)
    have hint1 : IntervalIntegrable (fun θ => (Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ => (Real.pi - θ) * (Sa θ * Cb θ - Ca θ * Sb θ)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ => Real.pi * ((NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2) +
        (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2))) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ => Real.pi * ((NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2) +
        (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2))).intervalIntegrable _ _
    have hle := (intervalIntegral.abs_integral_le_integral_abs h2pi.le).trans
      (intervalIntegral.integral_mono_on h2pi.le hint1.abs hint2 hpt_le)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ => (NB / (2 * NA)) * (Sa θ ^ 2 + Ca θ ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => (NA / (2 * NB)) * (Sb θ ^ 2 + Cb θ ^ 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hparseval a, hparseval b]
    have hNA2 : ∑ n : Fin N, a n ^ 2 = NA ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hNB2 : ∑ r : Fin N, b r ^ 2 = NB ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hNA2, hNB2]
    field_simp [hNApos.ne', hNBpos.ne']
    ring
  rw [← hident, abs_mul, abs_of_pos h2pi] at hbound
  nlinarith

/-- Explicit operator norm constant for `Kmat`. -/
noncomputable def CK (c₁ c₂ c₃ : ℤ) : ℝ :=
  |(c₁ : ℝ) + (c₃ : ℝ) * Real.log 2| + Real.pi * |(c₃ : ℝ)| + |(c₂ : ℝ)| + |(c₂ : ℝ) - (c₃ : ℝ)|

theorem CK_nonneg (c₁ c₂ c₃ : ℤ) : 0 ≤ CK c₁ c₂ c₃ := by unfold CK; positivity

theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |∑ x : ι, u x * v x| ≤ Real.sqrt (∑ x : ι, u x ^ 2) * Real.sqrt (∑ x : ι, v x ^ 2) := by
  calc |∑ x : ι, u x * v x| ≤ ∑ x : ι, |u x| * |v x| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ Real.sqrt (∑ x : ι, |u x| ^ 2) * Real.sqrt (∑ x : ι, |v x| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |u x|) (fun x => |v x|)
    _ = Real.sqrt (∑ x : ι, u x ^ 2) * Real.sqrt (∑ x : ι, v x ^ 2) := by
        simp only [sq_abs]

theorem Kmat_op_bound (c₁ c₂ c₃ : ℤ) (N : ℕ) (u v : Fin N ⊕ Fin N → ℝ) :
    |dotProduct u (Kmat c₁ c₂ c₃ N *ᵥ v)| ≤
      CK c₁ c₂ c₃ * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
  set u0 : Fin N → ℝ := fun n => u (Sum.inl n)
  set u1 : Fin N → ℝ := fun n => u (Sum.inr n)
  set v0 : Fin N → ℝ := fun r => v (Sum.inl r)
  set v1 : Fin N → ℝ := fun r => v (Sum.inr r)
  have hu0 : Real.sqrt (∑ n, u0 n ^ 2) ≤ Real.sqrt (∑ x, u x ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_sum_type]
    linarith [sum_nonneg (s := univ) fun r _ => sq_nonneg (u (Sum.inr r))]
  have hu1 : Real.sqrt (∑ n, u1 n ^ 2) ≤ Real.sqrt (∑ x, u x ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_sum_type]
    linarith [sum_nonneg (s := univ) fun n _ => sq_nonneg (u (Sum.inl n))]
  have hv0 : Real.sqrt (∑ r, v0 r ^ 2) ≤ Real.sqrt (∑ x, v x ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_sum_type]
    linarith [sum_nonneg (s := univ) fun r _ => sq_nonneg (v (Sum.inr r))]
  have hv1 : Real.sqrt (∑ r, v1 r ^ 2) ≤ Real.sqrt (∑ x, v x ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_sum_type]
    linarith [sum_nonneg (s := univ) fun n _ => sq_nonneg (v (Sum.inl n))]
  have hexp : dotProduct u (Kmat c₁ c₂ c₃ N *ᵥ v) =
      ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n) +
      (c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) +
      (-(c₂ : ℝ)) * (∑ n, u0 n * v1 n) +
      ((c₂ : ℝ) - (c₃ : ℝ)) * (∑ n, u1 n * v0 n) := by
    simp only [dotProduct, Matrix.mulVec, Kmat, Matrix.of_apply, Fintype.sum_sum_type]
    have hL : ∑ n : Fin N, u0 n *
        (∑ r : Fin N, (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
            else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * v0 r +
          ∑ r : Fin N, (if n = r then -(c₂ : ℝ) else 0) * v1 r) =
        ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n) +
        (c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) +
        (-(c₂ : ℝ)) * (∑ n, u0 n * v1 n) := by
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      · have h1 : ∀ n : Fin N, u0 n * ∑ r : Fin N,
            (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
              else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * v0 r =
            ((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (u0 n * v0 n) +
            (c₃ : ℝ) * ∑ r : Fin N, u0 n * v0 r *
              (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) := by
          intro n
          rw [mul_sum, mul_sum, ← Finset.add_sum_erase _ _ (mem_univ n)]
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (mem_univ n)]
          simp only [↓reduceIte, mul_zero, zero_add]
          congr 1
          · ring
          · refine sum_congr rfl fun r hr => ?_
            have hne : n ≠ r := Ne.symm (mem_erase.mp hr).1
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
              ite_eq_right_iff.mpr (fun h => absurd h hne)]
            ring
        simp_rw [h1, sum_add_distrib, ← mul_sum]
      · simp_rw [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
        exact sum_congr rfl fun n _ => by ring
    have hR : ∑ n : Fin N, u1 n *
        (∑ r : Fin N, (if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0) * v0 r +
          ∑ r : Fin N, 0 * v1 r) =
        ((c₂ : ℝ) - (c₃ : ℝ)) * (∑ n, u1 n * v0 n) := by
      simp_rw [zero_mul, sum_const_zero, add_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    change (∑ n : Fin N, u0 n *
        (∑ r : Fin N, (if n = r then (c₁ : ℝ) + (c₃ : ℝ) * Real.log 2
            else (c₃ : ℝ) / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))) * v0 r +
          ∑ r : Fin N, (if n = r then -(c₂ : ℝ) else 0) * v1 r)) +
      (∑ n : Fin N, u1 n *
        (∑ r : Fin N, (if n = r then (c₂ : ℝ) - (c₃ : ℝ) else 0) * v0 r +
          ∑ r : Fin N, 0 * v1 r)) = _
    rw [hL, hR]
  rw [hexp]
  set U := Real.sqrt (∑ x, u x ^ 2)
  set V := Real.sqrt (∑ x, v x ^ 2)
  have h1 : |((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * ∑ n, u0 n * v0 n| ≤
      |(c₁ : ℝ) + (c₃ : ℝ) * Real.log 2| * U * V := by
    rw [abs_mul]
    calc |(c₁ : ℝ) + (c₃ : ℝ) * Real.log 2| * |∑ n, u0 n * v0 n|
        ≤ |(c₁ : ℝ) + (c₃ : ℝ) * Real.log 2| *
            (Real.sqrt (∑ n, u0 n ^ 2) * Real.sqrt (∑ r, v0 r ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt u0 v0) (abs_nonneg _)
      _ ≤ |(c₁ : ℝ) + (c₃ : ℝ) * Real.log 2| * (U * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu0 hv0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (abs_nonneg _)
      _ = _ := by ring
  have h2 : |(c₃ : ℝ) * ∑ n, ∑ r, u0 n * v0 r *
        (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))| ≤
      Real.pi * |(c₃ : ℝ)| * U * V := by
    rw [abs_mul]
    calc |(c₃ : ℝ)| * |∑ n, ∑ r, u0 n * v0 r *
            (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))|
        ≤ |(c₃ : ℝ)| * (Real.pi * Real.sqrt (∑ n, u0 n ^ 2) * Real.sqrt (∑ r, v0 r ^ 2)) :=
          mul_le_mul_of_nonneg_left (hilbert_bilinear_le N u0 v0) (abs_nonneg _)
      _ ≤ |(c₃ : ℝ)| * (Real.pi * U * V) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hu0 hv0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have h3 : |(-(c₂ : ℝ)) * ∑ n, u0 n * v1 n| ≤ |(c₂ : ℝ)| * U * V := by
    rw [abs_mul, abs_neg]
    calc |(c₂ : ℝ)| * |∑ n, u0 n * v1 n|
        ≤ |(c₂ : ℝ)| * (Real.sqrt (∑ n, u0 n ^ 2) * Real.sqrt (∑ r, v1 r ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt u0 v1) (abs_nonneg _)
      _ ≤ |(c₂ : ℝ)| * (U * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu0 hv1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (abs_nonneg _)
      _ = _ := by ring
  have h4 : |((c₂ : ℝ) - (c₃ : ℝ)) * ∑ n, u1 n * v0 n| ≤ |(c₂ : ℝ) - (c₃ : ℝ)| * U * V := by
    rw [abs_mul]
    calc |(c₂ : ℝ) - (c₃ : ℝ)| * |∑ n, u1 n * v0 n|
        ≤ |(c₂ : ℝ) - (c₃ : ℝ)| * (Real.sqrt (∑ n, u1 n ^ 2) * Real.sqrt (∑ r, v0 r ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt u1 v0) (abs_nonneg _)
      _ ≤ |(c₂ : ℝ) - (c₃ : ℝ)| * (U * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu1 hv0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (abs_nonneg _)
      _ = _ := by ring
  unfold CK
  calc |((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n) +
        (c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) +
        (-(c₂ : ℝ)) * (∑ n, u0 n * v1 n) +
        ((c₂ : ℝ) - (c₃ : ℝ)) * (∑ n, u1 n * v0 n)|
      ≤ |((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n)| +
        |(c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
          (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ))))| +
        |(-(c₂ : ℝ)) * (∑ n, u0 n * v1 n)| +
        |((c₂ : ℝ) - (c₃ : ℝ)) * (∑ n, u1 n * v0 n)| := by
          linarith [abs_add_le
            (((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n) +
              (c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
                (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))) +
              (-(c₂ : ℝ)) * (∑ n, u0 n * v1 n))
            (((c₂ : ℝ) - (c₃ : ℝ)) * (∑ n, u1 n * v0 n)),
            abs_add_le
            (((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n) +
              (c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
                (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))))
            ((-(c₂ : ℝ)) * (∑ n, u0 n * v1 n)),
            abs_add_le
            (((c₁ : ℝ) + (c₃ : ℝ) * Real.log 2) * (∑ n, u0 n * v0 n))
            ((c₃ : ℝ) * (∑ n, ∑ r, u0 n * v0 r *
              (if n = r then (0 : ℝ) else 1 / (((n : ℕ) : ℝ) - ((r : ℕ) : ℝ)))))]
    _ ≤ _ := by linarith

/-! ## 4. Finite Gram/spectral determinant bound and Cauchy–Binet -/

theorem eigenvalues_mul_transpose_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (hH : (A * Aᵀ).IsHermitian) (i : Fin m) :
    0 ≤ hH.eigenvalues i := by
  set v : Fin m → ℝ := fun j => hH.eigenvectorBasis i j
  have hv1 : dotProduct v v = 1 := by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hsq : ∑ j : Fin m, v j ^ 2 = 1 := by
      have h2 := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    simpa [dotProduct, sq] using hsq
  have heig : (A * Aᵀ) *ᵥ v = hH.eigenvalues i • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis i
  have hdp : dotProduct v ((A * Aᵀ) *ᵥ v) = hH.eigenvalues i := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  rw [← hdp, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  have hvA : v ᵥ* A = Aᵀ *ᵥ v := by rw [← Matrix.mulVec_transpose]
  rw [hvA]
  exact sum_nonneg fun x _ => mul_self_nonneg _

theorem finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hf a (mem_insert_self _ _))
      (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem abs_det_le_pow_of_row_norm_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, M i j ^ 2 ≤ C ^ 2) :
    |M.det| ≤ C ^ m := by
  cases m with
  | zero => simp
  | succ m' =>
    set G := M * Mᵀ
    have hG : G.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    have heig_nn : ∀ i : Fin (m' + 1), 0 ≤ hG.eigenvalues i :=
      eigenvalues_mul_transpose_nonneg M hG
    have hdetG : G.det = ∏ i : Fin (m' + 1), hG.eigenvalues i := by
      simpa using hG.det_eq_prod_eigenvalues
    have htrG : G.trace = ∑ i : Fin (m' + 1), hG.eigenvalues i := by
      simpa using hG.trace_eq_sum_eigenvalues
    have htr_le : ∑ i : Fin (m' + 1), hG.eigenvalues i ≤ ((m' + 1 : ℕ) : ℝ) * C ^ 2 := by
      rw [← htrG]
      calc G.trace = ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1), M i j ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, G, Matrix.mul_apply, Matrix.transpose_apply, sq]
        _ ≤ ∑ _i : Fin (m' + 1), C ^ 2 := sum_le_sum fun i _ => hrow i
        _ = ((m' + 1 : ℕ) : ℝ) * C ^ 2 := by simp
    -- AM-GM on `hG.eigenvalues`
    have hm_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ
      (fun _ : Fin (m' + 1) => (((m' + 1 : ℕ) : ℝ)⁻¹)) hG.eigenvalues
      (fun _ _ => by positivity)
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hm_pos.ne')
      (fun i _ => heig_nn i)
    have hprod_rpow : (∏ i : Fin (m' + 1), hG.eigenvalues i) ^ (((m' + 1 : ℕ) : ℝ)⁻¹) ≤ C ^ 2 := by
      rw [finset_prod_rpow _ _ _ (fun i _ => heig_nn i)]
      refine hamgm.trans ?_
      rw [← mul_sum, inv_mul_le_iff₀ hm_pos]
      exact htr_le
    have hprod_le : ∏ i : Fin (m' + 1), hG.eigenvalues i ≤ (C ^ (m' + 1)) ^ 2 := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (prod_nonneg fun i _ => heig_nn i) _)
        hprod_rpow (by positivity : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ))
      rw [← Real.rpow_mul (prod_nonneg fun i _ => heig_nn i), inv_mul_cancel₀ hm_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
      calc ∏ i : Fin (m' + 1), hG.eigenvalues i ≤ (C ^ 2) ^ (m' + 1) := hpow
        _ = (C ^ (m' + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hsq : M.det ^ 2 ≤ (C ^ (m' + 1)) ^ 2 := by
      have h1 : M.det ^ 2 = G.det := by
        calc M.det ^ 2 = M.det * M.det := sq M.det
          _ = M.det * Mᵀ.det := by rw [Matrix.det_transpose]
          _ = G.det := (Matrix.det_mul M Mᵀ).symm
      rw [h1, hdetG]
      exact hprod_le
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (pow_nonneg hC _)]
    exact Real.sqrt_le_sqrt hsq

/-- Finite Gram/spectral determinant bound:
`|det(W K B)| ≤ C^m √det(W Wᵀ) √det(Bᵀ B)`. -/
theorem abs_det_WKB_le {m : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin m) ι ℝ) (K : Matrix ι ι ℝ) (B : Matrix ι (Fin m) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ u v : ι → ℝ, |dotProduct u (K *ᵥ v)| ≤
      C * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2)) :
    |(W * K * B).det| ≤
      C ^ m * Real.sqrt (W * Wᵀ).det * Real.sqrt (Bᵀ * B).det := by
  set GW := W * Wᵀ
  set GB := Bᵀ * B
  have hGW : GW.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGB : GB.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hlam_nn : ∀ i : Fin m, 0 ≤ hGW.eigenvalues i := eigenvalues_mul_transpose_nonneg W hGW
  have hmu_nn : ∀ j : Fin m, 0 ≤ hGB.eigenvalues j := by
    have hGB' : (Bᵀ * Bᵀᵀ).IsHermitian := by simpa [GB] using hGB
    have hnn := eigenvalues_mul_transpose_nonneg Bᵀ hGB'
    intro j
    have heq : hGB.eigenvalues j = hGB'.eigenvalues j := by congr 1
    rw [heq]; exact hnn j
  -- If any eigenvalue of `GW` is 0, `det(W K B) = 0`
  by_cases hlam_pos : ∀ i : Fin m, 0 < hGW.eigenvalues i
  swap
  · push Not at hlam_pos
    obtain ⟨i0, hi0⟩ := hlam_pos
    have hzero : hGW.eigenvalues i0 = 0 := le_antisymm hi0 (hlam_nn i0)
    set v : Fin m → ℝ := fun j => hGW.eigenvectorBasis i0 j
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hGW.eigenvectorBasis.orthonormal.1 i0
      have h0' : hGW.eigenvectorBasis i0 = 0 := by ext j; exact congrFun h0 j
      rw [h0', norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hWv : Wᵀ *ᵥ v = 0 := by
      have heig : GW *ᵥ v = 0 := by
        have := hGW.mulVec_eigenvectorBasis i0
        simpa [v, hzero] using this
      have hsum0 : ∑ x : ι, (Wᵀ *ᵥ v) x ^ 2 = 0 := by
        have h1 : dotProduct v (GW *ᵥ v) = 0 := by rw [heig, dotProduct_zero]
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec] at h1
        have hvW : v ᵥ* W = Wᵀ *ᵥ v := by rw [← Matrix.mulVec_transpose]
        rw [hvW] at h1
        simpa [dotProduct, sq] using h1
      ext x
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hsum0 x (mem_univ x))
    have hdet0 : (W * K * B).det = 0 := by
      rw [← Matrix.det_transpose]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hWv, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hdet0, abs_zero]
    positivity
  -- If any eigenvalue of `GB` is 0, `det(W K B) = 0`
  by_cases hmu_pos : ∀ j : Fin m, 0 < hGB.eigenvalues j
  swap
  · push Not at hmu_pos
    obtain ⟨j0, hj0⟩ := hmu_pos
    have hzero : hGB.eigenvalues j0 = 0 := le_antisymm hj0 (hmu_nn j0)
    set w : Fin m → ℝ := fun i => hGB.eigenvectorBasis j0 i
    have hw_ne : w ≠ 0 := by
      intro h0
      have hnorm := hGB.eigenvectorBasis.orthonormal.1 j0
      have h0' : hGB.eigenvectorBasis j0 = 0 := by ext i; exact congrFun h0 i
      rw [h0', norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hBw : B *ᵥ w = 0 := by
      have heig : GB *ᵥ w = 0 := by
        have := hGB.mulVec_eigenvectorBasis j0
        simpa [w, hzero] using this
      have hsum0 : ∑ x : ι, (B *ᵥ w) x ^ 2 = 0 := by
        have h1 : dotProduct w (GB *ᵥ w) = 0 := by rw [heig, dotProduct_zero]
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose] at h1
        simpa [dotProduct, sq] using h1
      ext x
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hsum0 x (mem_univ x))
    have hdet0 : (W * K * B).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBw,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hdet0, abs_zero]
    positivity
  -- Both `GW` and `GB` are positive definite!
  set U : Matrix (Fin m) (Fin m) ℝ := (hGW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set V : Matrix (Fin m) (Fin m) ℝ := (hGB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hUU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hGW.eigenvectorUnitary.2)
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVV : Vᵀ * V = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hGB.eigenvectorUnitary.2)
    simpa [V, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hGW_spec : Uᵀ * GW * U = Matrix.diagonal hGW.eigenvalues := by
    have h := hGW.spectral_theorem
    have h' : GW = U * Matrix.diagonal hGW.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h
    conv_lhs => rw [h']
    calc Uᵀ * (U * Matrix.diagonal hGW.eigenvalues * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal hGW.eigenvalues * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hGW.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hGB_spec : Vᵀ * GB * V = Matrix.diagonal hGB.eigenvalues := by
    have h := hGB.spectral_theorem
    have h' : GB = V * Matrix.diagonal hGB.eigenvalues * Vᵀ := by
      simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h
    conv_lhs => rw [h']
    calc Vᵀ * (V * Matrix.diagonal hGB.eigenvalues * Vᵀ) * V
        = (Vᵀ * V) * Matrix.diagonal hGB.eigenvalues * (Vᵀ * V) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hGB.eigenvalues := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
  set DW : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (Real.sqrt (hGW.eigenvalues i))⁻¹) with hDW
  set DB : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j => (Real.sqrt (hGB.eigenvalues j))⁻¹) with hDB
  set P : Matrix (Fin m) ι ℝ := DW * Uᵀ * W
  set Q : Matrix ι (Fin m) ℝ := B * V * DB
  set M : Matrix (Fin m) (Fin m) ℝ := P * K * Q
  have hPP : P * Pᵀ = 1 := by
    have h1 : P * Pᵀ = DW * (Uᵀ * GW * U) * DW := by
      simp only [P, GW, Matrix.transpose_mul, Matrix.transpose_transpose, hDW,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [h1, hGW_spec, hDW, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hp : 0 < hGW.eigenvalues i := hlam_pos i
      have hs : Real.sqrt (hGW.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      calc (Real.sqrt (hGW.eigenvalues i))⁻¹ * hGW.eigenvalues i * (Real.sqrt (hGW.eigenvalues i))⁻¹
          = (Real.sqrt (hGW.eigenvalues i))⁻¹ * (Real.sqrt (hGW.eigenvalues i) *
              Real.sqrt (hGW.eigenvalues i)) * (Real.sqrt (hGW.eigenvalues i))⁻¹ := by
            rw [Real.mul_self_sqrt hp.le]
        _ = 1 := by field_simp [hs]
    · rfl
  have hQQ : Qᵀ * Q = 1 := by
    have h1 : Qᵀ * Q = DB * (Vᵀ * GB * V) * DB := by
      simp only [Q, GB, Matrix.transpose_mul, hDB, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [h1, hGB_spec, hDB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hp : 0 < hGB.eigenvalues i := hmu_pos i
      have hs : Real.sqrt (hGB.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      calc (Real.sqrt (hGB.eigenvalues i))⁻¹ * hGB.eigenvalues i * (Real.sqrt (hGB.eigenvalues i))⁻¹
          = (Real.sqrt (hGB.eigenvalues i))⁻¹ * (Real.sqrt (hGB.eigenvalues i) *
              Real.sqrt (hGB.eigenvalues i)) * (Real.sqrt (hGB.eigenvalues i))⁻¹ := by
            rw [Real.mul_self_sqrt hp.le]
        _ = 1 := by field_simp [hs]
    · rfl
  -- Bound every row norm of `M` by `C`!
  have hrowM : ∀ i : Fin m, ∑ j : Fin m, M i j ^ 2 ≤ C ^ 2 := by
    intro i
    set u : ι → ℝ := fun x => P i x
    set w : Fin m → ℝ := fun j => M i j
    have hu_sq : ∑ x : ι, u x ^ 2 = 1 := by
      have := congrFun (congrFun hPP i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq, u] using this
    have hQw_sq : ∑ x : ι, (Q *ᵥ w) x ^ 2 = ∑ j : Fin m, w j ^ 2 := by
      have h1 : dotProduct (Q *ᵥ w) (Q *ᵥ w) = dotProduct w ((Qᵀ * Q) *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm]
      rw [hQQ, Matrix.one_mulVec] at h1
      simpa [dotProduct, sq] using h1
    have hdp : ∑ j : Fin m, w j ^ 2 = dotProduct u (K *ᵥ (Q *ᵥ w)) := by
      calc ∑ j : Fin m, w j ^ 2
          = ∑ j : Fin m, (∑ y : ι, (P * K) i y * Q y j) * w j := by
            refine sum_congr rfl fun j _ => ?_
            rw [sq]; simp only [w, M, Matrix.mul_apply]
        _ = ∑ y : ι, (P * K) i y * (Q *ᵥ w) y := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun y _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact sum_congr rfl fun j _ => by ring
        _ = ∑ x : ι, u x * (K *ᵥ (Q *ᵥ w)) x := by
            set v : ι → ℝ := Q *ᵥ w
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun x _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact sum_congr rfl fun y _ => by dsimp only [u]; ring
        _ = dotProduct u (K *ᵥ (Q *ᵥ w)) := rfl
    have hle := hK u (Q *ᵥ w)
    rw [← hdp, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), hu_sq, Real.sqrt_one, mul_one,
      hQw_sq] at hle
    set R := Real.sqrt (∑ j : Fin m, w j ^ 2)
    have hR2 : ∑ j : Fin m, w j ^ 2 = R ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hR2] at hle ⊢
    by_cases hR0 : R = 0
    · rw [hR0, zero_pow (by norm_num)]; exact sq_nonneg C
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      have hRC : R ≤ C := by nlinarith
      nlinarith
  have hMdet : |M.det| ≤ C ^ m := abs_det_le_pow_of_row_norm_le M hC hrowM
  -- Relate `|M.det|` to `|(W * K * B).det|`
  have hMeq : M = (DW * Uᵀ) * (W * K * B) * (V * DB) := by
    simp only [M, P, Q, Matrix.mul_assoc]
  have hUdet : |Uᵀ.det| = 1 := by
    have h := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : U.det ^ 2 = 1 := by rw [sq]; exact h
    rw [Matrix.det_transpose, ← Real.sqrt_sq_eq_abs, this, Real.sqrt_one]
  have hVdet : |V.det| = 1 := by
    have h := congrArg Matrix.det hVV
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : V.det ^ 2 = 1 := by rw [sq]; exact h
    rw [← Real.sqrt_sq_eq_abs, this, Real.sqrt_one]
  have hDWdet : |DW.det| = (Real.sqrt GW.det)⁻¹ := by
    rw [hDW, Matrix.det_diagonal, abs_of_nonneg (prod_nonneg fun _ _ => by positivity)]
    have hGWd : GW.det = ∏ i : Fin m, hGW.eigenvalues i := by simpa using hGW.det_eq_prod_eigenvalues
    rw [hGWd, Real.sqrt_prod _ (fun i _ => hlam_nn i), prod_inv_distrib]
  have hDBdet : |DB.det| = (Real.sqrt GB.det)⁻¹ := by
    rw [hDB, Matrix.det_diagonal, abs_of_nonneg (prod_nonneg fun _ _ => by positivity)]
    have hGBd : GB.det = ∏ j : Fin m, hGB.eigenvalues j := by simpa using hGB.det_eq_prod_eigenvalues
    rw [hGBd, Real.sqrt_prod _ (fun j _ => hmu_nn j), prod_inv_distrib]
  have hMdet_eq : |M.det| = (Real.sqrt GW.det)⁻¹ * |(W * K * B).det| * (Real.sqrt GB.det)⁻¹ := by
    rw [hMeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      abs_mul, abs_mul, abs_mul, abs_mul, hDWdet, hUdet, hVdet, hDBdet]
    ring
  have hGW_pos : 0 < Real.sqrt GW.det := by
    rw [Real.sqrt_pos]
    have : GW.det = ∏ i : Fin m, hGW.eigenvalues i := by simpa using hGW.det_eq_prod_eigenvalues
    rw [this]; exact prod_pos fun i _ => hlam_pos i
  have hGB_pos : 0 < Real.sqrt GB.det := by
    rw [Real.sqrt_pos]
    have : GB.det = ∏ j : Fin m, hGB.eigenvalues j := by simpa using hGB.det_eq_prod_eigenvalues
    rw [this]; exact prod_pos fun j _ => hmu_pos j
  rw [hMdet_eq] at hMdet
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMdet hGW_pos.le) hGB_pos.le
  have hlhs : Real.sqrt GW.det * ((Real.sqrt GW.det)⁻¹ * |(W * K * B).det| * (Real.sqrt GB.det)⁻¹) *
      Real.sqrt GB.det = |(W * K * B).det| := by
    field_simp [hGW_pos.ne', hGB_pos.ne']
  rw [hlhs] at hmul
  linarith

/-- Finite Cauchy–Binet formula:
`det(A * Aᵀ) = (1 / m!) ∑_{f : Fin m → ι} det(A.submatrix id f)²`. -/
theorem det_mul_transpose_eq_inv_fact_sum_sq {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) :
    (A * Aᵀ).det = ((m.factorial : ℝ)⁻¹) * ∑ f : Fin m → ι, (A.submatrix id f).det ^ 2 := by
  have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [eq_inv_mul_iff_mul_eq₀ hm]
  have hsum : ∑ f : Fin m → ι, (A.submatrix id f).det ^ 2 =
      ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
          ∑ f : Fin m → ι, ∏ i : Fin m, (A (τ i) (f i) * A (σ i) (f i)) := by
    have h1 : ∀ f : Fin m → ι, (A.submatrix id f).det ^ 2 =
        ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
            ∏ i : Fin m, (A (τ i) (f i) * A (σ i) (f i)) := by
      intro f
      rw [sq, Matrix.det_apply, sum_mul]
      refine sum_congr rfl fun τ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Matrix.submatrix_apply, id, Units.smul_def, zsmul_eq_mul, prod_mul_distrib]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
  rw [hsum]
  have hinner : ∀ τ : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
          ∑ f : Fin m → ι, ∏ i : Fin m, (A (τ i) (f i) * A (σ i) (f i)) =
      (A * Aᵀ).det := by
    intro τ
    -- Reindex `σ = π * τ`
    have hre : ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
          ∑ f : Fin m → ι, ∏ i : Fin m, (A (τ i) (f i) * A (σ i) (f i)) =
        ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℝ) *
          ∑ f : Fin m → ι, ∏ j : Fin m, (A j (f j) * A (π j) (f j)) := by
      refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
      change ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
          ∑ f : Fin m → ι, ∏ i : Fin m, (A (τ i) (f i) * A (σ i) (f i)) =
        (Equiv.Perm.sign (σ * τ⁻¹) : ℝ) *
          ∑ f : Fin m → ι, ∏ j : Fin m, (A j (f j) * A ((σ * τ⁻¹) j) (f j))
      have hsgn : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ) =
          (Equiv.Perm.sign (σ * τ⁻¹) : ℝ) := by
        rw [map_mul, map_inv, Units.val_mul]
        have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [hinv]; push_cast; ring
      rw [hsgn]
      congr 1
      -- Reindex `f ↦ f ∘ τ⁻¹`
      refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl ι)) _ _ fun f => ?_
      refine Fintype.prod_equiv τ _ _ fun i => ?_
      simp [Equiv.arrowCongr_apply]
    rw [hre, Matrix.det_apply]
    refine sum_congr rfl fun π _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    have hps := (Fintype.prod_sum (fun (j : Fin m) (x : ι) => A j x * A (π j) x)).symm
    rw [hps]
    refine prod_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl fun x _ => mul_comm _ _
  simp_rw [hinner, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The positive integer site index `n + 1` of a column/row index `x : Fin N ⊕ Fin N`. -/
def siteIdx {N : ℕ} : Fin N ⊕ Fin N → ℕ
  | Sum.inl n => (n : ℕ) + 1
  | Sum.inr n => (n : ℕ) + 1

theorem sum_inv_siteIdx_sq_le (N : ℕ) :
    ∑ x : Fin N ⊕ Fin N, ((siteIdx x : ℝ) ^ 2)⁻¹ ≤ 4 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∀ M : ℕ, ∑ n ∈ range M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    intro M
    cases M with
    | zero => simp
    | succ M' =>
      have htele : ∀ k : ℕ, ∑ n ∈ range (k + 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          2 - 1 / ((k : ℝ) + 1) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [sum_range_succ]
          have hstep : (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
            have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            push_cast
            rw [← one_div, div_sub_div _ _ h1.ne' (by linarith : (k : ℝ) + 1 + 1 ≠ 0)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
      have := htele M'
      have hpos : (0 : ℝ) ≤ 1 / ((M' : ℝ) + 1) := by positivity
      linarith
  have h2 : ∑ n : Fin N, ((((n : ℕ) + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) N]
    exact h1 N
  simp only [siteIdx]
  linarith

theorem sqrt_det_mul_transpose_le_of_bound {m N : ℕ}
    (A : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ f : Fin m → Fin N ⊕ Fin N, Function.Injective f →
      (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |(A.submatrix id f).det| ≤ M) :
    Real.sqrt (A * Aᵀ).det ≤ 2 ^ m * M := by
  have hcb := det_mul_transpose_eq_inv_fact_sum_sq A
  have hsum_le : ∑ f : Fin m → Fin N ⊕ Fin N, (A.submatrix id f).det ^ 2 ≤
      4 ^ m * M ^ 2 := by
    have hterm : ∀ f : Fin m → Fin N ⊕ Fin N,
        (A.submatrix id f).det ^ 2 ≤ (∏ i : Fin m, ((siteIdx (f i) : ℝ) ^ 2)⁻¹) * M ^ 2 := by
      intro f
      by_cases hf : Function.Injective f
      · have h1 := hbd f hf
        have hprod_pos : 0 < ∏ i : Fin m, (siteIdx (f i) : ℝ) := by
          refine prod_pos fun i _ => ?_
          cases f i <;> (simp only [siteIdx]; positivity)
        have hsq : (∏ i : Fin m, (siteIdx (f i) : ℝ)) ^ 2 * (A.submatrix id f).det ^ 2 ≤ M ^ 2 := by
          have h2 := mul_self_le_mul_self (mul_nonneg hprod_pos.le (abs_nonneg _)) h1
          have hl : (∏ i : Fin m, (siteIdx (f i) : ℝ)) ^ 2 * (A.submatrix id f).det ^ 2 =
              ((∏ i : Fin m, (siteIdx (f i) : ℝ)) * |(A.submatrix id f).det|) *
              ((∏ i : Fin m, (siteIdx (f i) : ℝ)) * |(A.submatrix id f).det|) := by
            rw [← sq_abs (A.submatrix id f).det, sq, sq]; ring
          rw [hl, sq]; exact h2
        have hinv : (∏ i : Fin m, ((siteIdx (f i) : ℝ) ^ 2)⁻¹) =
            ((∏ i : Fin m, (siteIdx (f i) : ℝ)) ^ 2)⁻¹ := by
          rw [← prod_pow, prod_inv_distrib]
        rw [hinv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      · have hdet0 : (A.submatrix id f).det = 0 := by
          rw [Function.Injective] at hf
          push Not at hf
          obtain ⟨i, j, hij, hne⟩ := hf
          exact Matrix.det_zero_of_column_eq hne fun r => by simp [hij]
        rw [hdet0, zero_pow (by norm_num)]
        exact mul_nonneg (prod_nonneg fun i _ => by positivity) (sq_nonneg _)
    calc ∑ f : Fin m → Fin N ⊕ Fin N, (A.submatrix id f).det ^ 2
        ≤ ∑ f : Fin m → Fin N ⊕ Fin N, (∏ i : Fin m, ((siteIdx (f i) : ℝ) ^ 2)⁻¹) * M ^ 2 :=
          sum_le_sum fun f _ => hterm f
      _ = (∑ f : Fin m → Fin N ⊕ Fin N, ∏ i : Fin m, ((siteIdx (f i) : ℝ) ^ 2)⁻¹) * M ^ 2 :=
          (sum_mul _ _ _).symm
      _ = (∑ x : Fin N ⊕ Fin N, ((siteIdx x : ℝ) ^ 2)⁻¹) ^ m * M ^ 2 := by
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Fin N ⊕ Fin N) => ((siteIdx x : ℝ) ^ 2)⁻¹),
            prod_const, card_univ, Fintype.card_fin]
      _ ≤ 4 ^ m * M ^ 2 := by
          gcongr
          exact sum_inv_siteIdx_sq_le N
  have hdet_le : (A * Aᵀ).det ≤ (2 ^ m * M) ^ 2 := by
    rw [hcb]
    have hfac : ((m.factorial : ℝ)⁻¹) ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast Nat.factorial_pos m
    calc ((m.factorial : ℝ)⁻¹) * ∑ f : Fin m → Fin N ⊕ Fin N, (A.submatrix id f).det ^ 2
        ≤ 1 * (4 ^ m * M ^ 2) :=
          mul_le_mul hfac hsum_le (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = (2 ^ m * M) ^ 2 := by
          rw [one_mul, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) hM)]
  exact Real.sqrt_le_sqrt hdet_le

/-- **Lemma 4.1 (at `α = 2`)**: uniform supremum bound on `|det ℋ^{(K)}_m(X_true)|` over all
injective `f : Fin m → Fin N ⊕ Fin N`. -/
theorem abs_det_Hmat_le {m K : ℕ} (hmK : m < K) (c₁ c₂ c₃ : ℤ) {MW MB : ℝ}
    (hMW : 0 ≤ MW) (hMB : 0 ≤ MB)
    (hW : ∀ N : ℕ, ∀ f : Fin m → Fin N ⊕ Fin N, Function.Injective f →
      (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Wmat m K N).submatrix id f).det| ≤ MW)
    (hB : ∀ N : ℕ, ∀ f : Fin m → Fin N ⊕ Fin N, Function.Injective f →
      (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Bmat m N).submatrix f id).det| ≤ MB) :
    |(Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃)).det| ≤
      (4 * CK c₁ c₂ c₃) ^ m * MW * MB := by
  have ht := (tendsto_det_WKB hmK c₁ c₂ c₃).abs
  refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
  have h1 := abs_det_WKB_le (Wmat m K N) (Kmat c₁ c₂ c₃ N) (Bmat m N)
    (CK_nonneg c₁ c₂ c₃) (Kmat_op_bound c₁ c₂ c₃ N)
  have h2 := sqrt_det_mul_transpose_le_of_bound (Wmat m K N) hMW (hW N)
  have h3 : Real.sqrt ((Bmat m N)ᵀ * Bmat m N).det ≤ 2 ^ m * MB := by
    have := sqrt_det_mul_transpose_le_of_bound (Bmat m N)ᵀ hMB fun f hf => by
      have heq : ((Bmat m N)ᵀ.submatrix id f).det = ((Bmat m N).submatrix f id).det := by
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
      rw [heq]
      exact hB N f hf
    simpa [Matrix.transpose_transpose] using this
  have hCK : 0 ≤ CK c₁ c₂ c₃ ^ m := pow_nonneg (CK_nonneg c₁ c₂ c₃) m
  calc |(Wmat m K N * Kmat c₁ c₂ c₃ N * Bmat m N).det|
      ≤ CK c₁ c₂ c₃ ^ m * Real.sqrt (Wmat m K N * (Wmat m K N)ᵀ).det *
          Real.sqrt ((Bmat m N)ᵀ * Bmat m N).det := h1
    _ ≤ CK c₁ c₂ c₃ ^ m * (2 ^ m * MW) * (2 ^ m * MB) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hCK) h3 (Real.sqrt_nonneg _)
          (mul_nonneg hCK (mul_nonneg (by positivity) hMW))
    _ = (4 * CK c₁ c₂ c₃) ^ m * MW * MB := by
        rw [mul_pow, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by
          rw [← mul_pow]; norm_num]
        ring

end FourNum.LogGas
