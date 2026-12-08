module

public import HexagonProofs.FourNum.FrostMain
public import HexagonProofs.FourNum.LogGasVandermonde
public import HexagonProofs.FourNum.LogGasSmear

@[expose] public section

/-!
# Log-gas reduction, part 5: proof of `LogGasBound` and unconditional `AnalyticBound`

This file combines the four preceding `LogGas*` modules to discharge `FourNum.LogGasBound`
(Lemmas 4.1 + 4.2 of the paper) for every shape `s` with `0 < s.m0 < s.K0`, and thereby
proves `AnalyticBound shape67 (-1448 / 1000)` and `AnalyticBound shape78 (-1417 / 1000)`
unconditionally.

The only remaining hypothesis for the qualitative linear independence of
`{1, log 2, (log 2)², π²}` over `ℚ` is `DenomBound` (Lemmas 3.1 + 3.3), packaged as
`Phase1InputsD` and used in `linearIndependent_of_D`.
-/

open Real Set Filter Finset
open FourNum.Frost FourNum.LogGas

namespace FourNum

namespace LogGas

private lemma card_lt_pairs_le (m : ℕ) (n : Fin m → ℕ) :
    ((∑ j : Fin m, (univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 := by
  have h1 : ∀ j : Fin m,
      (univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card ≤
        (univ.filter fun j' : Fin m => j < j').card :=
    fun j => Finset.card_le_card fun j' hj' => by
      simp only [mem_filter, Finset.mem_univ, true_and] at hj' ⊢; exact hj'.1
  have h2 : ∑ j : Fin m, (univ.filter fun j' : Fin m => j < j').card = m * (m - 1) / 2 := by
    have hcard : ∀ j : Fin m, (univ.filter fun j' : Fin m => j < j').card = m - 1 - (j : ℕ) := by
      intro j
      have hbij : (univ.filter fun j' : Fin m => j < j').card = (Finset.Ioo (j : ℕ) m).card := by
        refine Finset.card_bij (fun j' _ => (j' : ℕ))
          (fun j' hj' => Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (mem_filter.mp hj').2, j'.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
            mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]
      omega
    have hsum : 2 * ∑ j : Fin m, (univ.filter fun j' : Fin m => j < j').card = m * (m - 1) := by
      have hdisj : ∑ j : Fin m, ((univ.filter fun j' : Fin m => j < j').card +
          (univ.filter fun j' : Fin m => j' < j).card) = m * (m - 1) := by
        have heach : ∀ j : Fin m, (univ.filter fun j' : Fin m => j < j').card +
            (univ.filter fun j' : Fin m => j' < j).card = m - 1 := by
          intro j
          rw [← Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_filter]; intro j' _ h1 h2; exact lt_asymm h1 h2)]
          have hun : (univ.filter fun j' : Fin m => j < j') ∪
              (univ.filter fun j' : Fin m => j' < j) = univ.erase j := by
            ext j'; simp only [Finset.mem_union, mem_filter, Finset.mem_univ, true_and, mem_erase, and_true]
            constructor
            · rintro (h | h)
              · exact h.ne'
              · exact h.ne
            · intro hne; exact (lt_or_gt_of_ne hne).symm
          rw [hun, card_erase_of_mem (Finset.mem_univ j), card_univ, Fintype.card_fin]
        simp_rw [heach, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have hswap : ∑ j : Fin m, (univ.filter fun j' : Fin m => j' < j).card =
          ∑ j : Fin m, (univ.filter fun j' : Fin m => j < j').card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      rw [sum_add_distrib, hswap] at hdisj
      omega
    omega
  have hnat : 2 * ∑ j : Fin m, (univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card ≤ m * m := by
    have hle := sum_le_sum (s := univ) fun j _ => h1 j
    have : 2 * (m * (m - 1) / 2) ≤ m * m := by
      have := Nat.mul_div_le (m * (m - 1)) 2
      have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      omega
    omega
  have hreal : (2 : ℝ) * ((∑ j : Fin m, (univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card : ℕ) : ℝ) ≤
      (m : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hnat
  linarith

private lemma cap2_of_injective {m N : ℕ} (f : Fin m → Fin N ⊕ Fin N) (hf : Function.Injective f) :
    ∀ a : ℕ, (univ.filter fun j : Fin m => siteIdx (f j) = a).card ≤ 2 := by
  intro a
  let side : Fin m → Bool := fun j => match f j with | Sum.inl _ => false | Sum.inr _ => true
  have hinj : Set.InjOn side (univ.filter fun j : Fin m => siteIdx (f j) = a) := by
    intro j₁ hj₁ j₂ hj₂ hside
    have ha1 : siteIdx (f j₁) = a := (mem_filter.mp hj₁).2
    have ha2 : siteIdx (f j₂) = a := (mem_filter.mp hj₂).2
    apply hf
    cases hf1 : f j₁ <;> cases hf2 : f j₂ <;> simp only [side, hf1, hf2] at hside
    · simp only [siteIdx, hf1, hf2] at ha1 ha2
      exact congrArg Sum.inl (Fin.ext (by omega))
    · cases hside
    · cases hside
    · simp only [siteIdx, hf1, hf2] at ha1 ha2
      exact congrArg Sum.inr (Fin.ext (by omega))
  calc (univ.filter fun j : Fin m => siteIdx (f j) = a).card
      = ((univ.filter fun j : Fin m => siteIdx (f j) = a).image side).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset Bool).card := Finset.card_le_card (subset_univ _)
    _ = 2 := by decide

private lemma VW_ge_kappa_log {κ y : ℝ} (hκ : 0 ≤ κ) (hy : 1 ≤ y) :
    κ * log y - κ ≤ VW κ y := by
  unfold VW
  have hy0 : 0 < y := by linarith
  have hle : log y ≤ log (y + κ) := log_le_log hy0 (by linarith)
  have h1 : y * log y ≤ y * log (y + κ) := mul_le_mul_of_nonneg_left hle hy0.le
  have h2 : κ * log y ≤ κ * log (y + κ) := mul_le_mul_of_nonneg_left hle hκ
  nlinarith

private lemma exists_Rbig_VW {κ : ℝ} (hκ : 1 < κ) (ρ : StepDensity) (hρ : ρ.IsProb) (μ : ℝ) :
    ∃ Rbig : ℝ, 1 ≤ Rbig ∧ ∀ m : ℕ, 2 / (κ - 1) ≤ (m : ℝ) →
      ∀ y : ℝ, Rbig ≤ y → ρ.pot y + (1 / (m : ℝ)) * log y - VW κ y - μ ≤ 0 := by
  let δ : ℝ := (κ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let Rbig : ℝ := max (max (ρ.x ρ.N) 1) (exp (max (κ - μ) 0 / δ))
  refine ⟨Rbig, le_trans (le_max_right _ _) (le_max_left _ _), fun m hm y hy => ?_⟩
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (div_pos (by norm_num) (by linarith)) hm
  have h1m : 1 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm_pos]
    have h2 := (div_le_iff₀ (show 0 < κ - 1 by linarith)).mp hm
    dsimp [δ]; linarith
  have hy1 : 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyN : ρ.x ρ.N ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyE : exp (max (κ - μ) 0 / δ) ≤ y := le_trans (le_max_right _ _) hy
  have hpot : ρ.pot y ≤ log y := StepDensity.pot_le_log hρ hyN hy1
  have hVW : κ * log y - κ ≤ VW κ y := VW_ge_kappa_log (by linarith) hy1
  have hlog_ge : max (κ - μ) 0 / δ ≤ log y := by
    rw [← log_exp (max (κ - μ) 0 / δ)]
    exact log_le_log (exp_pos _) hyE
  have hlog_nn : 0 ≤ log y := log_nonneg hy1
  have h1m_log : (1 / (m : ℝ)) * log y ≤ δ * log y := mul_le_mul_of_nonneg_right h1m hlog_nn
  have hδlog : max (κ - μ) 0 ≤ δ * log y := by linarith [(div_le_iff₀ hδ).mp hlog_ge]
  have hkm : κ - μ ≤ δ * log y := le_trans (le_max_left _ _) hδlog
  dsimp [δ] at h1m_log hkm
  linarith

private lemma exists_Rbig_VB (ρ : StepDensity) (hρ : ρ.IsProb) (μ : ℝ) :
    ∃ Rbig : ℝ, 1 ≤ Rbig ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ y : ℝ, Rbig ≤ y → ρ.pot y + (1 / (m : ℝ)) * log y - VB y - μ ≤ 0 := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let c : ℝ := log 2 / 4
  have hc : 0 < c := by positivity
  let A : ℝ := max (-2 * log c - 2 - μ) 0
  let Rbig : ℝ := max (max (ρ.x ρ.N) 1) (A / (log 2 / 2))
  refine ⟨Rbig, le_trans (le_max_right _ _) (le_max_left _ _), fun m hm y hy => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy1 : 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyN : ρ.x ρ.N ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyA : A / (log 2 / 2) ≤ y := le_trans (le_max_right _ _) hy
  have hpot : ρ.pot y ≤ log y := StepDensity.pot_le_log hρ hyN hy1
  have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm1
  have hlog_nn : 0 ≤ log y := log_nonneg hy1
  have hlog_ub : log y ≤ c * y - log c - 1 := by
    have hcy := log_le_sub_one_of_pos (mul_pos hc (show 0 < y by linarith))
    rw [log_mul hc.ne' (show y ≠ 0 by linarith)] at hcy
    linarith
  have hAy : A ≤ (log 2 / 2) * y := by
    have := (div_le_iff₀ (show 0 < log 2 / 2 by positivity)).mp hyA
    linarith
  have hA_ge : -2 * log c - 2 - μ ≤ A := le_max_left _ _
  unfold VB
  dsimp [c] at hlog_ub
  nlinarith

end LogGas

set_option maxHeartbeats 400000 in
/-- **Lemmas 4.1 + 4.2** (proved unconditionally for all step densities and all shapes
`0 < s.m0 < s.K0`). -/
theorem logGasBound (s : Shape) (hm0 : 0 < s.m0) (hmK0 : s.m0 < s.K0) : LogGasBound s := by
  intro ρW ρB μW μB hρW hρB hintW hintB c₁ c₂ c₃ ε hε
  set κ : ℝ := (s.K0 : ℝ) / s.m0 with hκ_def
  have hm0R : (0 : ℝ) < s.m0 := Nat.cast_pos.mpr hm0
  have hκ1 : 1 < κ := by rw [hκ_def, one_lt_div hm0R]; exact_mod_cast hmK0
  obtain ⟨RbigW, hRbigW1, htailW⟩ := LogGas.exists_Rbig_VW hκ1 ρW hρW μW
  obtain ⟨RbigB, hRbigB1, htailB⟩ := LogGas.exists_Rbig_VB ρB hρB μB
  set E : ℝ := Gq κ - Gq (κ - 1) + ρW.D2 (VW κ) μW + 3 / 4 + ρB.D2 VB μB
  set cCK : ℝ := log (max (4 * CK c₁ c₂ c₃) 1)
  set C0 : ℝ := cCK + log 2 + log RbigW + log 2 + 6 + log RbigB + log 2 + 6 + 1 + 1
  -- Elementary bound `10 * log (κ * m + 1) ≤ (ε / 2) * m + C1`
  set a : ℝ := ε / (20 * (κ + 1))
  have ha : 0 < a := by positivity
  set C1 : ℝ := max (10 * (a - log a) + C0) 0
  -- Choose `P0 : ℕ` so that for all `p ≥ P0`, `m = s.m0 * p` satisfies `m ≥ 2/(κ-1)` and error ≤ `ε m²`.
  obtain ⟨P0, hP0⟩ := exists_nat_gt (max (2 / (κ - 1)) (max (4 * C1 / ε + 4 / ε + 1) 1))
  refine eventually_atTop.mpr ⟨P0, fun p hp _hprime => ?_⟩
  have hp_gt : max (2 / (κ - 1)) (max (4 * C1 / ε + 4 / ε + 1) 1) < (p : ℝ) :=
    lt_of_lt_of_le hP0 (Nat.cast_le.mpr hp)
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp_gt
    have : 1 < p := by exact_mod_cast this
    omega
  set m : ℕ := s.m0 * p
  set K : ℕ := s.K0 * p
  have hm_pos : 0 < m := Nat.mul_pos hm0 (by omega)
  have hmK : m < K := Nat.mul_lt_mul_of_pos_right hmK0 (by omega)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hKm : (K : ℝ) / m = κ := by
    dsimp [K, m]; rw [hκ_def]; push_cast; field_simp [hpR.ne', hm0R.ne']
  have hm_ge_p : (p : ℝ) ≤ m := by
    have : p ≤ s.m0 * p := Nat.le_mul_of_pos_left p hm0
    exact_mod_cast this
  have hm_ge_κ : 2 / (κ - 1) ≤ (m : ℝ) :=
    le_trans (le_trans (le_max_left _ _) hp_gt.le) hm_ge_p
  -- Define `MW` and `MB`
  set errW : ℝ := (m : ℝ) * (log (2 * (m : ℝ) * ((K : ℝ) + 1)) + 2 * log m + log RbigW + log 2 + 6)
  set errB : ℝ := (m : ℝ) * (4 * log m + log RbigB + log 2 + 6) + 1
  set MW : ℝ := exp ((1 / 2 - κ) * (m : ℝ) ^ 2 * log m + (m : ℝ) ^ 2 * ρW.D2 (VW κ) μW + errW)
  set MB : ℝ := exp ((3 / 4) * (m : ℝ) ^ 2 + (m : ℝ) ^ 2 * ρB.D2 VB μB + errB)
  -- Verify `hW` for `abs_det_Hmat_le`
  have hW : ∀ N : ℕ, ∀ f : Fin m → Fin N ⊕ Fin N, Function.Injective f →
      (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Wmat m K N).submatrix id f).det| ≤ MW := by
    intro N f hf
    let n : Fin m → ℕ := fun j => siteIdx (f j)
    have hn_pos : ∀ j : Fin m, 1 ≤ n j := fun j => by
      dsimp [n]; cases f j <;> (simp only [siteIdx]; omega)
    have hcap2 : ∀ a : ℕ, (univ.filter fun j : Fin m => n j = a).card ≤ 2 :=
      LogGas.cap2_of_injective f hf
    have hvand := abs_det_Wmat_submatrix_le (m := m) (K := K) (N := N) f
    have hp1 : 0 < (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m := by positivity
    have hp2 : 0 < ∏ j : Fin m, (n j : ℝ) :=
      prod_pos fun j _ => by exact_mod_cast (show 0 < n j by have := hn_pos j; omega)
    have hp3 : 0 < ∏ j : Fin m, (Dpoly K (n j : ℝ))⁻¹ :=
      prod_pos fun j _ => inv_pos.mpr (Dpoly_pos (Nat.cast_nonneg _))
    have hp4 : 0 < ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        |(n j' : ℝ) - (n j : ℝ)| :=
      prod_pos fun j _ => prod_pos fun j' hj' => abs_pos.mpr (sub_ne_zero.mpr (by
        have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
        exact fun h => hne (Nat.cast_injective h.symm)))
    have hprod_pos : 0 < (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
        (∏ j : Fin m, (n j : ℝ)) *
        (∏ j : Fin m, (Dpoly K (n j : ℝ))⁻¹) *
        ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)| :=
      mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4
    have h1 : (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Wmat m K N).submatrix id f).det| ≤
        (2 * (m : ℝ) * ((K : ℝ) + 1)) ^ m *
          (∏ j : Fin m, (n j : ℝ)) *
          (∏ j : Fin m, (Dpoly K (n j : ℝ))⁻¹) *
          ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            |(n j' : ℝ) - (n j : ℝ)| := by
      have hnn : 0 ≤ ∏ i : Fin m, (n i : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hvand hnn
      exact this.trans (le_of_eq (by ring))
    refine h1.trans ?_
    rw [← exp_log hprod_pos]
    refine exp_le_exp.mpr ?_
    rw [log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
      log_mul (mul_pos hp1 hp2).ne' hp3.ne',
      log_mul hp1.ne' hp2.ne', log_pow,
      log_prod (fun j _ => by exact_mod_cast (show n j ≠ 0 by have := hn_pos j; omega)),
      log_prod (fun j _ => inv_ne_zero (Dpoly_pos (Nat.cast_nonneg _)).ne'),
      log_prod (fun j _ => (prod_pos fun j' hj' => abs_pos.mpr (sub_ne_zero.mpr (by
        have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
        exact fun h => hne (Nat.cast_injective h.symm)))).ne')]
    have hlogD : ∑ j : Fin m, log (Dpoly K (n j : ℝ))⁻¹ ≤
        -(K : ℝ) * (m : ℝ) * log m - (m : ℝ) * ∑ j : Fin m, VW κ ((n j : ℝ) / m) := by
      have hterm : ∀ j : Fin m, log (Dpoly K (n j : ℝ))⁻¹ ≤
          -(K : ℝ) * log m - (m : ℝ) * VW κ ((n j : ℝ) / m) := fun j => by
        rw [log_inv, ← hKm]; exact neg_log_Dpoly_le hm_pos (hn_pos j)
      calc ∑ j : Fin m, log (Dpoly K (n j : ℝ))⁻¹
          ≤ ∑ j : Fin m, (-(K : ℝ) * log m - (m : ℝ) * VW κ ((n j : ℝ) / m)) :=
            sum_le_sum fun j _ => hterm j
        _ = (m : ℝ) * (-(K : ℝ) * log m) - (m : ℝ) * ∑ j : Fin m, VW κ ((n j : ℝ) / m) := by
            rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
        _ = _ := by ring
    have hlogP : ∑ j : Fin m, log (∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)|) ≤
        (1 / 2) * (m : ℝ) ^ 2 * log m +
        ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
      have hterm : ∀ j : Fin m,
          log (∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            |(n j' : ℝ) - (n j : ℝ)|) =
          ((univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card : ℝ) * log m +
          ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
        intro j
        rw [log_prod (fun j' hj' => abs_ne_zero.mpr (sub_ne_zero.mpr (by
          have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
          exact fun h => hne (Nat.cast_injective h.symm))))]
        have hpt : ∀ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log |(n j' : ℝ) - (n j : ℝ)| = log m + log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
          intro j' hj'
          have hne : |(n j' : ℝ) - (n j : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (by
            have hne' : n j ≠ n j' := (mem_filter.mp hj').2.2
            exact fun h => hne' (Nat.cast_injective h.symm)))
          rw [log_div hne hmR.ne']; ring
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, nsmul_eq_mul]
      simp_rw [hterm, sum_add_distrib, ← sum_mul]
      have hcard := LogGas.card_lt_pairs_le m n
      rw [Nat.cast_sum] at hcard
      have hlogm_nn : 0 ≤ log m := log_nonneg (by exact_mod_cast hm_pos)
      linarith [mul_le_mul_of_nonneg_right hcard hlogm_nn]
    have hsmear := discrete_logGas_le_D2 hm_pos n hn_pos hcap2 (VW κ) (continuous_VW κ)
      (concave_VW (by linarith)) ρW hρW μW hintW hRbigW1 (htailW m hm_ge_κ)
    have hsmear' := mul_le_mul_of_nonneg_left hsmear (show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity)
    have hKm_mul : -(K : ℝ) * (m : ℝ) * log m = -κ * (m : ℝ) ^ 2 * log m := by
      rw [← hKm]; field_simp [hmR.ne']
    have hlhs_simp : (m : ℝ) ^ 2 * ((1 / ((m : ℝ) ^ 2)) *
        (∑ j : Fin m, log (n j : ℝ) +
          ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) -
          (m : ℝ) * ∑ j : Fin m, VW κ ((n j : ℝ) / m))) =
        ∑ j : Fin m, log (n j : ℝ) +
          ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) -
          (m : ℝ) * ∑ j : Fin m, VW κ ((n j : ℝ) / m) := by field_simp [hmR.ne']
    have hrhs_simp : (m : ℝ) ^ 2 * (ρW.D2 (VW κ) μW + (2 * log m + log RbigW + log 2 + 6) / m) =
        (m : ℝ) ^ 2 * ρW.D2 (VW κ) μW + (m : ℝ) * (2 * log m + log RbigW + log 2 + 6) := by
      field_simp [hmR.ne']
    rw [hlhs_simp, hrhs_simp] at hsmear'
    dsimp only [errW]
    linarith [hlogD, hlogP, hKm_mul, hsmear']
  -- Verify `hB` for `abs_det_Hmat_le`
  have hB : ∀ N : ℕ, ∀ f : Fin m → Fin N ⊕ Fin N, Function.Injective f →
      (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Bmat m N).submatrix f id).det| ≤ MB := by
    intro N f hf
    let n : Fin m → ℕ := fun j => siteIdx (f j)
    have hn_pos : ∀ j : Fin m, 1 ≤ n j := fun j => by
      dsimp [n]; cases f j <;> (simp only [siteIdx]; omega)
    have hcap2 : ∀ a : ℕ, (univ.filter fun j : Fin m => n j = a).card ≤ 2 :=
      LogGas.cap2_of_injective f hf
    have hvand := abs_det_Bmat_submatrix_le (m := m) (N := N) f hf
    have hp1 : 0 < (m : ℝ) ^ m := by positivity
    have hp2 : 0 < ∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹) :=
      prod_pos fun k _ => inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (k : ℕ))
    have hp3 : 0 < ∏ j : Fin m, (n j : ℝ) :=
      prod_pos fun j _ => by exact_mod_cast (show 0 < n j by have := hn_pos j; omega)
    have hp4 : 0 < ∏ j : Fin m, (2 : ℝ)⁻¹ ^ (n j) := prod_pos fun j _ => by positivity
    have hp5 : 0 < ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
        |(n j' : ℝ) - (n j : ℝ)| :=
      prod_pos fun j _ => prod_pos fun j' hj' => abs_pos.mpr (sub_ne_zero.mpr (by
        have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
        exact fun h => hne (Nat.cast_injective h.symm)))
    have hprod_pos : 0 < (m : ℝ) ^ m *
        (∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹)) *
        (∏ j : Fin m, (n j : ℝ)) *
        (∏ j : Fin m, (2 : ℝ)⁻¹ ^ (n j)) *
        ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)| :=
      mul_pos (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4) hp5
    have h1 : (∏ i : Fin m, (siteIdx (f i) : ℝ)) * |((Bmat m N).submatrix f id).det| ≤
        (m : ℝ) ^ m *
          (∏ k : Fin m, (((k : ℕ).factorial : ℝ)⁻¹)) *
          (∏ j : Fin m, (n j : ℝ)) *
          (∏ j : Fin m, (2 : ℝ)⁻¹ ^ (n j)) *
          ∏ j : Fin m, ∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            |(n j' : ℝ) - (n j : ℝ)| := by
      have hnn : 0 ≤ ∏ i : Fin m, (n i : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hvand hnn
      exact this.trans (le_of_eq (by ring))
    refine h1.trans ?_
    rw [← exp_log hprod_pos]
    refine exp_le_exp.mpr ?_
    rw [log_mul (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4).ne' hp5.ne',
      log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
      log_mul (mul_pos hp1 hp2).ne' hp3.ne',
      log_mul hp1.ne' hp2.ne', log_pow,
      log_prod (fun k _ => inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k : ℕ))),
      log_prod (fun j _ => by exact_mod_cast (show n j ≠ 0 by have := hn_pos j; omega)),
      log_prod (fun j _ => by positivity),
      log_prod (fun j _ => (prod_pos fun j' hj' => abs_pos.mpr (sub_ne_zero.mpr (by
        have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
        exact fun h => hne (Nat.cast_injective h.symm)))).ne')]
    have hlogF : ∑ k : Fin m, log (((k : ℕ).factorial : ℝ)⁻¹) ≤
        -(1 / 2) * (m : ℝ) ^ 2 * log m + (3 / 4) * (m : ℝ) ^ 2 + (m : ℝ) * log m + 1 := by
      simp_rw [log_inv, sum_neg_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun k => log (k.factorial : ℝ)) m]
      exact neg_sum_log_fact_le hm_pos
    have hlog2 : ∑ j : Fin m, log ((2 : ℝ)⁻¹ ^ (n j)) =
        -(m : ℝ) * ∑ j : Fin m, VB ((n j : ℝ) / m) := by
      rw [neg_mul, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [log_pow, log_inv]; unfold VB; field_simp [hmR.ne']
    have hlogP : ∑ j : Fin m, log (∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          |(n j' : ℝ) - (n j : ℝ)|) ≤
        (1 / 2) * (m : ℝ) ^ 2 * log m +
        ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
          log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
      have hterm : ∀ j : Fin m,
          log (∏ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            |(n j' : ℝ) - (n j : ℝ)|) =
          ((univ.filter fun j' : Fin m => j < j' ∧ n j ≠ n j').card : ℝ) * log m +
          ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
        intro j
        rw [log_prod (fun j' hj' => abs_ne_zero.mpr (sub_ne_zero.mpr (by
          have hne : n j ≠ n j' := (mem_filter.mp hj').2.2
          exact fun h => hne (Nat.cast_injective h.symm))))]
        have hpt : ∀ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log |(n j' : ℝ) - (n j : ℝ)| = log m + log (|(n j' : ℝ) - (n j : ℝ)| / m) := by
          intro j' hj'
          have hne : |(n j' : ℝ) - (n j : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (by
            have hne' : n j ≠ n j' := (mem_filter.mp hj').2.2
            exact fun h => hne' (Nat.cast_injective h.symm)))
          rw [log_div hne hmR.ne']; ring
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, nsmul_eq_mul]
      simp_rw [hterm, sum_add_distrib, ← sum_mul]
      have hcard := LogGas.card_lt_pairs_le m n
      rw [Nat.cast_sum] at hcard
      have hlogm_nn : 0 ≤ log m := log_nonneg (by exact_mod_cast hm_pos)
      linarith [mul_le_mul_of_nonneg_right hcard hlogm_nn]
    have hsmear := discrete_logGas_le_D2 hm_pos n hn_pos hcap2 VB continuous_VB concave_VB
      ρB hρB μB hintB hRbigB1 (htailB m hm_pos)
    have hsmear' := mul_le_mul_of_nonneg_left hsmear (show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity)
    have hlhs_simp : (m : ℝ) ^ 2 * ((1 / ((m : ℝ) ^ 2)) *
        (∑ j : Fin m, log (n j : ℝ) +
          ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) -
          (m : ℝ) * ∑ j : Fin m, VB ((n j : ℝ) / m))) =
        ∑ j : Fin m, log (n j : ℝ) +
          ∑ j : Fin m, ∑ j' ∈ univ.filter (fun j' : Fin m => j < j' ∧ n j ≠ n j'),
            log (|(n j' : ℝ) - (n j : ℝ)| / m) -
          (m : ℝ) * ∑ j : Fin m, VB ((n j : ℝ) / m) := by field_simp [hmR.ne']
    have hrhs_simp : (m : ℝ) ^ 2 * (ρB.D2 VB μB + (2 * log m + log RbigB + log 2 + 6) / m) =
        (m : ℝ) ^ 2 * ρB.D2 VB μB + (m : ℝ) * (2 * log m + log RbigB + log 2 + 6) := by
      field_simp [hmR.ne']
    rw [hlhs_simp, hrhs_simp] at hsmear'
    dsimp only [errB]
    linarith [hlogF, hlog2, hlogP, hsmear']
  -- Combine `abs_det_Nmat_eq`, `abs_det_Hmat_le`, and factorial bound `sum_log_fact_shift_le`
  have hN_eq : |Ndet m K c₁ c₂ c₃ (Xtrue c₁ c₂ c₃)| =
      (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) *
        |(Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃)).det| := by
    unfold Ndet
    exact abs_det_Nmat_eq hmK.le (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) (Xtrue c₁ c₂ c₃)
  have hH_le := abs_det_Hmat_le hmK c₁ c₂ c₃ (exp_pos _).le (exp_pos _).le hW hB
  have hfac_le : (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) ≤
      exp ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
        (m : ℝ) * (log ((K : ℝ) + 1) + 1)) := by
    have hpos : 0 < ∏ j ∈ range m, (((j + (K - m)).factorial : ℝ)) :=
      prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
    rw [← exp_log hpos]
    refine exp_le_exp.mpr ?_
    rw [log_prod (fun j _ => by exact_mod_cast Nat.factorial_ne_zero _), ← hKm]
    exact sum_log_fact_shift_le hm_pos hmK
  have hCK_le : (4 * CK c₁ c₂ c₃) ^ m ≤ exp ((m : ℝ) * cCK) := by
    have h1 : 4 * CK c₁ c₂ c₃ ≤ max (4 * CK c₁ c₂ c₃) 1 := le_max_left _ _
    have h2 : (4 * CK c₁ c₂ c₃) ^ m ≤ (max (4 * CK c₁ c₂ c₃) 1) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (CK_nonneg c₁ c₂ c₃)) h1 m
    have h3 : (max (4 * CK c₁ c₂ c₃) 1) ^ m = exp ((m : ℝ) * cCK) := by
      have hpos : 0 < max (4 * CK c₁ c₂ c₃) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [← exp_log (pow_pos hpos m), log_pow]
    linarith
  have hprod_bound : |Ndet m K c₁ c₂ c₃ (Xtrue c₁ c₂ c₃)| ≤
      exp ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
          (m : ℝ) * (log ((K : ℝ) + 1) + 1)) *
        exp ((m : ℝ) * cCK) * MW * MB := by
    rw [hN_eq]
    have hfac_nn : 0 ≤ ∏ j ∈ range m, (((j + (K - m)).factorial : ℝ)) :=
      prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hA1 : (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) *
        |(Hmat (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) m K (Xtrue c₁ c₂ c₃)).det| ≤
        (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) *
          ((4 * CK c₁ c₂ c₃) ^ m * MW * MB) :=
      mul_le_mul_of_nonneg_left hH_le hfac_nn
    have hA2 : (∏ j ∈ range m, (((j + (K - m)).factorial : ℝ))) *
        ((4 * CK c₁ c₂ c₃) ^ m * MW * MB) ≤
        exp ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
          (m : ℝ) * (log ((K : ℝ) + 1) + 1)) * (exp ((m : ℝ) * cCK) * MW * MB) := by
      have hCK_nn : 0 ≤ (4 * CK c₁ c₂ c₃) ^ m * MW * MB :=
        mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (CK_nonneg c₁ c₂ c₃)) m)
          (exp_pos _).le) (exp_pos _).le
      refine mul_le_mul hfac_le ?_ hCK_nn (exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK_le (exp_pos _).le) (exp_pos _).le
    have hassoc : exp ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
          (m : ℝ) * (log ((K : ℝ) + 1) + 1)) * (exp ((m : ℝ) * cCK) * MW * MB) =
        exp ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
          (m : ℝ) * (log ((K : ℝ) + 1) + 1)) * exp ((m : ℝ) * cCK) * MW * MB := by ring
    linarith only [hA1, hA2, hassoc]
  refine hprod_bound.trans ?_
  dsimp only [MW, MB]
  rw [← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  -- Bound the `O(m log m)` error by `ε * m^2`
  have hlog2mK : log (2 * (m : ℝ) * ((K : ℝ) + 1)) = log 2 + log m + log ((K : ℝ) + 1) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hmR.ne']
  have hlogm_le : log m ≤ log ((K : ℝ) + 1) := by
    have hmK' : (m : ℝ) < (K : ℝ) := by exact_mod_cast hmK
    exact log_le_log hmR (by linarith only [hmK'])
  have hlogK_ub : log ((K : ℝ) + 1) ≤ a * ((K : ℝ) + 1) - log a := by
    have h1 := log_le_sub_one_of_pos (mul_pos ha (show (0 : ℝ) < (K : ℝ) + 1 by positivity))
    rw [log_mul ha.ne' (by positivity)] at h1
    linarith only [h1]
  have hK_eq : (K : ℝ) = κ * (m : ℝ) := by rw [← hKm]; field_simp [hmR.ne']
  have h10log : 10 * log ((K : ℝ) + 1) ≤ (ε / 2) * (m : ℝ) + 10 * (a - log a) := by
    have h1 : 10 * (a * (κ * (m : ℝ) + 1) - log a) =
        (10 * a * κ) * (m : ℝ) + 10 * (a - log a) := by ring
    have h2 : 10 * a * κ ≤ ε / 2 := by
      dsimp [a]
      have hκ_pos : 0 < κ + 1 := by linarith only [hκ1]
      rw [show 10 * (ε / (20 * (κ + 1))) * κ = (ε / 2) * (κ / (κ + 1)) by field_simp [hκ_pos.ne']; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hκ_pos).mpr (by linarith only))
    have h2m : (10 * a * κ) * (m : ℝ) ≤ (ε / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right h2 hmR.le
    rw [hK_eq] at hlogK_ub ⊢
    linarith only [hlogK_ub, h1, h2m]
  have hm_big : 4 * C1 / ε + 4 / ε + 1 ≤ (m : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hp_gt.le hm_ge_p)
  have hC1_le : C1 * (m : ℝ) + 1 ≤ (ε / 2) * (m : ℝ) ^ 2 := by
    have hC1_nn : 0 ≤ C1 := le_max_right _ _
    have h4C1_nn : 0 ≤ 4 * C1 / ε := div_nonneg (mul_nonneg (by norm_num) hC1_nn) hε.le
    have h4_nn : 0 ≤ 4 / ε := div_nonneg (by norm_num) hε.le
    have h1 : 4 * C1 / ε ≤ (m : ℝ) := by linarith only [hm_big, h4_nn]
    have h2 : 4 / ε ≤ (m : ℝ) := by linarith only [hm_big, h4C1_nn]
    have h3 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hA : C1 ≤ (ε / 4) * (m : ℝ) := by
      have := (div_le_iff₀ hε).mp h1; linarith only [this]
    have hB : (1 : ℝ) ≤ (ε / 4) * (m : ℝ) := by
      have := (div_le_iff₀ hε).mp h2; linarith only [this]
    have hA' : C1 * (m : ℝ) ≤ (ε / 4) * (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA hmR.le
      have heq : (ε / 4) * (m : ℝ) * (m : ℝ) = (ε / 4) * (m : ℝ) ^ 2 := by ring
      linarith only [this, heq]
    have hB' : (1 : ℝ) ≤ (ε / 4) * (m : ℝ) ^ 2 := by
      have hB1 := mul_le_mul_of_nonneg_right hB hmR.le
      have heq : (ε / 4) * (m : ℝ) * (m : ℝ) = (ε / 4) * (m : ℝ) ^ 2 := by ring
      linarith only [hB1, h3, heq]
    linarith only [hA', hB']
  have htotal_err : (m : ℝ) * (log ((K : ℝ) + 1) + 1) + (m : ℝ) * cCK + errW + errB ≤
      ε * (m : ℝ) ^ 2 := by
    dsimp only [errW, errB]
    rw [hlog2mK]
    have h1 : (m : ℝ) * (log ((K : ℝ) + 1) + 1) + (m : ℝ) * cCK +
        (m : ℝ) * (log 2 + log m + log ((K : ℝ) + 1) + 2 * log m + log RbigW + log 2 + 6) +
        ((m : ℝ) * (4 * log m + log RbigB + log 2 + 6) + 1) =
        (m : ℝ) * (7 * log m + 2 * log ((K : ℝ) + 1) + C0 - 1) + 1 := by
      dsimp only [C0]; ring
    rw [h1]
    have h2 : 7 * log m + 2 * log ((K : ℝ) + 1) + C0 - 1 ≤
        10 * log ((K : ℝ) + 1) + C0 := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hlogK_nn : 0 ≤ log ((K : ℝ) + 1) := log_nonneg (by linarith only [hK_nn])
      linarith only [hlogm_le, hlogK_nn]
    have h3 : 10 * log ((K : ℝ) + 1) + C0 ≤ (ε / 2) * (m : ℝ) + C1 := by
      have hC1_ge : 10 * (a - log a) + C0 ≤ C1 := le_max_left _ _
      linarith only [h10log, hC1_ge]
    have h4 : (m : ℝ) * (7 * log m + 2 * log ((K : ℝ) + 1) + C0 - 1) ≤
        (m : ℝ) * ((ε / 2) * (m : ℝ) + C1) :=
      mul_le_mul_of_nonneg_left (le_trans h2 h3) hmR.le
    have h5 : (m : ℝ) * ((ε / 2) * (m : ℝ) + C1) = (ε / 2) * (m : ℝ) ^ 2 + C1 * (m : ℝ) := by ring
    linarith only [h4, h5, hC1_le]
  have hcancel :
      ((κ - 1 / 2) * (m : ℝ) ^ 2 * log m + (Gq κ - Gq (κ - 1)) * (m : ℝ) ^ 2 +
        (m : ℝ) * (log ((K : ℝ) + 1) + 1)) +
      (m : ℝ) * cCK +
      ((1 / 2 - κ) * (m : ℝ) ^ 2 * log m + (m : ℝ) ^ 2 * ρW.D2 (VW κ) μW + errW) +
      ((3 / 4) * (m : ℝ) ^ 2 + (m : ℝ) ^ 2 * ρB.D2 VB μB + errB) =
      E * (m : ℝ) ^ 2 + ((m : ℝ) * (log ((K : ℝ) + 1) + 1) + (m : ℝ) * cCK + errW + errB) := by
    dsimp only [E]; ring
  rw [hcancel]
  have hrhs : (E + ε) * (m : ℝ) ^ 2 = E * (m : ℝ) ^ 2 + ε * (m : ℝ) ^ 2 := by ring
  rw [hrhs]
  linarith only [htotal_err]

/-- Unconditional `AnalyticBound` for shape `(6, 7)` (`E = -1.448`). -/
theorem analytic67 : AnalyticBound shape67 (-1448 / 1000) :=
  analytic67_of_logGas (logGasBound shape67 (by decide) (by decide))

/-- Unconditional `AnalyticBound` for shape `(7, 8)` (`E = -1.417`). -/
theorem analytic78 : AnalyticBound shape78 (-1417 / 1000) :=
  analytic78_of_logGas (logGasBound shape78 (by decide) (by decide))

/-- The sole remaining hypothesis for Theorem A(1): the denominator bounds (Lemmas 3.1 + 3.3). -/
structure Phase1InputsD : Prop where
  denom67 : DenomBound shape67 (142846 / 100000)
  denom78 : DenomBound shape78 (139639 / 100000)

/-- **Theorem A(1), qualitative part**, with `NonVanishing`, `LogGasBound`, and the Frostman
certificates all formally proved: `1, log 2, (log 2)², π²` are linearly independent over `ℚ`,
conditional solely on `DenomBound`. -/
theorem linearIndependent_of_D (h : Phase1InputsD) :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] :=
  linearIndependent_of_AB ⟨h.denom67, h.denom78, analytic67, analytic78⟩

end FourNum
