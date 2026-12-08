module

public import Mathlib
public import HexagonProofs.FourNum.FrostForm
public import HexagonProofs.FourNum.FrostD2
public import HexagonProofs.FourNum.FrostPot

@[expose] public section

/-!
# Frostman verifier, part 6: rational certificates

A certificate is a rational step density (grid `pts`, bin masses `masses`), a multiplier `μ` and a
subdivision count `n`. `CertData.total` is a computable rational, and
`CertData.D2_le_total` proves `𝒟₂(V; ρ, μ) ≤ total`; each certificate then needs only one
kernel-checked rational inequality `total ≤ target`.
-/

namespace FourNum.Frost

open Real Finset LForm

structure CertData where
  n : ℕ
  pts : List ℚ
  masses : List ℚ
  mu : ℚ

namespace CertData

variable (C : CertData)

def N : ℕ := C.masses.length
def xq (i : ℕ) : ℚ := C.pts.getD i 0
def dq (i : ℕ) : ℚ := if i < C.N then C.masses.getD i 0 / (C.xq (i + 1) - C.xq i) else 0
def δq (l : ℕ) : ℚ := (if l = 0 then 0 else C.dq (l - 1)) - (if l < C.N then C.dq l else 0)
def hq (i : ℕ) : ℚ := (C.xq (i + 1) - C.xq i) / C.n
def aq (i s : ℕ) : ℚ := C.xq i + s * C.hq i
def mq (i s : ℕ) : ℚ := C.aq i s + C.hq i / 2

/-- The step density described by the certificate. -/
noncomputable def toSD : StepDensity := ⟨C.N, fun i => (C.xq i : ℝ), fun i => (C.dq i : ℝ)⟩

/-- `∑_{k,l} δ_k δ_l G(x_l - x_k)`, whose value is `-I(ρ)`. -/
def energyF : LForm :=
  sumR (C.N + 1) fun k => sumR (C.N + 1) fun l => smul (C.δq k * C.δq l) (GqF (C.xq l - C.xq k))

/-- Row `k` of the energy form. -/
def erow (k : ℕ) : LForm :=
  sumR (C.N + 1) fun l => smul (C.δq k * C.δq l) (GqF (C.xq l - C.xq k))

/-- The local correction `d_i (F(h) - 2F(h/2))`. -/
def locF (i : ℕ) : LForm := smul (C.dq i) (add (FqF (C.hq i)) (smul (-2) (FqF (C.hq i / 2))))

/-- `∑_l δ_l F(x_l - m) + (e - m) · (-∑_l δ_l log|x_l - m|)`, termwise merged. -/
def farF (m e : ℚ) : LForm :=
  sumR (C.N + 1) fun l => ⟨-(C.δq l * (C.xq l - m)), [(C.δq l * (C.xq l - e), C.xq l - m)]⟩

def LaF (Vf : ℚ → LForm) (i s : ℕ) : LForm :=
  add (C.locF i) (add (C.farF (C.mq i s) (C.aq i s)) (add (smul (-1) (Vf (C.aq i s))) (const (-C.mu))))

def LbF (Vf : ℚ → LForm) (i s : ℕ) : LForm :=
  add (C.locF i) (add (C.farF (C.mq i s) (C.aq i s + C.hq i))
    (add (smul (-1) (Vf (C.aq i s + C.hq i))) (const (-C.mu))))

def cellSum (Vf : ℚ → LForm) : ℚ :=
  ((List.range C.N).map fun i => ((List.range C.n).map fun s =>
    C.hq i * (max (C.LaF Vf i s).ub 0 + max (C.LbF Vf i s).ub 0)).sum).sum

/-- The certified upper bound for `𝒟₂`. -/
def total (Vf : ℚ → LForm) : ℚ := (smul (1 / 2) C.energyF).ub + C.mu + C.cellSum Vf

/-! ## Casts -/

@[simp] theorem toSD_N : C.toSD.N = C.N := rfl
@[simp] theorem toSD_x (i : ℕ) : C.toSD.x i = (C.xq i : ℝ) := rfl
@[simp] theorem toSD_d (i : ℕ) : C.toSD.d i = (C.dq i : ℝ) := rfl

theorem δ_cast (l : ℕ) : C.toSD.δ l = (C.δq l : ℝ) := by
  simp only [StepDensity.δ, δq, toSD_N, toSD_d]
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · by_cases h1 : 0 < C.N <;> simp [h1]
  · by_cases h1 : l < C.N <;> simp [h1, Nat.pos_iff_ne_zero.mp h0]

theorem hc_cast (i : ℕ) : C.toSD.hc C.n i = (C.hq i : ℝ) := by
  simp only [StepDensity.hc, hq, toSD_x]; push_cast; ring

theorem ca_cast (i s : ℕ) : C.toSD.ca C.n i s = (C.aq i s : ℝ) := by
  simp only [StepDensity.ca, aq, toSD_x, hc_cast]; push_cast; ring

theorem cm_cast (i s : ℕ) : C.toSD.cm C.n i s = (C.mq i s : ℝ) := by
  simp only [StepDensity.cm, mq, ca_cast, hc_cast]; push_cast; ring

theorem energy_eval : C.energyF.eval = -C.toSD.energy := by
  rw [StepDensity.energy_eq, neg_neg, energyF, eval_sumR]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_sumR]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_smul, eval_GqF, δ_cast, δ_cast]
  push_cast
  simp only [toSD_x]

theorem farF_eval (m e : ℚ) : (C.farF m e).eval =
    ∑ l ∈ range (C.N + 1), (C.δq l : ℝ) * Fq ((C.xq l : ℝ) - m) +
      ((e : ℝ) - m) * -∑ l ∈ range (C.N + 1), (C.δq l : ℝ) * log ((C.xq l : ℝ) - m) := by
  rw [farF, eval_sumR, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [eval, tev]
  push_cast
  unfold Fq
  ring

theorem locF_eval (i : ℕ) : (C.locF i).eval =
    (C.dq i : ℝ) * (Fq (C.hq i : ℝ) - 2 * Fq ((C.hq i : ℝ) / 2)) := by
  rw [locF, eval_smul, eval_add, eval_smul, eval_FqF, eval_FqF]
  push_cast
  ring

theorem La_eval {V : ℝ → ℝ} {Vf : ℚ → LForm} (hVf : ∀ a : ℚ, (Vf a).eval = V a) (i s : ℕ) :
    C.toSD.cellLa V C.mu C.n i s = (C.LaF Vf i s).eval := by
  rw [LaF, eval_add, eval_add, eval_add, eval_smul, eval_const, hVf, locF_eval, farF_eval]
  simp only [StepDensity.cellLa, StepDensity.cellMid, StepDensity.cellSlope, hc_cast, ca_cast,
    cm_cast, toSD_d, toSD_N, toSD_x, δ_cast]
  have hm : (C.mq i s : ℝ) = C.aq i s + C.hq i / 2 := by simp only [mq]; push_cast; ring
  rw [hm]
  push_cast
  ring

theorem Lb_eval {V : ℝ → ℝ} {Vf : ℚ → LForm} (hVf : ∀ a : ℚ, (Vf a).eval = V a) (i s : ℕ) :
    C.toSD.cellLb V C.mu C.n i s = (C.LbF Vf i s).eval := by
  rw [LbF, eval_add, eval_add, eval_add, eval_smul, eval_const, hVf, locF_eval, farF_eval]
  simp only [StepDensity.cellLb, StepDensity.cellMid, StepDensity.cellSlope, hc_cast, ca_cast,
    cm_cast, toSD_d, toSD_N, toSD_x, δ_cast]
  have hm : (C.mq i s : ℝ) = C.aq i s + C.hq i / 2 := by simp only [mq]; push_cast; ring
  rw [hm]
  push_cast
  ring

/-! ## The certified bound -/

theorem isProb_of (h0 : C.xq 0 = 0) (hinc : ∀ i < C.N, C.xq i < C.xq (i + 1))
    (hd : ∀ i < C.N, 0 ≤ C.dq i)
    (hm : ((List.range C.N).map fun i => C.dq i * (C.xq (i + 1) - C.xq i)).sum = 1) :
    C.toSD.IsProb := by
  refine ⟨by simp [h0], fun i hi => by simpa using (Rat.cast_lt (K := ℝ)).mpr (hinc i hi),
    fun i hi => by simpa using (Rat.cast_nonneg (K := ℝ)).mpr (hd i hi), ?_⟩
  rw [listSum_range] at hm
  have := congrArg (fun q : ℚ => (q : ℝ)) hm
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at this
  simpa using this

theorem D2_le_total (hρ : C.toSD.IsProb) {V : ℝ → ℝ} (hV : Continuous V)
    (hconc : ConcaveOn ℝ (Set.Ici 0) V) {Vf : ℚ → LForm} (hVf : ∀ a : ℚ, (Vf a).eval = V a)
    (hN1 : 1 ≤ C.xq C.N) (htail : ∀ y, (C.xq C.N : ℝ) ≤ y → log y - V y - C.mu ≤ 0)
    (hn : 0 < C.n) :
    MeasureTheory.IntegrableOn (C.toSD.penFn V C.mu) (Set.Ioi 0) ∧ C.toSD.D2 V C.mu ≤ (C.total Vf : ℝ) := by
  have hN1' : (1 : ℝ) ≤ C.toSD.x C.toSD.N := by simp only [toSD_x, toSD_N]; exact_mod_cast hN1
  refine ⟨(StepDensity.integral_penFn_le hρ hV hconc hN1' htail hn).1, ?_⟩
  refine (StepDensity.D2_le hρ hV hconc hN1' htail hn).trans ?_
  have hE : -C.toSD.energy / 2 ≤ ((smul (1 / 2) C.energyF).ub : ℝ) := by
    have := eval_le_ub (smul (1 / 2) C.energyF)
    rw [eval_smul, energy_eval] at this
    push_cast at this
    linarith
  have hC : 2 * ∑ i ∈ range C.toSD.N, ∑ s ∈ range C.n, C.toSD.hc C.n i / 2 *
      (max (C.toSD.cellLa V C.mu C.n i s) 0 + max (C.toSD.cellLb V C.mu C.n i s) 0) ≤
      ((C.cellSum Vf : ℚ) : ℝ) := by
    simp only [cellSum, listSum_range]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [hc_cast, La_eval C hVf, Lb_eval C hVf]
    have hh : 0 ≤ (C.hq i : ℝ) := by
      rw [← hc_cast]; exact (StepDensity.hc_pos hρ hn (Finset.mem_range.1 hi)).le
    have hX := add_le_add (max_le_max (eval_le_ub (C.LaF Vf i s)) (le_refl (0 : ℝ)))
      (max_le_max (eval_le_ub (C.LbF Vf i s)) (le_refl (0 : ℝ)))
    calc 2 * ((C.hq i : ℝ) / 2 * (max (C.LaF Vf i s).eval 0 + max (C.LbF Vf i s).eval 0))
        = (C.hq i : ℝ) * (max (C.LaF Vf i s).eval 0 + max (C.LbF Vf i s).eval 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX hh
  unfold total
  push_cast
  linarith

/-- The contribution of bin `i` to `cellSum`. -/
def binVal (Vf : ℚ → LForm) (i : ℕ) : ℚ :=
  ((List.range C.n).map fun s => C.hq i * (max (C.LaF Vf i s).ub 0 + max (C.LbF Vf i s).ub 0)).sum

/-- The bound in a form that can be checked in many small kernel computations: one per energy
row and one per bin, against claimed rational values `ecl k`, `bcl i`. -/
theorem D2_le_claims (hρ : C.toSD.IsProb) {V : ℝ → ℝ} (hV : Continuous V)
    (hconc : ConcaveOn ℝ (Set.Ici 0) V) {Vf : ℚ → LForm} (hVf : ∀ a : ℚ, (Vf a).eval = V a)
    (hN1 : 1 ≤ C.xq C.N) (htail : ∀ y, (C.xq C.N : ℝ) ≤ y → log y - V y - C.mu ≤ 0)
    (hn : 0 < C.n) (ecl bcl : ℕ → ℚ)
    (hE : ∀ k < C.N + 1, (smul (1 / 2) (C.erow k)).ub ≤ ecl k)
    (hB : ∀ i < C.N, C.binVal Vf i ≤ bcl i) :
    MeasureTheory.IntegrableOn (C.toSD.penFn V C.mu) (Set.Ioi 0) ∧
      C.toSD.D2 V C.mu ≤ ((((List.range (C.N + 1)).map ecl).sum + C.mu +
        ((List.range C.N).map bcl).sum : ℚ) : ℝ) := by
  have hN1' : (1 : ℝ) ≤ C.toSD.x C.toSD.N := by simp only [toSD_x, toSD_N]; exact_mod_cast hN1
  refine ⟨(StepDensity.integral_penFn_le hρ hV hconc hN1' htail hn).1, ?_⟩
  refine (StepDensity.D2_le hρ hV hconc hN1' htail hn).trans ?_
  have hE' : -C.toSD.energy / 2 ≤ ∑ k ∈ range (C.N + 1), (ecl k : ℝ) := by
    have h1 : C.energyF.eval = ∑ k ∈ range (C.N + 1), (C.erow k).eval := by
      rw [energyF, eval_sumR]; rfl
    rw [energy_eval] at h1
    have h2 : -C.toSD.energy / 2 = ∑ k ∈ range (C.N + 1), (smul (1 / 2) (C.erow k)).eval := by
      simp only [eval_smul]
      rw [← mul_sum, ← h1]
      push_cast
      ring
    rw [h2]
    refine sum_le_sum fun k hk => (eval_le_ub _).trans ?_
    exact_mod_cast hE k (Finset.mem_range.1 hk)
  have hC : 2 * ∑ i ∈ range C.toSD.N, ∑ s ∈ range C.n, C.toSD.hc C.n i / 2 *
      (max (C.toSD.cellLa V C.mu C.n i s) 0 + max (C.toSD.cellLb V C.mu C.n i s) 0) ≤
      ∑ i ∈ range C.N, (bcl i : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    refine le_trans ?_ (show ((C.binVal Vf i : ℚ) : ℝ) ≤ bcl i by
      exact_mod_cast hB i (Finset.mem_range.1 hi))
    simp only [binVal, listSum_range]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [hc_cast, La_eval C hVf, Lb_eval C hVf]
    have hh : 0 ≤ (C.hq i : ℝ) := by
      rw [← hc_cast]; exact (StepDensity.hc_pos hρ hn (Finset.mem_range.1 hi)).le
    have hX := add_le_add (max_le_max (eval_le_ub (C.LaF Vf i s)) (le_refl (0 : ℝ)))
      (max_le_max (eval_le_ub (C.LbF Vf i s)) (le_refl (0 : ℝ)))
    calc 2 * ((C.hq i : ℝ) / 2 * (max (C.LaF Vf i s).eval 0 + max (C.LbF Vf i s).eval 0))
        = (C.hq i : ℝ) * (max (C.LaF Vf i s).eval 0 + max (C.LbF Vf i s).eval 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX hh
  simp only [listSum_range]
  push_cast
  linarith

/-! ## The potentials as forms -/

def VBF (a : ℚ) : LForm := lg a 2

theorem VBF_eval (a : ℚ) : (VBF a).eval = VB a := by
  rw [VBF, eval_lg]; simp [VB]

def VWF (κ : ℚ) (a : ℚ) : LForm := ⟨-κ, [(a + κ, a + κ), (-a, a)]⟩

theorem VWF_eval (κ a : ℚ) : (VWF κ a).eval = VW κ a := by
  simp only [VWF, eval, tev, VW]; push_cast; ring

/-- `s_N(κ) = G(κ) - G(κ - 1)`. -/
def sNF (κ : ℚ) : LForm := add (GqF κ) (smul (-1) (GqF (κ - 1)))

theorem sNF_eval (κ : ℚ) : (sNF κ).eval = Gq κ - Gq (κ - 1) := by
  rw [sNF, eval_add, eval_smul, eval_GqF, eval_GqF]; push_cast; ring

/-! ## Tails from rational checks -/

theorem VB_tail_of {R μ : ℚ} (hR : 0 < R) (h1 : 1 ≤ R * logLo 2) (h2 : logHi R - R * logLo 2 - μ ≤ 0) :
    ∀ y, (R : ℝ) ≤ y → log y - VB y - μ ≤ 0 := by
  have hl2 := (log_mem 2).1
  have hlR := (log_mem R).2
  push_cast at hl2
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hm := mul_le_mul_of_nonneg_left hl2 hR'.le
  have h1' : (1 : ℝ) ≤ R * (logLo 2 : ℝ) := by exact_mod_cast h1
  have h2' : (logHi R : ℝ) - R * (logLo 2 : ℝ) - μ ≤ 0 := by exact_mod_cast h2
  exact VB_tail hR' (by linarith) (by linarith)

theorem VW_tail_of {κ R μ : ℚ} (hκ : 1 ≤ κ) (hR : 0 < R)
    (h : (1 - κ) * logLo R + κ ^ 2 / (R + κ) - μ ≤ 0) :
    ∀ y, (R : ℝ) ≤ y → log y - VW κ y - μ ≤ 0 := by
  have hlR := (log_mem R).1
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm := mul_le_mul_of_nonpos_left hlR (by linarith : (1 : ℝ) - κ ≤ 0)
  have h' : (1 - (κ : ℝ)) * (logLo R : ℝ) + (κ : ℝ) ^ 2 / ((R : ℝ) + κ) - μ ≤ 0 := by exact_mod_cast h
  exact VW_tail hκ' (by exact_mod_cast hR) (by linarith)

end CertData

end FourNum.Frost
