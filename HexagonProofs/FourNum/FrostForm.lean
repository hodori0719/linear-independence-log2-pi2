module

public import Mathlib
public import HexagonProofs.FourNum.FrostLog
public import HexagonProofs.FourNum.FrostAnalytic

@[expose] public section

/-!
# Frostman verifier, part 5: log-linear forms

A log-linear form `c + ∑ qⱼ log aⱼ` with rational `c, qⱼ, aⱼ` (Mathlib's `log a = log |a|`,
`log 0 = 0`). `LForm.ub` is a computable rational upper bound for its value, obtained term by term
from the verified enclosures `logLo a ≤ log a ≤ logHi a` and outward rounding to `2⁻⁶⁴`.
-/

namespace FourNum.Frost

open Real Finset

structure LForm where
  c : ℚ
  terms : List (ℚ × ℚ)

namespace LForm

/-- The value of the terms. -/
noncomputable def tev : List (ℚ × ℚ) → ℝ
  | [] => 0
  | t :: l => (t.1 : ℝ) * log (t.2 : ℝ) + tev l

/-- Upper bound for one term. -/
def termUb (t : ℚ × ℚ) : ℚ :=
  if t.1 = 0 then 0 else if 0 < t.1 then rup (t.1 * logHi t.2) else rup (t.1 * logLo t.2)

/-- Upper bound for the terms. -/
def tub : List (ℚ × ℚ) → ℚ
  | [] => 0
  | t :: l => termUb t + tub l

noncomputable def eval (f : LForm) : ℝ := (f.c : ℝ) + tev f.terms

def ub (f : LForm) : ℚ := f.c + tub f.terms

theorem term_le (t : ℚ × ℚ) : (t.1 : ℝ) * log (t.2 : ℝ) ≤ (termUb t : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_mem t.2
  unfold termUb
  split_ifs with h0 hpos
  · simp [h0]
  · calc (t.1 : ℝ) * log t.2 ≤ (t.1 : ℝ) * (logHi t.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hhi (by exact_mod_cast hpos.le)
      _ = ((t.1 * logHi t.2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast le_rup _
  · have hneg : (t.1 : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hpos)
    calc (t.1 : ℝ) * log t.2 ≤ (t.1 : ℝ) * (logLo t.2 : ℝ) := mul_le_mul_of_nonpos_left hlo hneg
      _ = ((t.1 * logLo t.2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast le_rup _

theorem tev_le (l : List (ℚ × ℚ)) : tev l ≤ (tub l : ℝ) := by
  induction l with
  | nil => simp [tev, tub]
  | cons t l ih => rw [tev, tub, Rat.cast_add]; linarith [term_le t]

theorem eval_le_ub (f : LForm) : f.eval ≤ (f.ub : ℝ) := by
  unfold eval ub
  rw [Rat.cast_add]
  linarith [tev_le f.terms]

/-! ## Operations -/

def add (f g : LForm) : LForm := ⟨f.c + g.c, f.terms ++ g.terms⟩

def smul (q : ℚ) (f : LForm) : LForm := ⟨q * f.c, f.terms.map fun t => (q * t.1, t.2)⟩

def const (q : ℚ) : LForm := ⟨q, []⟩

def lg (q a : ℚ) : LForm := ⟨0, [(q, a)]⟩

def sumR (n : ℕ) (g : ℕ → LForm) : LForm :=
  ⟨((List.range n).map fun i => (g i).c).sum, (List.range n).flatMap fun i => (g i).terms⟩

/-- `F(t) = t log t - t`. -/
def FqF (t : ℚ) : LForm := ⟨-t, [(t, t)]⟩

/-- `G(t) = t²/2 log t - 3t²/4`. -/
def GqF (t : ℚ) : LForm := ⟨-(3 / 4) * t ^ 2, [(t ^ 2 / 2, t)]⟩

theorem tev_append (l l' : List (ℚ × ℚ)) : tev (l ++ l') = tev l + tev l' := by
  induction l with
  | nil => simp [tev]
  | cons t l ih => simp only [List.cons_append, tev, ih]; ring

theorem tev_smul (q : ℚ) (l : List (ℚ × ℚ)) :
    tev (l.map fun t => (q * t.1, t.2)) = q * tev l := by
  induction l with
  | nil => simp [tev]
  | cons t l ih => simp only [List.map_cons, tev, ih]; push_cast; ring

theorem tev_flatMap (n : ℕ) (g : ℕ → List (ℚ × ℚ)) :
    tev ((List.range n).flatMap g) = ∑ i ∈ range n, tev (g i) := by
  induction n with
  | zero => simp [tev]
  | succ n ih => rw [List.range_succ, List.flatMap_append, tev_append, ih, sum_range_succ]; simp [tev]

theorem listSum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem eval_add (f g : LForm) : (add f g).eval = f.eval + g.eval := by
  unfold eval add; rw [tev_append]; push_cast; ring

theorem eval_smul (q : ℚ) (f : LForm) : (smul q f).eval = q * f.eval := by
  unfold eval smul; rw [tev_smul]; push_cast; ring

theorem eval_const (q : ℚ) : (const q).eval = q := by
  simp [eval, const, tev]

theorem eval_lg (q a : ℚ) : (lg q a).eval = q * log (a : ℝ) := by
  simp [eval, lg, tev]

theorem eval_sumR (n : ℕ) (g : ℕ → LForm) : (sumR n g).eval = ∑ i ∈ range n, (g i).eval := by
  unfold eval sumR
  rw [tev_flatMap, listSum_range]
  push_cast
  rw [← sum_add_distrib]

theorem eval_FqF (t : ℚ) : (FqF t).eval = Fq (t : ℝ) := by
  simp [eval, FqF, tev, Fq]; ring

theorem eval_GqF (t : ℚ) : (GqF t).eval = Gq (t : ℝ) := by
  simp [eval, GqF, tev, Gq]; ring

end LForm

end FourNum.Frost
