module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
import HexagonProofs.FourNum

public section

/-!
# Proved solution

Connects the advertised statement in `Challenge.lean` to the complete,
axiom-audited proof in `HexagonProofs.FourNum`.
-/

/-- The four real numbers $1$, $\log 2$, $(\log 2)^2$, and $\pi^2$ are
linearly independent over $\mathbb{Q}$ (qualitative part of Theorem A(1)). -/
theorem FourNum.one_log2_log2sq_pisq_linearIndependent :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2] :=
  FourNum.linearIndependent_one_log2_log2sq_pisq_unconditional
