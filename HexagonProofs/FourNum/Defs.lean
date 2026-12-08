module

public import Mathlib

@[expose] public section

/-!
# The weight-2 matrices `𝒩_m^{(K)}(α; X)` (Section 2 of the blueprint)

Everything is defined over an arbitrary field `F` of characteristic zero, for a formal base
`α ∈ F` (`α ≠ 1`) and coefficients `c₁ c₂ c₃ ∈ F`.

* `binomP k`  — the binomial polynomial `(t choose k)`;
* `newton P r` — the `r`-th coefficient of `P` in the binomial basis, `Δʳ P (0)`;
* `M0 x`, `M1 x` — the two linear functionals of (2.1), extended linearly from the binomial
  basis (`x = 1/(α - 1)`);
* `dq ℓ Q` — the polynomial difference quotient `q_ℓ(Q) = (Q(t) - Q(-ℓ))/(t + ℓ)`;
* `Tsum` — `T(ℓ)`;
* `Nfun` — the functional `N_ℓ(Q; X)` of (2.3);
* `Nmat` — the matrix `𝒩^{(K)}_{j,k}(X) = ∑_{ℓ=1}^{j+c+1} (-1)^{ℓ-1} C(j+c, ℓ-1) N_{ℓ,k}(X)`,
  `c = K - m`.
-/

open Polynomial Finset

namespace FourNum

variable {F : Type*} [Field F] [CharZero F]

/-- The binomial polynomial `(t choose k) = t(t-1)⋯(t-k+1)/k!`. -/
noncomputable def binomP (k : ℕ) : F[X] := C ((k.factorial : F)⁻¹) * descPochhammer F k

/-- Binomial-basis (Newton) coefficients: `P = ∑_r (Δʳ P)(0) · (t choose r)`. -/
noncomputable def newton (P : F[X]) (r : ℕ) : F :=
  (fwdDiff (1 : F))^[r] (fun t : F => P.eval t) 0

/-- `M₀((t choose r)) = x` for `r = 0` and `xʳ + x^{r+1}` for `r ≥ 1`. -/
def m0val (x : F) : ℕ → F
  | 0 => x
  | r + 1 => x ^ (r + 1) + x ^ (r + 2)

/-- `M₁((t choose r)) = 0` for `r = 0` and `H_{r-1} xʳ + H_r x^{r+1}` for `r ≥ 1`. -/
def m1val (x : F) : ℕ → F
  | 0 => 0
  | r + 1 => (harmonic r : F) * x ^ (r + 1) + (harmonic (r + 1) : F) * x ^ (r + 2)

/-- The functional `M₀`, extended linearly from the binomial basis. -/
noncomputable def M0 (x : F) (P : F[X]) : F :=
  ∑ r ∈ range (P.natDegree + 1), newton P r * m0val x r

/-- The functional `M₁`, extended linearly from the binomial basis. -/
noncomputable def M1 (x : F) (P : F[X]) : F :=
  ∑ r ∈ range (P.natDegree + 1), newton P r * m1val x r

/-- The difference quotient `q_ℓ(Q)(t) = (Q(t) - Q(-ℓ))/(t + ℓ)`. -/
noncomputable def dq (ℓ : ℕ) (Q : F[X]) : F[X] :=
  (Q - C (Q.eval (-(ℓ : F)))) /ₘ (X + C (ℓ : F))

/-- `T(ℓ) = ∑_{n=1}^{ℓ} (c₁/n + c₂/n² + c₃ H_{n-1}/n) α^{-n}`. -/
noncomputable def Tsum (α c₁ c₂ c₃ : F) (ℓ : ℕ) : F :=
  ∑ n ∈ Ico 1 (ℓ + 1),
    (c₁ / n + c₂ / (n : F) ^ 2 + c₃ * (harmonic (n - 1) : F) / n) * (α ^ n)⁻¹

/-- The row-covariant functional (2.3):
`N_ℓ(Q; ξ) = α^ℓ Q(-ℓ)(ξ - T(ℓ)) + (c₁ + c₃ H_ℓ) M₀(q) - c₃ M₁(q) - c₂ M₀(q')`,
`q = q_ℓ(Q)`, `x = 1/(α - 1)`. -/
noncomputable def Nfun (α c₁ c₂ c₃ : F) (ℓ : ℕ) (Q : F[X]) (ξ : F) : F :=
  α ^ ℓ * Q.eval (-(ℓ : F)) * (ξ - Tsum α c₁ c₂ c₃ ℓ)
    + (c₁ + c₃ * (harmonic ℓ : F)) * M0 (α - 1)⁻¹ (dq ℓ Q)
    - c₃ * M1 (α - 1)⁻¹ (dq ℓ Q)
    - c₂ * M0 (α - 1)⁻¹ (derivative (dq ℓ Q))

/-- The multinomial super-diagonal matrix `𝒩^{(K)}(ξ)` (size `m × m`, `c = K - m`). -/
noncomputable def Nmat (α c₁ c₂ c₃ : F) (m K : ℕ) (ξ : F) : Matrix (Fin m) (Fin m) F :=
  fun j k => ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
    (-1 : F) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : F) *
      Nfun α c₁ c₂ c₃ ℓ (binomP (k : ℕ)) ξ

/-- The leading matrix `A_m(α)`:
`A_{j,k} = ∑_{ℓ=1}^{j+c+1} (-1)^{ℓ-1} C(j+c, ℓ-1) α^ℓ (−ℓ choose k)`. -/
noncomputable def Amat (α : F) (m K : ℕ) : Matrix (Fin m) (Fin m) F :=
  fun j k => ∑ ℓ ∈ Ico 1 ((j : ℕ) + (K - m) + 2),
    (-1 : F) ^ (ℓ - 1) * (((j : ℕ) + (K - m)).choose (ℓ - 1) : F) *
      (α ^ ℓ * (binomP (k : ℕ) : F[X]).eval (-(ℓ : F)))

omit [CharZero F] in
/-- `𝒩^{(K)}(ξ) = ξ · A_m(α) + B_m(α)` with `B_m(α) = 𝒩^{(K)}(0)`. -/
theorem Nmat_affine (α c₁ c₂ c₃ : F) (m K : ℕ) (ξ : F) :
    Nmat α c₁ c₂ c₃ m K ξ = ξ • Amat α m K + Nmat α c₁ c₂ c₃ m K 0 := by
  ext j k
  simp only [Nmat, Amat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Nfun]
  ring

end FourNum
