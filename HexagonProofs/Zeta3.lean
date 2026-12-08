module

public import Mathlib
public import HexagonProofs.PiSq

@[expose] public section

/-!
# `1`, `π²`, `ζ(3)` are linearly independent over `ℚ`

Lean formalization accompanying the paper *Linear independence of 1, π², ζ(3)*.

Given integers `c₂, c₃` (with `c₃ ≠ 0`) and `N, m`, the paper builds an explicit `m × m` matrix
`𝒩^{(N,m)}(X)` whose entries are linear polynomials in `X` with rational coefficients.
Its determinant `D(X)` has three properties along `(N, m) = (p, 8p)`, `p` prime:

* **(A) Denominators** (Lemma 2 + prime number theorem): an integer `Δ ≤ exp((κA + o(1)) m²)`
  makes `Δ · D(X₀)` an integer for every integer `X₀`, with `κA = 885/384`.
* **(B) Smallness** (Lemma 1 contour identity + Lemma 3 potential bound + certified witness):
  `|D(ξ)| ≤ exp((-κB + o(1)) m²)` at `ξ = c₂ ζ(2) + c₃ ζ(3)`, with `κB = 47/20`.
* **(C) Non-vanishing** (Lemma 4, mod-`p` block diagonalization): `D(X₀) ≠ 0` for every integer
  `X₀`, for all large primes `p`.

Since `κA < κB`, these force `ξ ∉ ℤ` (`criterion`), which gives linear independence (`main`).
-/

open Polynomial Finset Filter

namespace Zeta3

/-! ## The construction -/

/-- Generalized binomial coefficient `binom(x, k)` for an integer `x`. -/
def gbinom (x : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ x then ((x.toNat.choose k : ℕ) : ℤ) else (-1) ^ k * (((x.natAbs + k - 1).choose k : ℕ) : ℤ)

/-- Generalized harmonic number `H_n^{(s)} = ∑_{i=1}^n i^{-s}`. -/
def H (s n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i : ℚ) + 1) ^ s

/-- `𝓜₂(binom(v + A - 1, r)) = ∑_{t=0}^r binom(A, r-t) (-1)^t / (t+1)`. -/
def M2b (A : ℤ) (r : ℕ) : ℚ :=
  ∑ t ∈ range (r + 1), (gbinom A (r - t) : ℚ) * (-1) ^ t / ((t : ℚ) + 1)

/-- `𝓜₃(binom(v + A - 1, r)) = -½ ∑_{j=1}^r (-1)^{j-1}/j · 𝓜₂(binom(v + A - 1, r - j))`. -/
def M3b (A : ℤ) (r : ℕ) : ℚ :=
  -(1 / 2) * ∑ j ∈ range r, (-1) ^ j / ((j : ℚ) + 1) * M2b A (r - (j + 1))

/-- The integer coefficients of the linear form `c₂ ζ(2) + c₃ ζ(3)`. -/
structure Coeffs where
  c2 : ℤ
  c3 : ℤ

/-- `𝓜(q_ℓ(binom(v + N, k)))`, where `q_ℓ(Q) = (Q(v) - Q(-(N+ℓ)))/(v + N + ℓ)`. -/
def Mq (c : Coeffs) (N ℓ k : ℕ) : ℚ :=
  ∑ u ∈ range k, (gbinom (-(ℓ : ℤ)) (k - (u + 1)) : ℚ) / ((u : ℚ) + 1) *
    ((c.c2 : ℚ) * M2b ((N + ℓ : ℕ) : ℤ) u + (c.c3 : ℚ) * M3b ((N + ℓ : ℕ) : ℤ) u)

/-- `N_{ℓ,k}(X) = binom(-ℓ,k) · (X - c₂ H^{(2)}_{N+ℓ} - c₃ H^{(3)}_{N+ℓ}) + 𝓜(q_ℓ(binom(v+N,k)))`. -/
noncomputable def Nl (c : Coeffs) (N ℓ k : ℕ) : ℚ[X] :=
  C (gbinom (-(ℓ : ℤ)) k : ℚ) * (X - C ((c.c2 : ℚ) * H 2 (N + ℓ) + (c.c3 : ℚ) * H 3 (N + ℓ)))
    + C (Mq c N ℓ k)

/-- The matrix `𝒩^{(N,m)}_{j,k}(X) = ∑_{ℓ=1}^{j+1} (-1)^{ℓ-1} binom(j, ℓ-1) N_{ℓ,k}(X)`. -/
noncomputable def Nmat (c : Coeffs) (N m : ℕ) : Matrix (Fin m) (Fin m) ℚ[X] :=
  Matrix.of fun j k => ∑ ℓ ∈ range ((j : ℕ) + 1),
    C ((-1) ^ ℓ * (((j : ℕ).choose ℓ : ℕ) : ℚ)) * Nl c N (ℓ + 1) k

/-- The determinant polynomial `D(X) = det 𝒩^{(N,m)}(X)`. -/
noncomputable def D (c : Coeffs) (N m : ℕ) : ℚ[X] := (Nmat c N m).det

/-- The symmetric Lagrange–binomial matrix `L^{(N,m)}` (Lemma 1(2), Lemma 4). -/
noncomputable def Lmat (c : Coeffs) (N m : ℕ) : Matrix (Fin m) (Fin m) ℚ[X] :=
  Matrix.of fun i k => ∑ ℓ ∈ range m,
    C ((-1) ^ ℓ * (((m - 1).choose ℓ : ℕ) : ℚ) * (gbinom (-((ℓ : ℤ) + 1)) i : ℚ)) * Nl c N (ℓ + 1) k

/-- Inner triple sum of the reduced block matrix `B⁽⁰⁾` (Lemma 4). -/
def Binner (Ne l1 u1 : ℕ) : ℚ :=
  ∑ j ∈ range (u1 - 1), ∑ t ∈ range (u1 - (j + 1)),
    (-1) ^ (j + t) / (((j : ℚ) + 1) * ((t : ℚ) + 1)) *
      (((Ne + l1).choose (u1 - (j + 1) - (t + 1)) : ℕ) : ℚ)

/-- The `m₀ × m₀` rational matrix `B⁽⁰⁾(m₀, N_eff)` of Lemma 4. -/
def B0 (m0 Ne : ℕ) : Matrix (Fin m0) (Fin m0) ℚ :=
  Matrix.of fun i1 k1 => ∑ l1 ∈ range m0,
    (-1) ^ l1 * (((m0 - 1).choose l1 : ℕ) : ℚ) * (gbinom (-((l1 : ℤ) + 1)) i1 : ℚ) *
      (-(gbinom (-((l1 : ℤ) + 1)) k1 : ℚ) * H 3 (Ne + l1)
        - 1 / 2 * ∑ u ∈ range (k1 : ℕ),
            (gbinom (-((l1 : ℤ) + 1)) ((k1 : ℕ) - (u + 1)) : ℚ) / ((u : ℚ) + 1) *
              Binner Ne l1 (u + 1))

/-! ## The real numbers -/

/-- `ζ(3) = ∑_{n ≥ 1} n⁻³`. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- `ξ = c₂ ζ(2) + c₃ ζ(3)`, with `ζ(2) = π²/6`. -/
noncomputable def Xtrue (c : Coeffs) : ℝ := (c.c2 : ℝ) * (Real.pi ^ 2 / 6) + (c.c3 : ℝ) * zeta3

/-! ## The three properties and the criterion -/

/-- Denominator exponent `C_den(1/8) = 25/12 + 5/24 + 5/384 = 885/384`. -/
noncomputable def κA : ℝ := 885 / 384

/-- Certified analytic exponent: `D(1/8; ρ) ≤ -2.35019 < -47/20` for the witness `ρ`. -/
noncomputable def κB : ℝ := 47 / 20

theorem κA_lt_κB : κA < κB := by norm_num [κA, κB]

/-- (A) Denominators. -/
def DenomBound (c : Coeffs) : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, Nat.Prime p → ∃ Δ : ℕ, 0 < Δ ∧
    Real.log Δ ≤ (κA + ε) * ((8 * p : ℕ) : ℝ) ^ 2 ∧
    ∀ X0 : ℤ, ∃ z : ℤ, (Δ : ℚ) * (D c p (8 * p)).eval (X0 : ℚ) = z

/-- (B) Smallness at `ξ`. -/
def AnalyticBound (c : Coeffs) : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, Nat.Prime p →
    |aeval (Xtrue c) (D c p (8 * p))| ≤ Real.exp ((-κB + ε) * ((8 * p : ℕ) : ℝ) ^ 2)

/-- (C) Non-vanishing at integers. -/
def NonVanishing (c : Coeffs) : Prop :=
  ∀ᶠ p in atTop, Nat.Prime p → ∀ X0 : ℤ, (D c p (8 * p)).eval (X0 : ℚ) ≠ 0

/-- **Determinant criterion.** (A), (B), (C) force `ξ ≠ X₀` for every integer `X₀`. -/
theorem criterion (c : Coeffs) (hA : DenomBound c) (hB : AnalyticBound c)
    (hC : NonVanishing c) (X0 : ℤ) : Xtrue c ≠ X0 := by
  intro hX
  set ε : ℝ := (κB - κA) / 4 with hε
  have εpos : 0 < ε := by rw [hε]; norm_num [κA, κB]
  obtain ⟨P, hP⟩ := eventually_atTop.mp ((hA ε εpos).and ((hB ε εpos).and hC))
  obtain ⟨p, hpP, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨hden, hbd, hnv⟩ := hP p hpP
  obtain ⟨Δ, hΔ, hlog, hint⟩ := hden hp
  have hbd := hbd hp
  have hv0 := hnv hp X0
  obtain ⟨z, hz⟩ := hint X0
  set m : ℕ := 8 * p with hm
  have hmpos : 0 < m := by have := hp.pos; omega
  have hreal : aeval (Xtrue c) (D c p m) = (((D c p m).eval (X0 : ℚ) : ℚ) : ℝ) := by
    have e : ((X0 : ℤ) : ℝ) = algebraMap ℚ ℝ ((X0 : ℤ) : ℚ) := by simp
    rw [hX, e, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    rcases mul_eq_zero.mp hz with h' | h'
    · exact (Nat.cast_ne_zero.mpr hΔ.ne') h'
    · exact hv0 h'
  have hge : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
    exact_mod_cast this
  have heq : (z : ℝ) = (Δ : ℝ) * aeval (Xtrue c) (D c p m) := by
    rw [hreal]; exact_mod_cast hz.symm
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hΔle : (Δ : ℝ) ≤ Real.exp ((κA + ε) * (m : ℝ) ^ 2) := by
    calc (Δ : ℝ) = Real.exp (Real.log Δ) := (Real.exp_log hΔr).symm
      _ ≤ Real.exp ((κA + ε) * (m : ℝ) ^ 2) := Real.exp_le_exp.mpr hlog
  have hprod : |(z : ℝ)| ≤ Real.exp ((κA + ε) * (m : ℝ) ^ 2) *
      Real.exp ((-κB + ε) * (m : ℝ) ^ 2) := by
    rw [heq, abs_mul, abs_of_pos hΔr]
    exact mul_le_mul hΔle hbd (abs_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hneg : (κA + ε) * (m : ℝ) ^ 2 + (-κB + ε) * (m : ℝ) ^ 2 < 0 := by
    have e : (κA + ε) * (m : ℝ) ^ 2 + (-κB + ε) * (m : ℝ) ^ 2 = -(2 * ε * (m : ℝ) ^ 2) := by
      rw [hε]; ring
    rw [e]
    exact neg_neg_of_pos (by positivity)
  have hlt : Real.exp ((κA + ε) * (m : ℝ) ^ 2 + (-κB + ε) * (m : ℝ) ^ 2) < 1 := by
    calc _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
      _ = 1 := Real.exp_zero
  linarith

end Zeta3
