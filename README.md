# Linear Independence of $\{1, \log 2, (\log 2)^2, \pi^2\}$ and $\{1, L_\alpha, L_\alpha^2, \operatorname{Li}_2(1/\alpha)\}$

This repository contains the LaTeX paper and the self-contained Lean 4 / Mathlib formalization proving unconditionally that $1, \log 2, (\log 2)^2, \pi^2$ are linearly independent over $\mathbb{Q}$.

## Repository contents

- [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean): Palomar Registry statement-and-solution interface (`FourNum.one_log2_log2sq_pisq_linearIndependent`), importing only Mathlib in `Challenge.lean`.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), and [`LICENSE`](LICENSE): Palomar Comparator configuration, formalization metadata (v0.4), and Apache-2.0 license.
- [`paper/fournum_paper.tex`](paper/fournum_paper.tex): LaTeX manuscript (*Linear independence of $1, L_\alpha, L_\alpha^2, \operatorname{Li}_2(1/\alpha)$ and of $1, \log 2, (\log 2)^2, \pi^2$*, by June Yoo).
- [`HexagonProofs/FourNum.lean`](HexagonProofs/FourNum.lean) and [`HexagonProofs/FourNum/`](HexagonProofs/FourNum/): Complete Lean 4 formalization of the qualitative part of Theorem A(1) (34 modules, all using Lean 4 `module` headers).
- [`HexagonProofs/`](HexagonProofs/): Shared helper modules (`EntryCongr`, `DBval`, `DBsize`, `DenomBound`, `Lemma4`, `Lucas`, `PiSq`, `B0Cert`, `Zeta3`, `Zeta3Main`) imported by `FourNum`, included so the repository builds standalone.
- [`scripts/gen_blocks.py`](scripts/gen_blocks.py), [`scripts/gen_certs2.ps1`](scripts/gen_certs2.ps1): Generator scripts for the block LU data (`NVBlockData.lean`) and Frostman certificate claims (`FrostCertB.lean`, `FrostCertW76.lean`, `FrostCertW87.lean`). Lean does not trust their output: every identity and bound is re-checked by the Lean kernel.
- [`check_axioms.lean`](check_axioms.lean): Audit script verifying the statement and `#print axioms` output of `Solution`.

## Building and verifying in Lean 4

Requires [elan](https://github.com/leanprover/elan) (`leanprover/lean4:v4.36.0`, pinned in `lean-toolchain`).

```bash
lake exe cache get
lake build
lake env lean check_axioms.lean
```

> **Memory & build note:** Building the three kernel-checked Frostman certificate files (`FrostCertB.lean`, `FrostCertW76.lean`, `FrostCertW87.lean`) takes roughly 10–15 minutes in total and uses ~4–8 GB RAM per Lean process.

### Verified main theorem

```lean
FourNum.one_log2_log2sq_pisq_linearIndependent :
    LinearIndependent ℚ ![(1 : ℝ), Real.log 2, Real.log 2 ^ 2, Real.pi ^ 2]
```

There is **no `sorry`** (outside `Challenge.lean`'s deliberate placeholder), **no `native_decide`**, and **no unproved hypothesis**. Running `lake env lean check_axioms.lean` reports only the three standard Lean axioms:

```text
'FourNum.one_log2_log2sq_pisq_linearIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Overview of the Lean 4 formalization

| Area | Modules | Key results |
| --- | --- | --- |
| Foundations & matrix algebra | `Log2Irrational`, `Landen`, `Defs`, `DetA`, `Main` | `irrational_log_two`, `Li2_half`, `basis_reduction`, `det_Amat`, `Nmat_affine`, `shape_contra`, `criterion` |
| Non-vanishing mod $p$ | `CertA2`, `NVCert`, `NVClosed`, `NVBlockData`, `NVBlocks`, `NVCg`, `NVQc`, `NVRow`, `NVEntry`, `NVMain` | `nonVanishing` (Lemmas 5.1 & 5.2(1): Lucas block diagonalisation, 30 kernel-checked LU factorisations, 4 $\mathbb{Z}[t]$ Bézout identities) |
| Frostman dual bounds | `FrostLog`, `FrostAnalytic`, `FrostD2`, `FrostPot`, `FrostForm`, `FrostCert`, `FrostCertB`, `FrostCertW76`, `FrostCertW87`, `FrostMain` | `certB_D2` ($\le -0.9117$), `certW76_D2` ($\le -1.2865$), `certW87_D2` ($\le -1.2557$), checked via `decide +kernel` |
| Log-gas analytic reduction | `LogGasSeries`, `LogGasWKB`, `LogGasVandermonde`, `LogGasSmear`, `LogGasMain` | `logGasBound` (Lemmas 4.1 & 4.2), unconditional `analytic67` ($E = -1.448$) and `analytic78` ($E = -1.417$) |
| Denominator bounds & assembly | `DenomAlpha`, `DenomVal`, `DenomMain` | Purely algebraic 2-adic vanishing `val_two_Nmat_det`, odd-prime scaling `Drat_mul_Ndet_int`, `denom67` ($c_{\mathrm{den}} = 1.42846$), `denom78` ($c_{\mathrm{den}} = 1.39639$), and `linearIndependent_one_log2_log2sq_pisq_unconditional` |

### Scope note

The qualitative linear independence of $\{1, \log 2, (\log 2)^2, \pi^2\}$ over $\mathbb{Q}$ (Theorem A(1)) is unconditionally formalized and verified. The quantitative linear-independence measures of Theorem A (exponents $219.97$, $171.76$, and $169.15$) and Theorem B (all rational and imaginary quadratic bases $|\alpha| > 1$) are proved in `paper/fournum_paper.tex` and are not yet formalized in Lean.
