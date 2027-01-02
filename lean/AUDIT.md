# Automated Verification Audit — `AnosovPinching`

- **Paper:** *Burns--Katok (1985) Conjecture Holds Under Global 1/5-Pinching in Dimensions 4--7* (version 2, Zenodo `25856008`, commit `a96c914b0030b99b89d270258d472950262639bb`)
- **Lean / Mathlib toolchain:** `leanprover/lean4:v4.37.1` / `mathlib4` `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Library root:** `AnosovPinching` (10 Lean source files, all using the Lean 4 `module` system with `autoImplicit = false` and `relaxedAutoImplicit = false`)

## Automated Machine Checks

| Check | Command / Tool | Result | Notes |
| --- | --- | --- | --- |
| Full build | `lake build AnosovPinching` | **PASS** (exit 0) | 6,841 jobs, 0 errors, 0 warnings, 0 `sorry` |
| Axiom audit | `lake env lean PrintAxioms.lean` | **PASS** (exit 0) | 84/84 declarations depend solely on `[propext, Classical.choice, Quot.sound]` (or no axioms); 0 custom `axiom` declarations |
| Lean kernel replay | `lake env leanchecker AnosovPinching` | **PASS** (exit 0, 25 s) | Full module kernel replay |
| Independent checker (`nanoda` bundled) | `nanoda_bin 0.4.31` on `leanexport` of all 84 declarations (187 MiB export) | **PASS** (exit 0) | `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` |
| Independent checker (`nanoda` standalone) | `nanoda_bin 0.4.32` on `leanexport` of all 84 declarations (187 MiB export) | **PASS** (exit 0) | `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` |
| Source hygiene check | `module` headers, line-count limits, zero `sorryAx`, zero `debug.skipKernelTC` | **PASS** | 10 Lean files, 0 complaints |

## Scope Summary

- **Headline introduction theorems covered:** 7 of 7 (`thm:intro-detect`, `thm:intro-3d`, `thm:intro-4d`, `thm:intro-567`, `thm:intro-volumes`, `thm:intro-twofields`, `thm:intro-planes`) plus title corollary (`global_one_fifth_pinching_dims_4_to_7`), all conditional on explicit typed geometric/published-literature bridge structures.
- **Total printed theorem/corollary environments in version 2:** 66 (7 introduction + 59 body), mapped line-by-line in `CLAIM_MAP.tsv`.
- **Unconditionally proved core engines (from Lean's 3 standard axioms, zero geometric assumptions):**
  - Hyperbolic comparison analysis (`j`, `L_*`, `J_n`, `C_n^∘`) and all 11 certified numerical pinching inequalities (`HyperbolicBounds.lean`).
  - Quadpole trace comparison, eigenvalue determinant minimum, dual-pole pointwise spectral bound, trace lower bound, bounded-density padding criterion, mixture variance inequality, and geometric-pole improvement (`PoleDuality.lean`).
  - Symplectic contact block inversion, exact degree-2 spherical quadrature obstruction, midpoint log-determinant limit, polynomial spectral recovery, and short-measure kernel & AM-GM determinant bound (`ProjectionVolumes.lean`).
  - Four Roots cubic theorem, curvature annihilation, one-weight bracket reduction and `L²` large-shift/divergence-free obstructions, fibre-weight exponential convergence, simple-fold 2-form rank `≤ 2`, `3 × 3` skew-symmetric kernel, and two-sided Gronwall uniqueness (`InterpolatedPlanes.lean`).
  - Ergodic Liouville pushforward & equilibrium uniqueness, volume equality, exponent gap, and `ℤ³ ↛ ℤ` flat-torus exclusion (`AnosovDetection.lean`).
  - Compiled non-vacuous witnesses for every input structure (`Witnesses.lean`).
- **Explicit typed bridges (not `axiom`s):** `AnosovDetectionBridge`, `HeightFieldBridge`, `PoleRigidityBridge`, `ProjectionVolumesBridge`, `TwoFieldsFrameBridge`, `InterpolatedPlanesBridge`.
