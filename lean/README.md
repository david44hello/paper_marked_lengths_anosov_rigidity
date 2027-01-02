<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda.**

Partial formalization: all 7 headline introduction theorems and the global `1/5`-pinching theorem in dimensions 4–7 are formalized and checked with zero `sorry` and zero custom `axiom` declarations (using only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`), with all quantitative hyperbolic/pinching inequalities, finite-dimensional pole-duality and mixture-variance inequalities, symplectic block inversion, quadrature obstruction, midpoint log-determinant limits, spectral polynomial recovery, short-measure kernel/AM-GM bounds, four-roots cubic test, one-weight `L²` exclusion, fibre-weight convergence, simple-fold 2-form rank bound, Gronwall uniqueness, and ergodic Liouville uniqueness proved unconditionally from scratch, while Riemannian-geometric/PDE/cited bridges enter explicitly as typed hypothesis structures (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | all Lean files compile cleanly with zero `sorry`, zero warnings, and zero custom axioms | passed |
| `leanchecker` | Lean kernel replay on the full `AnosovPinching` library | passed |
| `nanoda` | independent proof checker (`0.4.31` bundled and `0.4.32` standalone) run on all 84 exported theorems | passed |
<!-- LIVE-LINKS-END -->

# Burns--Katok (1985) Conjecture Under Global 1/5-Pinching in Dimensions 4--7

Theorem numbers and labels as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_marked_lengths_anosov_rigidity).

**Partial formalization (Lean 4 `v4.37.1`, Mathlib `v4.37.1`).** All Lean files build cleanly with zero `sorry`, zero warnings, zero custom `axiom` declarations, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem numbers and labels refer to version 2 of the paper (11,716 lines, 66 numbered theorem and corollary environments: 7 introduction summary theorems and 59 body theorems/corollaries).

No unconditional Lean proof of the manifold-level Riemannian-geometric and PDE theorems is claimed here. External published theorems (D'Ambrosio, Wu--Peng, Guillarmou--Knieper--Lefeuvre, Cantrell--Reyes, Croke--Kleiner, Klingenberg, Mañé, Contreras--Gambaudo--Iturriaga--Paternain, Pesin, Ledrappier--Strelcyn, Bowen--Ruelle, Gelfert--Ruggiero, Mamani--Ruggiero, Lobry, Hörmander, and companion papers) and unformalized differential-geometric bridges enter explicitly as typed hypothesis structures (`AnosovDetectionBridge`, `HeightFieldBridge`, `PoleRigidityBridge`, `ProjectionVolumesBridge`, `TwoFieldsFrameBridge`, `InterpolatedPlanesBridge`), never as `axiom` declarations. All 66 printed environments and all open geometric bridges are documented transparently in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`WHAT_TO_READ.md`](WHAT_TO_READ.md), and [`AUDIT.md`](AUDIT.md).

## What is proved unconditionally from Lean's three standard axioms

1. **Hyperbolic comparison & all 11 certified numerical pinching inequalities (`AnosovPinching/HyperbolicBounds.lean`):**
   - Exact definition and analytical properties of `j(t) = t coth t - 1` (`j_eq_exp_form`, `j_pos`, `j_nonneg`, `j_strictMonoOn`), `L_*(n) = 2 √(n - 1) / (n - √(n - 1))`, `J_n = arsinh √(n / (n + 1))`, `C_n^∘` upper bound `(n - 1)^(1 - 1/n) / (n + 1 - (n - 1)^(1 - 1/n))`, `arcosh 2 < 1.317`, `J_n` upper bounds for `n = 4, 5, 6, 7`.
   - Certified numerical bounds for Theorem `quadpole` (`κ = 7/2` in 4D: `quadpole_dim4_kappa_7_2`), Theorem `weightedradius` (`(7/10) F(t) + (11/20) t ≤ 61/60` on `[1, 7/4]`: `weightedradius_dim4_moment_bound`), Theorem `integralallowance` (`(6, 1/1000)` and `(4, 1/4)` in 4D: `integralallowance_dim4_6`, `integralallowance_dim4_4`), Theorem `angularenclosure` (`(5, 11/2)`, `(6, 4)`, `(7, 7/2)`: `angularenclosure_dim5`, `angularenclosure_dim6`, `angularenclosure_dim7`), Theorem `dualpole` (`b = 11, ε = 1/40, A = 50/21` in 4D: `dualpole_dim4_b11`), and Theorem `dualdimensions` (`(5, 8)`, `(6, 6)`, `(7, 5)` with `ε = 1/1000`: `dualdimensions_dim5_b8`, `dualdimensions_dim6_b6`, `dualdimensions_dim7_b5`).

2. **Pole duality, quadpole determinant minimum, and mixture variance (`AnosovPinching/PoleDuality.lean`):**
   - Theorem `quadpole` trace comparison (`quadpole_trace_bound`: `‖D‖_HS² ≤ L tr(D)` and `quadpole_eq_zero_of_symPart_eq_zero`: `D = 0 → E = 0`) and exact eigenvalue determinant minimum (`quadpole_sphere_prod_ge`, `quadpole_eigenvalue_det_ge_one`: for `0 < L < L_*(n)` and `∑ λ_i² ≤ L ∑ λ_i`, every `1 + λ_i > 0` and `∏ (1 + λ_i) ≥ 1`, with equality iff every `λ_i = 0`, proved via compactness + 2D coordinate-rotation stationarity + Cauchy--Schwarz).
   - Theorem `dualpole` pointwise spectral bound (`dualpole_pointwise_diag`: `0 ≤ d_Q(s) ≤ (n/2) h_Q`), trace lower bound (`dualpole_trace_lower`), bounded-density padding lemma (`dualpole_padding_criterion`), determinant sign conclusion (`det_gt_one_of_inv_rpow_lt_one`), and Theorem `geometricpole` strict improvement (`geometricpole_trace_lower`).
   - Theorem `dualdimensions` mixture variance inequality (`dualdimensions_mixture_variance`: `∑ w_k W_k ‖z_k‖² ≤ J² / (1 - (1 - 1/A)²)` for zero-mean vectors in a ball of radius `J` and densities `0 ≤ W_k ≤ A`).

3. **Projection-time & volume-spectra algebraic/analytic engines (`AnosovPinching/ProjectionVolumes.lean`):**
   - Theorem `smoothmatched`: symmetry of `P = B C⁻¹` and `-C⁻¹ D`, and unique recovery of `(A, B, D, C)` from the symplectic Hessian (`smoothmatched_P_symm`, `smoothmatched_Q_symm`, `smoothmatched_recover_blocks`).
   - Theorem `activequadrature`: exact evaluation of `|Lᵀ s + g|² - 1` under any degree-2 exact signed quadrature and contradiction with strictly positive round mean (`activequadrature_exact_mean`, `activequadrature_contradiction`).
   - Theorem `middlevolume`: nonnegativity equivalence `g ≥ 0 ↔ V_{1/2}² ≤ V_0 V_1` and exact `L ↓ 0` spectral limit `log(∏ ((1 + h_i)/2 + p_i/4) / √(∏ h_i)) ≥ 0` with equality iff `h_i = 1` and `p_i = 0` (`middlevolume_gap_nonneg_iff`, `middlevolume_limit_nonneg_and_eq`).
   - Theorem `tailspectra`: unique determination of degree-`d` normalized spectral polynomials from `d` distinct nonzero weights (`tailspectra_poly_determined`) and strict positivity of `η² / 18` (`tailspectra_eta_pos`).
   - Theorem `shortmeasure`: exact kernel derivatives `φ_t(0) = φ_t'(0) = 0`, `φ_t''(0) = t²/2`, nonnegativity on `[0, 1]`, and pointwise AM-GM determinant lower bound (`shortmeasure_kernel_props`, `shortmeasure_det_lower`).

4. **Interpolated planes, fold rank obstruction, and Gronwall uniqueness (`AnosovPinching/InterpolatedPlanes.lean`):**
   - Theorem `graphbracket`: the **Four Roots Test** (`four_roots_cubic`) and curvature annihilation for invertible `P` (`curvature_vanish_of_invertible_P`).
   - Theorem `oneweight`: quadratic bracket reduction `δ_h U = (1 + s) ℛ` (`oneweight_bracket_reduction`), `L²` inequality `2 √(1 + s) ‖ℛ‖₂ ≤ ‖D‖₂ + (1/2) ‖ℒ‖₂` (`oneweight_involutivity_ineq`), large-shift exclusion under `‖ℒ‖₂ < 4 ‖ℛ‖₂` (`oneweight_large_shift_exclusion`), and divergence-free rigidity (`oneweight_divergence_free`).
   - Theorem `fibreweight`: exponential ratio convergence `|s_j - f_*/g_*| ≤ C e^{-2T}` (`fibreweight_ratio_convergence`).
   - Theorem `foldform`: alternating 2-form vanishing on a codimension-1 subspace has image inside `span {e, M e}` (rank `≤ 2`, `foldform_image_in_two_span`), plus `3 × 3` skew-symmetric kernel existence (`skew3_has_nontrivial_kernel`).
   - Theorem `ranktransport`: two-sided Gronwall uniqueness (`gronwall_zero_of_abs_deriv_le`) and intermediate rank exclusion `rank P_t ∈ {0, 1, n - 1}` (`thm_ranktransport`).

5. **Anosov detection ergodic & group deductions (`AnosovPinching/AnosovDetection.lean`):**
   - Theorem `factorliouville`: complete ergodic-theory proof of `h_* m_N = m_M`, `L_ψ(m_N) = L_φ(m_M)`, and equilibrium-state uniqueness of `m_N` (`factorliouville_deduction`).
   - Theorem `fullvolumefactor`: volume equality `vol(M) = vol(N)` (`fullvolumefactor_vol_eq`).
   - Theorem `flatsheet`: group-theoretic impossibility of embedding `ℤ³` injectively into `ℤ` (`flatsheet_no_flat_torus_in_cyclic`).

6. **Headline theorems & concrete compiled witnesses (`AnosovPinching/CurvaturePinching.lean`, `AnosovDetection.lean`, `ProjectionVolumes.lean`, `InterpolatedPlanes.lean`, `Witnesses.lean`):**
   - All 7 introduction theorems (`thm_intro_detect`, `thm_intro_3d`, `thm_intro_4d`, `thm_intro_567`, `thm_intro_volumes`, `thm_intro_twofields`, `thm_intro_planes`) and the title corollary `global_one_fifth_pinching_dims_4_to_7`, conditional on the explicit typed geometric bridges.
   - `AnosovPinching/Witnesses.lean` compiles concrete non-vacuous witnesses for every input structure (`hyperbolicManifold`, `hyperbolicSelfPair`, `witnessSphereLaw4`, `witness_poleOperator_nonzero`, etc.).

## Guide and claim map

- [`WHAT_TO_READ.md`](WHAT_TO_READ.md): proof architecture, module guide, explicit list of assumed geometric bridges and external references, and compiled witnesses.
- [`AUDIT.md`](AUDIT.md): automated verification record (`lake build`, `PrintAxioms.lean`, `leanchecker`, `nanoda 0.4.31` & `0.4.32`, `source_check`).
- [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv): line-by-line mapping of all 66 numbered theorem and corollary environments of version 2.

## How to verify

Lean and Mathlib are pinned to `v4.37.1` (`lean-toolchain` and `lake-manifest.json`). From this directory:

```sh
lake build AnosovPinching
lake env lean PrintAxioms.lean
lake env leanchecker AnosovPinching
```

Expected result: `lake build AnosovPinching` exits 0 with zero warnings and zero `sorry`, every `#print axioms` line in `PrintAxioms.lean` reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms, and all 84 exported theorems pass both `leanchecker` and independent `nanoda` verification.

## Rights and attribution

Copyright (C) Dave Goel 2026--now. All rights reserved for new Lean work and documentation. See [`LICENSE`](../LICENSE).
