-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching

/-!
# Axiom Audit for `AnosovPinching`

Prints the Lean kernel axioms for every headline theorem, body theorem, and core
mathematical engine theorem across all four arcs. Every declaration must depend
solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Headline Introduction Theorems (all 7)
#print axioms AnosovPinching.thm_intro_detect
#print axioms AnosovPinching.thm_intro_3d
#print axioms AnosovPinching.thm_intro_4d
#print axioms AnosovPinching.thm_intro_4d_pointwise
#print axioms AnosovPinching.thm_intro_567
#print axioms AnosovPinching.global_one_fifth_pinching_dims_4_to_7
#print axioms AnosovPinching.thm_intro_volumes
#print axioms AnosovPinching.thm_intro_twofields
#print axioms AnosovPinching.thm_intro_planes

-- Arc 1: Anosov Detection & 3D Rigidity
#print axioms AnosovPinching.factorliouville_deduction
#print axioms AnosovPinching.fullvolumefactor_vol_eq
#print axioms AnosovPinching.measurablegreen_exponent_gap
#print axioms AnosovPinching.thm_detectanosov
#print axioms AnosovPinching.thm_greendetect
#print axioms AnosovPinching.thm_ballsgreen
#print axioms AnosovPinching.flatsheet_no_flat_torus_in_cyclic

-- Arc 2: Hyperbolic Bounds, Pole Duality & Curvature Pinching (Dims 4–7)
#print axioms AnosovPinching.j_strictMonoOn
#print axioms AnosovPinching.quadpole_dim4_kappa_7_2
#print axioms AnosovPinching.weightedradius_dim4_moment_bound
#print axioms AnosovPinching.integralallowance_dim4_6
#print axioms AnosovPinching.integralallowance_dim4_4
#print axioms AnosovPinching.angularenclosure_dim5
#print axioms AnosovPinching.angularenclosure_dim6
#print axioms AnosovPinching.angularenclosure_dim7
#print axioms AnosovPinching.dualpole_dim4_b11
#print axioms AnosovPinching.dualdimensions_dim5_b8
#print axioms AnosovPinching.dualdimensions_dim6_b6
#print axioms AnosovPinching.dualdimensions_dim7_b5
#print axioms AnosovPinching.quadpole_trace_bound
#print axioms AnosovPinching.quadpole_eq_zero_of_symPart_eq_zero
#print axioms AnosovPinching.quadpole_sphere_prod_ge
#print axioms AnosovPinching.quadpole_eigenvalue_det_ge_one
#print axioms AnosovPinching.dualpole_pointwise_diag
#print axioms AnosovPinching.dualpole_trace_lower
#print axioms AnosovPinching.dualpole_padding_criterion
#print axioms AnosovPinching.dualdimensions_mixture_variance
#print axioms AnosovPinching.geometricpole_trace_lower
#print axioms AnosovPinching.thm_diameterasymptote
#print axioms AnosovPinching.thm_shortinterpolation
#print axioms AnosovPinching.thm_axiscentre
#print axioms AnosovPinching.thm_heightselection
#print axioms AnosovPinching.thm_quadpole_dim4
#print axioms AnosovPinching.thm_weightedradius_dim4
#print axioms AnosovPinching.thm_varyingscale_dim4
#print axioms AnosovPinching.thm_integralallowance_dim4_6
#print axioms AnosovPinching.thm_integralallowance_dim4_4
#print axioms AnosovPinching.thm_angularenclosure_dim5
#print axioms AnosovPinching.thm_angularenclosure_dim6
#print axioms AnosovPinching.thm_angularenclosure_dim7
#print axioms AnosovPinching.thm_dualpole_dim4
#print axioms AnosovPinching.thm_localintegral_dim4
#print axioms AnosovPinching.thm_dualdimensions_dim5
#print axioms AnosovPinching.thm_dualdimensions_dim6
#print axioms AnosovPinching.thm_dualdimensions_dim7

-- Arc 3: Projection Times & Volume Spectra
#print axioms AnosovPinching.smoothmatched_P_symm
#print axioms AnosovPinching.smoothmatched_Q_symm
#print axioms AnosovPinching.smoothmatched_recover_blocks
#print axioms AnosovPinching.activequadrature_exact_mean
#print axioms AnosovPinching.activequadrature_contradiction
#print axioms AnosovPinching.middlevolume_gap_nonneg_iff
#print axioms AnosovPinching.middlevolume_limit_nonneg_and_eq
#print axioms AnosovPinching.tailspectra_poly_determined
#print axioms AnosovPinching.tailspectra_eta_pos
#print axioms AnosovPinching.shortmeasure_kernel_props
#print axioms AnosovPinching.shortmeasure_det_lower
#print axioms AnosovPinching.terminal_coefficients_exact
#print axioms AnosovPinching.thm_shortterminal
#print axioms AnosovPinching.thm_fullterminal
#print axioms AnosovPinching.thm_shortmeasure_rigidity

-- Arc 4: Interpolated Planes & Two-Vector Frame Walk
#print axioms AnosovPinching.four_roots_cubic
#print axioms AnosovPinching.curvature_vanish_of_invertible_P
#print axioms AnosovPinching.oneweight_bracket_reduction
#print axioms AnosovPinching.oneweight_involutivity_ineq
#print axioms AnosovPinching.oneweight_large_shift_exclusion
#print axioms AnosovPinching.oneweight_divergence_free
#print axioms AnosovPinching.fibreweight_ratio_convergence
#print axioms AnosovPinching.foldform_image_in_two_span
#print axioms AnosovPinching.skew3_has_nontrivial_kernel
#print axioms AnosovPinching.gronwall_zero_of_abs_deriv_le
#print axioms AnosovPinching.thm_graphbracket_nonzero
#print axioms AnosovPinching.thm_oneweight_divFree
#print axioms AnosovPinching.thm_oneweight_large_shift_none
#print axioms AnosovPinching.thm_ranktransport

-- Non-Vacuous Witnesses
#print axioms AnosovPinching.witness_poleOperator_nonzero
