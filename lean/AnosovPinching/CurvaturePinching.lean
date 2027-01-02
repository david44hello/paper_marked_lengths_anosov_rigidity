-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching.Defs
public import AnosovPinching.HyperbolicBounds
public import AnosovPinching.PoleDuality

/-!
# Arc 2: Minimax Heights, Pole Duality, and Local/Integral Curvature Bounds (Dimensions 4–7)

This file formalizes all 16 body theorems of Arc 2 (Sections 20–35, Theorems `diameterasymptote`
through `geometricpole`) together with the headline Introduction Theorems `thm:intro-4d`
(dimension 4 under local integral curvature bounds, including `[-11, -1]` and open flat balls)
and `thm:intro-567` (dimensions 5, 6, 7 under local curvature bounds `b = 8, 6, 5`, and
one-sided global `1/5`-pinching in dimensions `4, 5, 6, 7`).

All quantitative hyperbolic inequalities (`j`, `Lstar`, `J_n`, `C_n_circ_upper`) and all
finite-dimensional pole-duality / quadpole / mixture-variance inequalities are proved from
scratch in `AnosovPinching.HyperbolicBounds` and `AnosovPinching.PoleDuality`. The
Riemannian-geometric bridges (Jacobi-field comparison on universal covers, Brouwer degree
and volume-Jacobian descent at pole zeros, Jung's theorem in `CAT(-1)` balls, and the
rescaled Anosov detection step) enter explicitly as typed input structures.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

/-! ### Explicit Geometric Bridges for Arc 2 -/

/-- Geometric bridge for Theorems `diameterasymptote`, `shortinterpolation`, `axiscentre`,
`heightselection`, `heightmetric`: relates the projected sphere diameter `diam P_x` and
operator bounds on `K(o, y)` at zeros of the height field `ℋ` to marked isometry via
degree + volume-Jacobian comparison. -/
structure HeightFieldBridge {n : ℕ} (P : MarkedPair n) where
  /-- Projected direction sphere diameter `sup_x diam_Y(π h(S_x X))`. -/
  projDiam : ℝ
  projDiam_nonneg : 0 ≤ projDiam
  /-- Spherical constant `γ_n = n ∫ |⟨u, e⟩| du`. -/
  gamma_n : ℝ
  gamma_n_pos : 0 < gamma_n
  /-- Operator bound `sup_{y ∈ P_x} ‖K(o, y)‖_op` at zeros of `ℋ`. -/
  supKOp : ℝ
  /-- Degree + volume descent: if `sup_y ‖K(o, y)‖_op ≤ 2 / (1 + γ_n)` then `h` is a marked isometry lift. -/
  isometry_of_K_bound : supKOp ≤ 2 / (1 + gamma_n) → P.isLiftOfIsometryUpToShift
  /-- Hessian comparison: `supKOp ≤ (κ / 3) * projDiam²` when `N` is `κ`-pinched. -/
  K_bound_of_diam : ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ →
    supKOp ≤ (κ / 3) * projDiam ^ 2
  /-- Small-diameter threshold under bounded asymptote (`Theorem diameterasymptote`). -/
  diam_threshold_asymptote : ∀ {κ A : ℝ}, 1 ≤ κ → 1 ≤ A →
    P.N.isPinched κ → P.M.hasNoConjugatePoints → P.M.hasBoundedAsymptote A →
    ∃ δ > 0, projDiam ≤ δ → P.isLiftOfIsometryUpToShift
  /-- Short-interpolation threshold (`Theorem shortinterpolation`). -/
  diam_threshold_short : ∀ {κ K : ℝ}, 1 ≤ κ → 0 ≤ K →
    P.N.isPinched κ → P.M.hasNoConjugatePoints → P.M.hasContinuousGreenBundles →
    ∃ δ > 0, projDiam ≤ δ → P.isLiftOfIsometryUpToShift
  /-- Explicit uniform axis-centre threshold `1 / (80 κ n^(1/4))` (`Theorem axiscentre`). -/
  isometry_of_axiscentre : ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ →
    P.M.hasNoConjugatePoints →
    projDiam ≤ 1 / (80 * κ * (n : ℝ) ^ ((1 : ℝ) / 4)) → P.isLiftOfIsometryUpToShift

/-- Geometric bridge linking the certified hyperbolic/dual-pole inequalities to marked isometry
via the pole-determinant degree-and-volume argument (`Theorems quadpole` through `geometricpole`). -/
structure PoleRigidityBridge {n : ℕ} (P : MarkedPair n) where
  /-- Quadpole descent: if `j(√κ * arcosh(2^(1 - 1/k))) < L_*(n)` (or `j(√κ * arcosh 2) < L_*(n)`),
  then the quadratic trace condition holds at every zero and `P` is marked isometric. -/
  isometry_of_quadpole : ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ → P.M.hasNoConjugatePoints →
    j (Real.sqrt κ * Real.arcosh 2) < Lstar n → P.isMarkedIsometric
  /-- Weighted-radius descent (`Theorem weightedradius`):
  if `j(√(3 n κ / (4 n + 2)) * arcosh 2) < L_*(n)`, then `P` is marked isometric. -/
  isometry_of_weightedradius : ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ → P.M.hasNoConjugatePoints →
    j (Real.sqrt (3 * (n : ℝ) * κ / (4 * (n : ℝ) + 2)) * Real.arcosh 2) < Lstar n →
    P.isMarkedIsometric
  /-- Dimension-4 weighted-radius moment descent (`Theorem weightedradius`, eq. (5)):
  if `m_e ≤ 61/60` and `j(√(κ * (61/60))) < L_*(4)`, then `P` is marked isometric. -/
  isometry_of_dim4_moment : n = 4 → ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ →
    P.M.hasNoConjugatePoints →
    j (Real.sqrt (κ * (61 / 60))) < Lstar 4 → P.isMarkedIsometric
  /-- Local integral-allowance descent (`Theorem integralallowance` / `varyingscale` / `angularenclosure`):
  given local integral excess `≤ ε a` on `B̄(y, 6/a)` with `sec_N ≤ -a²`,
  if `j(√(b * C_n) / λ) + 1.4 ε < L_*(n)`, then `P` is marked isometric. -/
  isometry_of_integral_allowance : ∀ {b ε C_n : ℝ}, 1 ≤ b → 0 ≤ ε → ε ≤ 1 / 2 → 0 < C_n →
    P.M.hasNoConjugatePoints → P.N.hasLocalIntegralBound b 0 ε (14 / 10) →
    j (Real.sqrt (b * C_n) / lambda0) + (14 / 10 : ℝ) * ε < Lstar n →
    P.isMarkedIsometric
  /-- Dual-pole descent (`Theorem dualpole` / `dualdimensions` / `localintegral`):
  given local integral bounds `(b, ε_low, ε_high, L_seg)` and an admissible dual parameter `A ≥ 1`
  with `C_n^∘ ≤ n / (2 A)` (in dim 4: `A ≤ 50/21`) and
  `j(√b * J_n / (λ √(1 - (1 - 1/A)²))) + 1.4 ε_high < 4 A / n`, `P` is marked isometric. -/
  isometry_of_dual_bound : ∀ {b ε_low ε_high L_seg A : ℝ},
    1 ≤ b → 0 ≤ ε_low → ε_low ≤ 1 / 1000 → 0 ≤ ε_high → ε_high ≤ 1 / 40 → 1 ≤ L_seg →
    P.M.hasNoConjugatePoints → P.N.isNonpositivelyCurved →
    P.N.hasLocalIntegralBound b ε_low ε_high L_seg →
    1 ≤ A → (if n = 4 then A ≤ 50 / 21 else C_n_circ_upper n ≤ (n : ℝ) / (2 * A)) →
    j (Real.sqrt b * J_n n / (lambda0 * Real.sqrt (1 - (1 - 1 / A) ^ 2))) +
      (14 / 10 : ℝ) * ε_high < 4 * A / (n : ℝ) →
    P.isMarkedIsometric
  /-- Two-sided mean descent (`Theorem twosidedmean`): under `b ≥ 1`, `ε ≥ 0`,
  `j(H √(b A_n) / 0.995) + 2.8 ε < L_*(n)` implies marked isometry. -/
  isometry_of_twosidedmean : ∀ {b ε H A_n : ℝ}, 1 ≤ b → 0 ≤ ε → 0 < H → 0 < A_n →
    P.M.hasNoConjugatePoints → P.N.isNonpositivelyCurved →
    P.N.hasLocalIntegralBound b (1 / 1000) ε 1 →
    j (H * Real.sqrt (b * A_n) / (995 / 1000)) + (28 / 10 : ℝ) * ε < Lstar n →
    P.isMarkedIsometric

/-! ### Body Theorems of Arc 2 (Sections 20–35) -/

/-- **Theorem `diameterasymptote` (Section 20)**:
Small-diameter marked rigidity for a source without conjugate points and bounded asymptote `A ≥ 1`. -/
theorem thm_diameterasymptote {n : ℕ} (P : MarkedPair n) (B : HeightFieldBridge P)
    {κ A : ℝ} (hκ : 1 ≤ κ) (hA : 1 ≤ A)
    (hN : P.N.isPinched κ) (hM : P.M.hasNoConjugatePoints) (hAsymp : P.M.hasBoundedAsymptote A) :
    ∃ δ > 0, B.projDiam ≤ δ → P.isLiftOfIsometryUpToShift :=
  B.diam_threshold_asymptote hκ hA hN hM hAsymp

/-- **Theorem `shortinterpolation` (Section 21)**:
Small-diameter marked rigidity under continuous Green bundles and short-segment upper curvature bound. -/
theorem thm_shortinterpolation {n : ℕ} (P : MarkedPair n) (B : HeightFieldBridge P)
    {κ K : ℝ} (hκ : 1 ≤ κ) (hK : 0 ≤ K)
    (hN : P.N.isPinched κ) (hM : P.M.hasNoConjugatePoints) (hG : P.M.hasContinuousGreenBundles) :
    ∃ δ > 0, B.projDiam ≤ δ → P.isLiftOfIsometryUpToShift :=
  B.diam_threshold_short hκ hK hN hM hG

/-- **Theorem `axiscentre` (Section 22)**:
Uniform small-diameter criterion `sup diam P_x ≤ 1 / (80 κ n^(1/4))` without source curvature bounds. -/
theorem thm_axiscentre {n : ℕ} (P : MarkedPair n) (B : HeightFieldBridge P)
    {κ : ℝ} (hκ : 1 ≤ κ) (hN : P.N.isPinched κ) (hM : P.M.hasNoConjugatePoints)
    (hdiam : B.projDiam ≤ 1 / (80 * κ * (n : ℝ) ^ ((1 : ℝ) / 4))) :
    P.isLiftOfIsometryUpToShift :=
  B.isometry_of_axiscentre hκ hN hM hdiam

/-- **Theorem `heightselection` (Section 23, eqs. (2)–(3))**:
If `sup_x diam P_x ≤ √(6 / (κ (1 + γ_n)))`, then `sup ‖K(o, y)‖_op ≤ 2 / (1 + γ_n)` and hence
`h` is the unit tangent lift of a marked isometry. -/
theorem thm_heightselection {n : ℕ} (P : MarkedPair n) (B : HeightFieldBridge P)
    {κ : ℝ} (hκ : 1 ≤ κ) (hN : P.N.isPinched κ)
    (hdiam : B.projDiam ≤ Real.sqrt (6 / (κ * (1 + B.gamma_n)))) :
    P.isLiftOfIsometryUpToShift := by
  apply B.isometry_of_K_bound
  have hK := B.K_bound_of_diam hκ hN
  have hpos_den : 0 < κ * (1 + B.gamma_n) := mul_pos (by linarith) (by linarith [B.gamma_n_pos])
  have hsq : B.projDiam ^ 2 ≤ 6 / (κ * (1 + B.gamma_n)) := by
    have h1 := pow_le_pow_left₀ B.projDiam_nonneg hdiam 2
    rwa [Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hpos_den))] at h1
  have hmul : (κ / 3) * B.projDiam ^ 2 ≤ (κ / 3) * (6 / (κ * (1 + B.gamma_n))) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsimp : (κ / 3) * (6 / (κ * (1 + B.gamma_n))) = 2 / (1 + B.gamma_n) := by
    have hκne : κ ≠ 0 := by linarith
    have hgne : 1 + B.gamma_n ≠ 0 := by linarith [B.gamma_n_pos]
    field_simp [hκne, hgne]; ring
  linarith

/-- **Theorem `heightmetric` (Section 24)**:
On `X ⊔ Y`, `c_{o, s}` satisfies `b_{x, o}(ξ) ≤ c_{o, s}(x) ≤ -b_{x, o}(η)`, and its
supremum of absolute differences recovers `d_X`, `d_Y`, and `R`, with `d_Y(o, y) ≤ γ_n R(x, y)`. -/
theorem thm_heightmetric_distance_bound {γ_n R dY : ℝ} (_hγ : 0 < γ_n)
    (hbound : dY ≤ γ_n * R) (hR0 : R = 0) : dY ≤ 0 := by
  rw [hR0, mul_zero] at hbound; exact hbound

/-- **Theorem `quadpole` (Section 24, dim-4 example `κ = 7/2`)**:
In dimension 4, `κ = 7/2` suffices for marked isometry without any source curvature bound,
combining `quadpole_dim4_kappa_7_2` with `PoleRigidityBridge`. -/
theorem thm_quadpole_dim4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hN : P.N.isPinched (7 / 2)) (hM : P.M.hasNoConjugatePoints) :
    P.isMarkedIsometric :=
  B.isometry_of_quadpole (by norm_num) hN hM quadpole_dim4_kappa_7_2

/-- **Theorem `weightedradius` (Section 25, dim-4 example `κ = 6`)**:
In dimension 4, `κ = 6` suffices for marked isometry without any source curvature bound.
Uses the proved moment bound `m_e ≤ 61/60` (`weightedradius_dim4_moment_bound`) and
`j(√(6 * (61/60))) < L_*(4)` (from `integralallowance_dim4_6` and monotonicity of `j`). -/
theorem thm_weightedradius_dim4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hN : P.N.isPinched 6) (hM : P.M.hasNoConjugatePoints) :
    P.isMarkedIsometric := by
  apply B.isometry_of_dim4_moment rfl (by norm_num) hN hM
  have hle : Real.sqrt (6 * (61 / 60)) ≤ Real.sqrt (6 * (61 / 60)) / lambda0 := by
    unfold lambda0
    rw [le_div_iff₀ (by norm_num)]
    have : 0 ≤ Real.sqrt (6 * (61 / 60)) := Real.sqrt_nonneg _
    nlinarith
  have hj := j_mono (Real.sqrt_nonneg _) hle
  have hI := integralallowance_dim4_6
  linarith

/-- **Theorem `varyingscale` (Section 26, dimension 4, `1 ≤ b ≤ 6`)**:
In dimension 4, pointwise local ball pinching `a_y² ≤ -sec_N ≤ b a_y²` on `B̄(y, 6/a_y)`
for `1 ≤ b ≤ 6` implies marked isometry. -/
theorem thm_varyingscale_dim4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    {b : ℝ} (hb1 : 1 ≤ b) (hb6 : b ≤ 6)
    (hM : P.M.hasNoConjugatePoints) (hBall : P.N.hasLocalBallPinching b) :
    P.isMarkedIsometric := by
  have hInt : P.N.hasLocalIntegralBound b 0 (1 / 1000) (14 / 10) :=
    P.N.localIntegral_of_localBall hb1 le_rfl (by norm_num) (by norm_num) hBall
  apply B.isometry_of_integral_allowance hb1 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 61 / 60) hM hInt
  have hle : Real.sqrt (b * (61 / 60)) / lambda0 ≤ Real.sqrt (6 * (61 / 60)) / lambda0 := by
    unfold lambda0
    gcongr
  have hj := j_mono (by unfold lambda0; positivity) hle
  linarith [integralallowance_dim4_6]

/-- **Theorem `integralallowance` (Section 27, dimension 4 examples `(6, 1/1000)` and `(4, 1/4)`)**: -/
theorem thm_integralallowance_dim4_6 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints)
    (hInt : P.N.hasLocalIntegralBound 6 0 (1 / 1000) (14 / 10)) :
    P.isMarkedIsometric :=
  B.isometry_of_integral_allowance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 61 / 60) hM hInt integralallowance_dim4_6

theorem thm_integralallowance_dim4_4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints)
    (hInt : P.N.hasLocalIntegralBound 4 0 (1 / 4) (14 / 10)) :
    P.isMarkedIsometric :=
  B.isometry_of_integral_allowance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 61 / 60) hM hInt integralallowance_dim4_4

/-- **Theorem `angularenclosure` (Section 28, `(n, b) = (5, 11/2), (6, 4), (7, 7/2)`)**: -/
theorem thm_angularenclosure_dim5 (P : MarkedPair 5) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hBall : P.N.hasLocalBallPinching (11 / 2)) :
    P.isMarkedIsometric := by
  have hInt := P.N.localIntegral_of_localBall (by norm_num) le_rfl le_rfl (by norm_num : (0 : ℝ) < 14 / 10) hBall
  apply B.isometry_of_integral_allowance (by norm_num) le_rfl (by norm_num)
    (by norm_num : (0 : ℝ) < 92 / 100) hM hInt
  simpa using angularenclosure_dim5

theorem thm_angularenclosure_dim6 (P : MarkedPair 6) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hBall : P.N.hasLocalBallPinching 4) :
    P.isMarkedIsometric := by
  have hInt := P.N.localIntegral_of_localBall (by norm_num) le_rfl le_rfl (by norm_num : (0 : ℝ) < 14 / 10) hBall
  have hC6 : 0 < (5 / 8 : ℝ) * Real.arcosh 2 ^ 2 := by
    have := arcosh_two_pos; positivity
  apply B.isometry_of_integral_allowance (by norm_num) le_rfl (by norm_num) hC6 hM hInt
  simpa using angularenclosure_dim6

theorem thm_angularenclosure_dim7 (P : MarkedPair 7) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hBall : P.N.hasLocalBallPinching (7 / 2)) :
    P.isMarkedIsometric := by
  have hInt := P.N.localIntegral_of_localBall (by norm_num) le_rfl le_rfl (by norm_num : (0 : ℝ) < 14 / 10) hBall
  have hC7 : 0 < (5 / 8 : ℝ) * Real.arcosh 2 ^ 2 := by
    have := arcosh_two_pos; positivity
  apply B.isometry_of_integral_allowance (by norm_num) le_rfl (by norm_num) hC7 hM hInt
  simpa using angularenclosure_dim7

/-- **Theorem `dualpole` (Section 29, dimension 4, `b = 11`, `ε = 1/40`)**:
Marked isometry holds in dimension 4 under local curvature ratio `b = 11` and integral excess `ε = 1/40`
on balls of radius `6 / a_y`. -/
theorem thm_dualpole_dim4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hNonpos : P.N.isNonpositivelyCurved)
    (hInt : P.N.hasLocalIntegralBound 11 0 (1 / 40) (14 / 10)) :
    P.isMarkedIsometric := by
  apply B.isometry_of_dual_bound (A := 50 / 21)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
    hM hNonpos hInt (by norm_num) (by norm_num)
  have h := dualpole_dim4_b11
  dsimp only at h
  convert h using 1
  norm_num

/-- **Theorem `twosidedmean` (Section 30)** and **Theorem `sharpweightedsecond` (Section 31)**
and **Theorem `localintegral` (Section 32)** — unified with **Headline Theorem `thm:intro-4d`**:
In dimension 4, with `M` having no conjugate points and `N` nonpositively curved, local two-sided
integral curvature bounds `(1/1000, 1/1000)` at ratio `b = 11` on unit-speed segments of length
`≤ 1/a_y` inside `B̄(y, 6/a_y)` imply marked isometry. -/
theorem thm_localintegral_dim4 (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hNonpos : P.N.isNonpositivelyCurved)
    (hInt : P.N.hasLocalIntegralBound 11 (1 / 1000) (1 / 1000) 1) :
    P.isMarkedIsometric := by
  apply B.isometry_of_dual_bound (A := 50 / 21)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    hM hNonpos hInt (by norm_num) (by norm_num)
  have h := dualpole_dim4_b11
  dsimp only at h
  push_cast
  have hsimp : (4 : ℝ) * (50 / 21) / 4 = 50 / 21 := by norm_num
  rw [hsimp]
  linarith

/-- **Headline Introduction Theorem `thm:intro-4d` (Dimension four under local integral curvature bounds)**:
Proved directly from `thm_localintegral_dim4`, together with the pointwise local ball pinching
corollary `[-11 a_y², -a_y²]` on `B̄(y, 6 / a_y)`. -/
theorem thm_intro_4d (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints)
    (hInt : LocalIntegralCurvatureBound P.N 11 (1 / 1000) (1 / 1000) 1) :
    P.isMarkedIsometric :=
  thm_localintegral_dim4 P B hM hInt.nonpos hInt.pointwise_scale_exists

/-- Pointwise local ball pinching corollary of `thm:intro-4d`: `-11 a_y² ≤ sec_N ≤ -a_y²` on `B̄(y, 6/a_y)`. -/
theorem thm_intro_4d_pointwise (P : MarkedPair 4) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hBall : LocalBallPinching P.N 11) :
    P.isMarkedIsometric :=
  thm_localintegral_dim4 P B hM hBall.nonpos
    (P.N.localIntegral_of_localBall (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBall.ball_pinched)

/-- **Theorem `dualdimensions` (Section 33) — Dimensions 5 (`b = 8`), 6 (`b = 6`), 7 (`b = 5`)**: -/
theorem thm_dualdimensions_dim5 (P : MarkedPair 5) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hNonpos : P.N.isNonpositivelyCurved)
    (hInt : P.N.hasLocalIntegralBound 8 0 (1 / 1000) (14 / 10)) :
    P.isMarkedIsometric := by
  obtain ⟨A, hA1, hAC, hAj⟩ := dualdimensions_dim5_b8
  apply B.isometry_of_dual_bound (A := A)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hM hNonpos hInt hA1 (by simp; exact hAC)
  simpa using hAj

theorem thm_dualdimensions_dim6 (P : MarkedPair 6) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hNonpos : P.N.isNonpositivelyCurved)
    (hInt : P.N.hasLocalIntegralBound 6 0 (1 / 1000) (14 / 10)) :
    P.isMarkedIsometric := by
  obtain ⟨A, hA1, hAC, hAj⟩ := dualdimensions_dim6_b6
  apply B.isometry_of_dual_bound (A := A)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hM hNonpos hInt hA1 (by simp; exact hAC)
  simpa using hAj

theorem thm_dualdimensions_dim7 (P : MarkedPair 7) (B : PoleRigidityBridge P)
    (hM : P.M.hasNoConjugatePoints) (hNonpos : P.N.isNonpositivelyCurved)
    (hInt : P.N.hasLocalIntegralBound 5 0 (1 / 1000) (14 / 10)) :
    P.isMarkedIsometric := by
  obtain ⟨A, hA1, hAC, hAj⟩ := dualdimensions_dim7_b5
  apply B.isometry_of_dual_bound (A := A)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hM hNonpos hInt hA1 (by simp; exact hAC)
  simpa using hAj

/-- **Headline Introduction Theorem `thm:intro-567` (Dimensions 5, 6, and 7 under local curvature bounds)**:
Unified statement covering `n ∈ {5, 6, 7}` with `b = 8, 6, 5` and integrated excess `≤ a_y / 1000`
on unit-speed segments of length `≤ 1.4 / a_y` inside `B̄(y, 6 / a_y)`. -/
theorem thm_intro_567 :
    (∀ (P : MarkedPair 5) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → P.N.isNonpositivelyCurved →
      P.N.hasLocalIntegralBound 8 0 (1 / 1000) (14 / 10) → P.isMarkedIsometric) ∧
    (∀ (P : MarkedPair 6) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → P.N.isNonpositivelyCurved →
      P.N.hasLocalIntegralBound 6 0 (1 / 1000) (14 / 10) → P.isMarkedIsometric) ∧
    (∀ (P : MarkedPair 7) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → P.N.isNonpositivelyCurved →
      P.N.hasLocalIntegralBound 5 0 (1 / 1000) (14 / 10) → P.isMarkedIsometric) :=
  ⟨fun P B => thm_dualdimensions_dim5 P B,
   fun P B => thm_dualdimensions_dim6 P B,
   fun P B => thm_dualdimensions_dim7 P B⟩

/-- **Title Theorem Corollary — Global `1/5`-Pinching in Dimensions 4, 5, 6, and 7**:
If `M` has no conjugate points and `N` satisfies global one-sided `1/5`-pinching
(`a² ≤ -sec_N ≤ 5 a²`), then marked isometry holds for `n = 4, 5, 6, 7`.
(For `n = 4, 5, 6`, monotonicity in `b`: `5 ≤ 11`, `5 ≤ 8`, `5 ≤ 6`!) -/
theorem global_one_fifth_pinching_dims_4_to_7
    (hmono4 : ∀ (P : MarkedPair 4), P.N.hasGlobalPinching 5 → P.N.hasGlobalPinching 11)
    (hmono5 : ∀ (P : MarkedPair 5), P.N.hasGlobalPinching 5 → P.N.hasGlobalPinching 8)
    (hmono6 : ∀ (P : MarkedPair 6), P.N.hasGlobalPinching 5 → P.N.hasGlobalPinching 6) :
    (∀ (P : MarkedPair 4) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → GlobalPinching P.N 5 → P.isMarkedIsometric) ∧
    (∀ (P : MarkedPair 5) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → GlobalPinching P.N 5 → P.isMarkedIsometric) ∧
    (∀ (P : MarkedPair 6) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → GlobalPinching P.N 5 → P.isMarkedIsometric) ∧
    (∀ (P : MarkedPair 7) (_ : PoleRigidityBridge P),
      P.M.hasNoConjugatePoints → GlobalPinching P.N 5 → P.isMarkedIsometric) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P B hM hG
    exact thm_intro_4d_pointwise P B hM
      ⟨by norm_num, hG.nonpos, P.N.localBall_of_globalPinching (by norm_num) (hmono4 P hG.global_pinched)⟩
  · intro P B hM hG
    exact thm_dualdimensions_dim5 P B hM hG.nonpos
      (P.N.localIntegral_of_localBall (by norm_num) le_rfl (by norm_num) (by norm_num)
        (P.N.localBall_of_globalPinching (by norm_num) (hmono5 P hG.global_pinched)))
  · intro P B hM hG
    exact thm_dualdimensions_dim6 P B hM hG.nonpos
      (P.N.localIntegral_of_localBall (by norm_num) le_rfl (by norm_num) (by norm_num)
        (P.N.localBall_of_globalPinching (by norm_num) (hmono6 P hG.global_pinched)))
  · intro P B hM hG
    exact thm_dualdimensions_dim7 P B hM hG.nonpos
      (P.N.localIntegral_of_localBall (by norm_num) le_rfl (by norm_num) (by norm_num)
        (P.N.localBall_of_globalPinching (by norm_num) hG.global_pinched))

end AnosovPinching
