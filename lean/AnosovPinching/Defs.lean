-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Marked Length Spectrum Rigidity and Anosov Detection

This file contains the shared mathematical definitions, curvature-pinching predicates,
pole-duality inputs, projection-volume structures, interpolated-plane structures, and
named geometric bridges used across all four arcs of the formalization of
*Burns--Katok (1985) Conjecture Holds Under Global 1/5-Pinching in Dimensions 4--7*
(version 2, edition 1588).

All external published theorems and unformalized differential-geometric/PDE bridges enter
explicitly as typed hypotheses (never as `axiom` declarations). Concrete compiled
non-vacuous witnesses for these structures are given in `AnosovPinching.Witnesses`.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

/-- Real Euclidean space `ℝⁿ` modeled via `EuclideanSpace ℝ (Fin n)`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real `n × n` matrices indexed by `Fin n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Frobenius (Hilbert--Schmidt) inner product of real `n × n` matrices: `tr(Aᵀ B)`. -/
def hsInner {n : ℕ} (A B : Mat n) : ℝ :=
  (A.transpose * B).trace

/-- Squared Hilbert--Schmidt norm of a real `n × n` matrix: `‖A‖_HS² = tr(Aᵀ A)`. -/
def hsNormSq {n : ℕ} (A : Mat n) : ℝ :=
  hsInner A A

/-- Rank-one outer product `u ⊗ vᵀ` on `Fin n`. -/
def outerProd {n : ℕ} (u v : Fin n → ℝ) : Mat n :=
  Matrix.of fun i j => u i * v j

/-- Symmetric part `(A + Aᵀ) / 2` of a real `n × n` matrix. -/
def symPart {n : ℕ} (A : Mat n) : Mat n :=
  (1 / 2 : ℝ) • (A + A.transpose)

/-- Skew-symmetric part `(A - Aᵀ) / 2` of a real `n × n` matrix. -/
def skewPart {n : ℕ} (A : Mat n) : Mat n :=
  (1 / 2 : ℝ) • (A - A.transpose)

/-! ### Closed Riemannian Manifolds and Marked Pairs -/

/-- A smooth closed connected Riemannian manifold of dimension `n ≥ 3`,
carrying its Riemannian volume, sectional curvature predicates, and dynamical properties. -/
structure ClosedRiemannianManifold (n : ℕ) where
  /-- Dimension `n ≥ 3`. -/
  dim_ge_three : 3 ≤ n
  /-- Total Riemannian volume (strictly positive). -/
  volume : ℝ
  volume_pos : 0 < volume
  /-- Whether the unit geodesic flow is Anosov. -/
  isAnosov : Prop
  /-- Whether the manifold has no conjugate points. -/
  hasNoConjugatePoints : Prop
  /-- Whether the manifold has no focal points. -/
  hasNoFocalPoints : Prop
  /-- Whether the manifold has continuous Green bundles. -/
  hasContinuousGreenBundles : Prop
  /-- Whether the manifold has bounded asymptote with constant `A ≥ 1`. -/
  hasBoundedAsymptote : ℝ → Prop
  /-- Whether the sectional curvature is everywhere nonpositive (`sec ≤ 0`). -/
  isNonpositivelyCurved : Prop
  /-- Whether the sectional curvature lies in `[-κ, -1]` (strictly negative, normalized). -/
  isPinched : ℝ → Prop
  /-- Whether the sectional curvature is constant. -/
  hasConstantCurvature : Prop
  /-- Whether the metric is real analytic. -/
  isRealAnalytic : Prop
  /-- Whether the closure of the holonomy group acts transitively on unit spheres. -/
  hasTransitiveHolonomyClosure : Prop
  /-- Whether the curvature tensor is divergence-free (`ℒ = 0`). -/
  hasDivergenceFreeCurvature : Prop
  /-- Whether the two horizontal frame fields and `n(n+1) - 2` iterated brackets span `T(ON)` everywhere. -/
  hasTwoFieldSpanning : Prop
  /-- Every point `y ∈ N` admits a scale `a_y > 0` with integral curvature bounds
  `∫_0^l (a_y² - k_min)_+ dt ≤ ε_low a_y` and `∫_0^l (k_max - b a_y²)_+ dt ≤ ε_high a_y`
  on unit-speed segments of length `l ≤ L_seg / a_y` inside `B̄(y, 6 / a_y)`. -/
  hasLocalIntegralBound : ℝ → ℝ → ℝ → ℝ → Prop
  /-- Every point `y ∈ N` admits a scale `a_y > 0` with `-b a_y² ≤ sec_N ≤ -a_y²` on `B̄(y, 6 / a_y)`. -/
  hasLocalBallPinching : ℝ → Prop
  /-- Global one-sided pinching: single scale `a > 0` with `a² ≤ -sec_N ≤ b a²` everywhere. -/
  hasGlobalPinching : ℝ → Prop
  /-- Nonpositive curvature implies no focal points; no focal points implies no conjugate points. -/
  noFocal_of_nonpos : isNonpositivelyCurved → hasNoFocalPoints
  noConj_of_noFocal : hasNoFocalPoints → hasNoConjugatePoints
  nonpos_of_pinched : ∀ {κ : ℝ}, 1 ≤ κ → isPinched κ → isNonpositivelyCurved
  anosov_of_pinched : ∀ {κ : ℝ}, 1 ≤ κ → isPinched κ → isAnosov
  green_of_noFocal : hasNoFocalPoints → hasContinuousGreenBundles
  green_of_boundedAsymptote : ∀ {A : ℝ}, 1 ≤ A → hasBoundedAsymptote A → hasNoConjugatePoints →
    hasContinuousGreenBundles
  localBall_of_globalPinching : ∀ {b : ℝ}, 1 ≤ b → hasGlobalPinching b → hasLocalBallPinching b
  localIntegral_of_localBall : ∀ {b ε_low ε_high L_seg : ℝ}, 1 ≤ b → 0 ≤ ε_low → 0 ≤ ε_high →
    0 < L_seg → hasLocalBallPinching b → hasLocalIntegralBound b ε_low ε_high L_seg
  nonpos_of_localBall : ∀ {b : ℝ}, 1 ≤ b → hasLocalBallPinching b → isNonpositivelyCurved
  pinched_of_globalPinching : ∀ {b : ℝ}, 1 ≤ b → hasGlobalPinching b → isPinched b

/-- Local variable-scale curvature bounds on closed balls of radius `6 / a_y` in `N`. -/
structure LocalIntegralCurvatureBound {n : ℕ} (N : ClosedRiemannianManifold n)
    (b ε_low ε_high L_seg : ℝ) : Prop where
  nonpos : N.isNonpositivelyCurved
  b_ge_one : 1 ≤ b
  eps_low_nonneg : 0 ≤ ε_low
  eps_high_nonneg : 0 ≤ ε_high
  L_seg_pos : 0 < L_seg
  pointwise_scale_exists : N.hasLocalIntegralBound b ε_low ε_high L_seg

/-- Pointwise local ball pinching: every `y ∈ N` admits `a_y > 0` with
`-b a_y² ≤ sec_N ≤ -a_y²` throughout `B̄(y, 6 / a_y)`. -/
structure LocalBallPinching {n : ℕ} (N : ClosedRiemannianManifold n) (b : ℝ) : Prop where
  b_ge_one : 1 ≤ b
  nonpos : N.isNonpositivelyCurved
  ball_pinched : N.hasLocalBallPinching b

/-- Global one-sided pinching: there is a single global scale `a > 0` with
`a² ≤ -sec_N ≤ b a²` everywhere on `N`. -/
structure GlobalPinching {n : ℕ} (N : ClosedRiemannianManifold n) (b : ℝ) : Prop where
  b_ge_one : 1 ≤ b
  nonpos : N.isNonpositivelyCurved
  global_pinched : N.hasGlobalPinching b

/-- A marked pair `(M, N)` of smooth closed connected Riemannian `n`-manifolds
with a fundamental-group marking preserving all marked lengths. -/
structure MarkedPair (n : ℕ) where
  M : ClosedRiemannianManifold n
  N : ClosedRiemannianManifold n
  /-- The marking preserves least closed-curve lengths in all nontrivial free homotopy classes (incl. iterates). -/
  preservesMarkedLengths : Prop
  /-- The marking is realized by an isometry `M ≃ N` up to conjugacy. -/
  isMarkedIsometric : Prop
  /-- There exists a smooth strict contact time-preserving conjugacy of unit geodesic flows realizing the marking. -/
  hasSmoothStrictContactConjugacy : Prop
  /-- There exists a `C¹` diffeomorphic time-preserving conjugacy of unit geodesic flows. -/
  hasC1TimeConjugacy : Prop
  /-- The conjugacy is the unit tangent lift of an isometry followed by a constant target flow shift. -/
  isLiftOfIsometryUpToShift : Prop
  /-- A lift of an isometry up to shift realizes the marking by an isometry. -/
  markedIsometric_of_lift : isLiftOfIsometryUpToShift → isMarkedIsometric
  /-- Any `C¹` time conjugacy preserves all marked lengths. -/
  lengths_of_c1Conjugacy : hasC1TimeConjugacy → preservesMarkedLengths

/-- Symmetry of a marked pair: reversing `(M, N)` to `(N, M)`. -/
def MarkedPair.swap {n : ℕ} (P : MarkedPair n) : MarkedPair n where
  M := P.N
  N := P.M
  preservesMarkedLengths := P.preservesMarkedLengths
  isMarkedIsometric := P.isMarkedIsometric
  hasSmoothStrictContactConjugacy := P.hasSmoothStrictContactConjugacy
  hasC1TimeConjugacy := P.hasC1TimeConjugacy
  isLiftOfIsometryUpToShift := P.isLiftOfIsometryUpToShift
  markedIsometric_of_lift := P.markedIsometric_of_lift
  lengths_of_c1Conjugacy := P.lengths_of_c1Conjugacy

/-! ### Finite-Dimensional Sphere Quadrature / Discretized Integral Model -/

/-- A finite probability distribution on unit vectors in `ℝⁿ` with weights `w_k ≥ 0`, `∑ w_k = 1`,
used to state and prove the finite-dimensional pole-duality, quadpole, and active-quadrature
matrix inequalities directly without requiring unformalized Riemannian sphere-measure bridges. -/
structure SphereLaw (n m : ℕ) where
  /-- Weights `w : Fin m → ℝ`. -/
  w : Fin m → ℝ
  /-- Unit directions `s : Fin m → Fin n → ℝ`. -/
  s : Fin m → Fin n → ℝ
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k, w k = 1
  s_unit : ∀ k, ∑ i, (s k i) ^ 2 = 1

/-- The pole-matrix operator `E = n ∑ w_k (s_k ⊗ (K_k s_k)ᵀ)` built from symmetric positive
semidefinite matrices `K_k`. -/
def poleOperator {n m : ℕ} (μ : SphereLaw n m) (K : Fin m → Mat n) : Mat n :=
  (n : ℝ) • ∑ k : Fin m, μ.w k • outerProd (μ.s k) (Matrix.mulVec (K k) (μ.s k))

/-- The pointwise dual excess `d_Q(s) = |Q s| - ⟨Q s, s⟩` for a matrix `Q` and unit vector `s`. -/
def dQ {n : ℕ} (Q : Mat n) (s : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (Matrix.mulVec Q s i) ^ 2) - ∑ i, s i * Matrix.mulVec Q s i

/-- The arithmetic-geometric gap `h_Q = tr(Q)/n - (det Q)^(1/n)` for `Q` of dimension `n`. -/
def hQ {n : ℕ} (Q : Mat n) : ℝ :=
  Q.trace / (n : ℝ) - (Q.det) ^ ((1 : ℝ) / (n : ℝ))

end AnosovPinching
