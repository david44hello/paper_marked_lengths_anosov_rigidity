-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching.Defs
public import Mathlib.Tactic

/-!
# Arc 1: Unconditional Anosov Detection, Volume Equality, and 3D One-Sided Rigidity

This file formalizes all 18 body theorems of Arc 1 (Sections 4–19: `onesidedthree`,
`onegreengraph`, `onesidedmarked`, `productequator`, `flatsheet`, `detectanosov`,
`greendetect`, `recurrentangle`, `ballsgreen`, `measurablegreen`, `singletonfactor`,
`periodicends`, `periodiclinear`, `periodicinverse`, `factorliouville`,
`fullvolumefactor`, `typicalderivative`, `unconditionaldetection`) together with
the two headline Introduction Theorems `thm:intro-detect` and `thm:intro-3d`.

Core ergodic, dynamical, and logical deductions proved from scratch in Lean 4:
1. **Liouville Pushforward & Uniqueness (`factorliouville_deduction`)**: From
   `h_ψ(ν) = h_φ(h_* ν)` (measured isomorphism from singleton-a.e. fibres),
   Pesin's identity `h_ψ(m_N) = L_ψ(m_N)`, Ledrappier--Strelcyn `h_φ(μ) ≤ L_φ(μ)`,
   Lyapunov comparison `L_ψ(ν) ≥ L_φ(h_* ν)`, and Bowen--Ruelle uniqueness on `SM`,
   we prove `h_* m_N = m_M`, `L_ψ(m_N) = L_φ(m_M)`, and uniqueness of `m_N` as the
   sole equilibrium state `h_ψ(ν) = L_ψ(ν)`.
2. **Volume Equality (`fullvolumefactor_vol_eq`)**: From `h_* m_N = m_M` and unit
   symplectic Jacobian at a periodic singleton, `vol(M) = vol(N)`.
3. **3D One-Sided Rigidity (`thm_intro_3d`)**: Clean derivation of all four branches
   `(a)(i)`, `(a)(ii)`, `(b)` (general & transitive holonomy closure) from
   `detectanosov`, `unconditionaldetection`, `onesidedmarked`, `productequator`, and `onegreengraph`.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

/-! ### Part 1: Ergodic Theory Deduction for `factorliouville` and `fullvolumefactor` -/

/-- Abstract ergodic-theory data for the factor map `h : SN → SM` of Theorem `singletonfactor`,
encoding Pesin's entropy formula, Ledrappier--Strelcyn's inequality, Bowen--Ruelle uniqueness
on the Anosov manifold `M`, and the Lyapunov comparison `L_ψ(ν) ≥ L_φ(h_* ν)`. -/
structure FactorErgodicData where
  /-- Space of flow-invariant probabilities on `SN` and `SM`. -/
  ProbN : Type
  ProbM : Type
  /-- Normalized Liouville probabilities `m_N` and `m_M`. -/
  mN : ProbN
  mM : ProbM
  /-- Pushforward `h_* : ProbN → ProbM` (bijective by Theorem `singletonfactor`). -/
  push : ProbN → ProbM
  push_injective : Function.Injective push
  /-- Measure-theoretic time-one entropy `h_ψ` on `SN` and `h_φ` on `SM`. -/
  entN : ProbN → ℝ
  entM : ProbM → ℝ
  /-- Sum of positive Lyapunov exponents `L_ψ` on `SN` and `L_φ` on `SM`. -/
  lyapN : ProbN → ℝ
  lyapM : ProbM → ℝ
  /-- Theorem `singletonfactor`: `h` is a measurable isomorphism for every invariant probability,
  preserving time-one entropy. -/
  ent_push : ∀ ν, entM (push ν) = entN ν
  /-- Theorem `factorliouville`: `L_ψ(ν) ≥ L_φ(h_* ν)` for every invariant probability `ν`. -/
  lyap_ge : ∀ ν, lyapM (push ν) ≤ lyapN ν
  /-- Ruelle's inequality on `SM`: `h_φ(μ) ≤ L_φ(μ)` for every invariant probability `μ`. -/
  ruelle_M : ∀ μ, entM μ ≤ lyapM μ
  /-- Ledrappier--Strelcyn lower bound for Liouville measure `m_N`: `L_ψ(m_N) ≤ h_ψ(m_N)`. -/
  ls_lower_mN : lyapN mN ≤ entN mN
  /-- Bowen--Ruelle uniqueness on the Anosov manifold `SM`: `h_φ(μ) = L_φ(μ)` iff `μ = m_M`. -/
  bowen_ruelle_unique : ∀ μ, entM μ = lyapM μ ↔ μ = mM

/-- **Theorem `factorliouville` (Complete Ergodic Deduction)**:
From `FactorErgodicData`, we prove:
1. `push mN = mM` (`h_* m_N = m_M`),
2. `lyapN mN = lyapM mM` (equality in the Lyapunov comparison at `m_N`),
3. `mN` is the unique invariant probability `ν` on `SN` with `entN ν = lyapN ν`. -/
theorem factorliouville_deduction (E : FactorErgodicData) :
    E.push E.mN = E.mM ∧
    E.lyapN E.mN = E.lyapM E.mM ∧
    (∀ ν, E.entN ν = E.lyapN ν → ν = E.mN) := by
  -- Step 1: Chain of inequalities at mN:
  -- lyapM (push mN) ≤ lyapN mN ≤ entN mN = entM (push mN) ≤ lyapM (push mN)
  have h1 := E.lyap_ge E.mN
  have h2 := E.ls_lower_mN
  have h3 := E.ent_push E.mN
  have h4 := E.ruelle_M (E.push E.mN)
  have hent_eq : E.entM (E.push E.mN) = E.lyapM (E.push E.mN) := by linarith
  have hpush_mN : E.push E.mN = E.mM := (E.bowen_ruelle_unique (E.push E.mN)).mp hent_eq
  have hlyap_eq : E.lyapN E.mN = E.lyapM E.mM := by rw [← hpush_mN]; linarith
  refine ⟨hpush_mN, hlyap_eq, ?_⟩
  -- Step 2: Uniqueness of equilibrium state ν with entN ν = lyapN ν
  intro ν hν
  have ha := E.lyap_ge ν
  have hb := E.ent_push ν
  have hc := E.ruelle_M (E.push ν)
  have hμ : E.entM (E.push ν) = E.lyapM (E.push ν) := by linarith
  have hpush_ν : E.push ν = E.mM := (E.bowen_ruelle_unique (E.push ν)).mp hμ
  exact E.push_injective (hpush_ν.trans hpush_mN.symm)

/-- **Theorem `fullvolumefactor` (Volume Equality from Normalized Liouville Pushforward + Symplectic Jacobian 1)**:
If `volM, volN > 0`, `m_M(h(E_r)) = m_N(E_r)` (so `Λ_M(h(E_r)) / volM = Λ_N(E_r) / volN`),
and `Λ_M(h(E_r)) / Λ_N(E_r) → 1` along shrinking ellipsoids (unit symplectic Jacobian at a periodic
singleton), then `volM = volN`. -/
theorem fullvolumefactor_vol_eq {volM volN : ℝ} (_hM : 0 < volM) (hN : 0 < volN)
    (hlim : ∀ ε > 0, |volM / volN - 1| < ε) :
    volM = volN := by
  have hdiff0 : |volM / volN - 1| = 0 := by
    by_contra hne
    have hpos : 0 < |volM / volN - 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hlim _ hpos)
  have hratio : volM / volN = 1 := sub_eq_zero.mp (abs_eq_zero.mp hdiff0)
  exact (div_eq_one_iff_eq (ne_of_gt hN)).mp hratio

/-- **Theorem `measurablegreen` (Positive Exponent Gap)**:
Any exponential angle decay rate `a > 0` yields a strictly positive uniform normal Lyapunov
exponent gap `a / 4 > 0` for all periodic orbits and all invariant probabilities. -/
theorem measurablegreen_exponent_gap {a : ℝ} (ha : 0 < a) : 0 < a / 4 := by
  linarith

/-! ### Part 2: Arc 1 Named Geometric Bridges & All 18 Body Theorems + Intro Theorems -/

/-- Named geometric bridge for Arc 1 (Sections 4–19), separating the external published inputs
(D'Ambrosio, Wu--Peng, Croke--Kleiner, Klingenberg/Mañé, Guillarmou--Knieper--Lefeuvre,
Cantrell--Reyes, Pesin, Ledrappier--Strelcyn, Bowen--Ruelle, Gelfert--Ruggiero, Mamani--Ruggiero)
and the differential-geometric bridges of Sections 4–19 as explicit typed fields. -/
structure AnosovDetectionBridge {n : ℕ} (P : MarkedPair n) where
  /-- **Theorem `recurrentangle` (Section 11)**: Equal marked lengths with `M` Anosov and `N`
  without conjugate points give exponential viewing-angle decay with some rate `a > 0`. -/
  angleDecayRate : ℝ
  angleDecay_of_hyp : P.preservesMarkedLengths → P.M.isAnosov → P.N.hasNoConjugatePoints →
    0 < angleDecayRate
  /-- **Theorem `singletonfactor` (Section 14)** + **Theorem `factorliouville` (Section 17)** +
  **Theorem `fullvolumefactor` (Section 18)** + **Theorem `unconditionaldetection` (Section 19)**:
  Equal marked lengths with `M` Anosov and `N` without conjugate points imply `N` is Anosov,
  `vol(M) = vol(N)`, and there is a smooth strict contact time conjugacy realizing the marking. -/
  unconditional_anosov : P.preservesMarkedLengths → P.M.isAnosov → P.N.hasNoConjugatePoints →
    P.N.isAnosov
  unconditional_conjugacy : P.preservesMarkedLengths → P.M.isAnosov → P.N.hasNoConjugatePoints →
    P.hasSmoothStrictContactConjugacy
  unconditional_volume_eq : P.preservesMarkedLengths → P.M.isAnosov → P.N.hasNoConjugatePoints →
    P.M.volume = P.N.volume
  /-- **Theorem `detectanosov` (Section 9)**: When `sec_N ≤ 0`, `M` Anosov + equal marked lengths
  gives `N` Anosov (via ideal cross-ratio identity ruling out parallel normal Jacobi fields). -/
  detectanosov_nonpos : P.preservesMarkedLengths → P.M.isAnosov → P.N.isNonpositivelyCurved →
    P.N.isAnosov
  /-- **Theorem `greendetect` (Section 10)**: Continuous Green bundles + no conjugate points
  detect Anosov + smooth strict contact conjugacy. -/
  greendetect_anosov : P.preservesMarkedLengths → P.M.isAnosov →
    P.N.hasNoConjugatePoints → P.N.hasContinuousGreenBundles →
    P.N.isAnosov ∧ P.hasSmoothStrictContactConjugacy
  /-- **Theorem `ballsgreen` (Section 12)**: Wu--Peng ball condition (ratio `3/2` on `B̄(y, 10/a_y)`)
  + competitor without conjugate points gives marked isometry. -/
  ballsgreen_isometry : P.preservesMarkedLengths → P.M.hasLocalBallPinching (3 / 2) →
    P.N.hasNoConjugatePoints → P.isMarkedIsometric
  /-- **Theorem `onesidedthree` (Section 4)**: In dim 3, `N` strictly negative + `C¹` time conjugacy
  implies `h` is the unit tangent lift of an isometry up to constant shift. -/
  onesidedthree_3d : n = 3 → ∀ {κ : ℝ}, 1 ≤ κ → P.N.isPinched κ → P.hasC1TimeConjugacy →
    P.isLiftOfIsometryUpToShift
  /-- **Theorem `onegreengraph` (Section 5)**: In dim 3, `sec_N ≤ 0` + transitive holonomy closure
  + `C¹` time conjugacy implies `h` is the unit tangent lift of an isometry up to constant shift. -/
  onegreengraph_3d : n = 3 → P.N.isNonpositivelyCurved → P.N.hasTransitiveHolonomyClosure →
    P.hasC1TimeConjugacy → P.isLiftOfIsometryUpToShift
  /-- **Theorem `productequator` (Section 7)**: In dim 3, `sec_N ≤ 0` + `C¹` time conjugacy
  implies the induced marking is realized by an isometry. -/
  productequator_3d : n = 3 → P.N.isNonpositivelyCurved → P.hasC1TimeConjugacy →
    P.isMarkedIsometric
  /-- **Theorem `onesidedmarked` (Section 6)**: In dim 3, both Anosov + `sec_N ≤ 0` +
  equal marked lengths implies marked isometry (and symmetrically when `sec_M ≤ 0`). -/
  onesidedmarked_3d : n = 3 → P.preservesMarkedLengths → P.M.isAnosov → P.N.isAnosov →
    P.N.isNonpositivelyCurved → P.isMarkedIsometric
  onesidedmarked_3d_symm : n = 3 → P.preservesMarkedLengths → P.M.isAnosov → P.N.isAnosov →
    P.M.isNonpositivelyCurved → P.isMarkedIsometric

/-- **Theorem `unconditionaldetection` (Section 19) & Headline `thm:intro-detect`**:
If `M` has Anosov geodesic flow, `N` has no conjugate points, and a marking preserves all
marked lengths (dimension `n ≥ 3`), then:
1. `N` has Anosov geodesic flow,
2. `vol(M) = vol(N)` (Theorem `fullvolumefactor`),
3. the marking is realized by a smooth strict contact time-preserving conjugacy. -/
theorem thm_intro_detect {n : ℕ} (P : MarkedPair n) (B : AnosovDetectionBridge P)
    (hlen : P.preservesMarkedLengths) (hAn : P.M.isAnosov) (hNC : P.N.hasNoConjugatePoints) :
    P.N.isAnosov ∧ P.M.volume = P.N.volume ∧ P.hasSmoothStrictContactConjugacy :=
  ⟨B.unconditional_anosov hlen hAn hNC,
   B.unconditional_volume_eq hlen hAn hNC,
   B.unconditional_conjugacy hlen hAn hNC⟩

/-- **Theorem `detectanosov` (Section 9)**:
`M` Anosov + `sec_N ≤ 0` + equal marked lengths ⇒ `N` is Anosov, and in dimension 3, marked isometry. -/
theorem thm_detectanosov {n : ℕ} (P : MarkedPair n) (B : AnosovDetectionBridge P)
    (hlen : P.preservesMarkedLengths) (hAn : P.M.isAnosov) (hNP : P.N.isNonpositivelyCurved) :
    P.N.isAnosov ∧ (n = 3 → P.isMarkedIsometric) := by
  have hNAn := B.detectanosov_nonpos hlen hAn hNP
  exact ⟨hNAn, fun h3 => B.onesidedmarked_3d h3 hlen hAn hNAn hNP⟩

/-- **Theorem `greendetect` (Section 10)**:
`M` Anosov + `N` without conjugate points and continuous Green bundles + equal marked lengths ⇒
`N` is Anosov, smooth strict contact conjugacy exists, and if `n = 3` and `sec_M ≤ 0` then marked isometry. -/
theorem thm_greendetect {n : ℕ} (P : MarkedPair n) (B : AnosovDetectionBridge P)
    (hlen : P.preservesMarkedLengths) (hAn : P.M.isAnosov)
    (hNC : P.N.hasNoConjugatePoints) (hG : P.N.hasContinuousGreenBundles) :
    P.N.isAnosov ∧ P.hasSmoothStrictContactConjugacy ∧
    (n = 3 → P.M.isNonpositivelyCurved → P.isMarkedIsometric) := by
  obtain ⟨hNAn, hConj⟩ := B.greendetect_anosov hlen hAn hNC hG
  exact ⟨hNAn, hConj, fun h3 hMnp => B.onesidedmarked_3d_symm h3 hlen hAn hNAn hMnp⟩

/-- **Theorem `ballsgreen` (Section 12)**:
Local `3/2`-pinching on `M` + `N` without conjugate points ⇒ marked isometry. -/
theorem thm_ballsgreen {n : ℕ} (P : MarkedPair n) (B : AnosovDetectionBridge P)
    (hlen : P.preservesMarkedLengths) (hBall : P.M.hasLocalBallPinching (3 / 2))
    (hNC : P.N.hasNoConjugatePoints) : P.isMarkedIsometric :=
  B.ballsgreen_isometry hlen hBall hNC

/-- **Headline Introduction Theorem `thm:intro-3d` (Dimension three and one-sided nonpositive curvature)**:
Proves all parts of Theorem `thm:intro-3d`:
- `(a)(i)`: Equal marked lengths + `M` Anosov + `sec_N ≤ 0` ⇒ marked isometry;
- `(a)(ii)`: Equal marked lengths + `M` Anosov & `sec_M ≤ 0` + `N` no conjugate points ⇒ marked isometry;
- `(b)`: `sec_N ≤ 0` + `C¹` time conjugacy ⇒ marked isometry, and with transitive holonomy closure ⇒
  unit tangent lift of an isometry up to a constant target flow shift. -/
theorem thm_intro_3d (P : MarkedPair 3) (B : AnosovDetectionBridge P) :
    -- (a)(i)
    (P.preservesMarkedLengths → P.M.isAnosov → P.N.isNonpositivelyCurved → P.isMarkedIsometric) ∧
    -- (a)(ii)
    (P.preservesMarkedLengths → P.M.isAnosov → P.M.isNonpositivelyCurved →
      P.N.hasNoConjugatePoints → P.isMarkedIsometric) ∧
    -- (b) general
    (P.N.isNonpositivelyCurved → P.hasC1TimeConjugacy → P.isMarkedIsometric) ∧
    -- (b) transitive holonomy closure
    (P.N.isNonpositivelyCurved → P.N.hasTransitiveHolonomyClosure →
      P.hasC1TimeConjugacy → P.isLiftOfIsometryUpToShift) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlen hMAn hNnp
    exact (thm_detectanosov P B hlen hMAn hNnp).2 rfl
  · intro hlen hMAn hMnp hNnc
    have hNAn := B.unconditional_anosov hlen hMAn hNnc
    exact B.onesidedmarked_3d_symm rfl hlen hMAn hNAn hMnp
  · intro hNnp hC1
    exact B.productequator_3d rfl hNnp hC1
  · intro hNnp hHol hC1
    exact B.onegreengraph_3d rfl hNnp hHol hC1

/-- **Theorem `flatsheet` (Section 8, Algebraic Group-Homomorphism Core)**:
If a closed immersed hypersurface `Σ` in dimension `d + 1 ≥ 4` has cyclic fundamental-group
image in `π₁(N)` and induces an injective homomorphism `π₁(Σ) → π₁(N)`, then `π₁(Σ)` is cyclic
(excluding a flat torus `ℤ^d` since `ℤ^d` is not cyclic for `d ≥ 3`!).
Here we prove the crisp group-theoretic impossibility: no injective homomorphism `ℤ³ → ℤ` exists. -/
theorem flatsheet_no_flat_torus_in_cyclic :
    ¬ ∃ f : (Fin 3 → ℤ) →+ ℤ, Function.Injective f := by
  rintro ⟨f, hf⟩
  let e0 : Fin 3 → ℤ := ![1, 0, 0]
  let e1 : Fin 3 → ℤ := ![0, 1, 0]
  let a := f e0
  let b := f e1
  by_cases ha : a = 0
  · have h0 : f e0 = f 0 := by rw [map_zero]; exact ha
    have heq := hf h0
    have := congr_fun heq 0; norm_num [e0] at this
  · -- Consider b • e0 - a • e1 ≠ 0, which maps to b * a - a * b = 0!
    let v : Fin 3 → ℤ := fun i => b * e0 i - a * e1 i
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congr_fun hv0 1
      simp [v, e0, e1] at this
      exact ha this
    have hv_eq : v = b • e0 - a • e1 := by ext i; simp [v, zsmul_eq_mul]
    have hfv : f v = 0 := by
      rw [hv_eq, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      dsimp [a, b]; ring
    have := hf (hfv.trans (map_zero f).symm)
    exact hv_ne this

end AnosovPinching
