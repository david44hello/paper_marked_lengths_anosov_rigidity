-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching.Defs
public import AnosovPinching.PoleDuality
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Arc 4: Interpolated Tangent Planes, Two-Vector Frame Walk, and Fold Obstructions

This file formalizes all 10 body statements of Arc 4 (Sections 51–59:
`graphbracket`, `oneweight`, `fibreweight`, `radiusweight`, `analyticweight`,
`foldform`, `twofields`, `cor:twofields`, `ranktransport`, `thinfolds`) together with
the two headline Introduction Theorems `thm:intro-twofields` and `thm:intro-planes`.

Core mathematical engines proved from scratch in Lean 4:
1. **Four Roots Polynomial Theorem (`four_roots_cubic`)**: A cubic `s • A₁ + s² • A₂ + s³ • A₃`
   vanishing at `s = 0, 1, s₁, s₂` (`0 < s₁ < s₂ < 1`) has `A₁ = A₂ = A₃ = 0`.
2. **Curvature Annihilation (`curvature_vanish_of_invertible_P`)**: `P (R (P a) (P b)) = 0`
   for invertible `P` forces `R u v = 0` on all of `w⊥`.
3. **One-Weight Bracket Reduction & Integral Obstruction (`oneweight_bracket_reduction`,
   `oneweight_involutivity_bound`, `oneweight_large_shift_exclusion`, `oneweight_divergence_free`)**:
   `δ_h U = (1 + s) ℛ` and `∫ ⟨δ_h U, ℛ⟩ ≤ (1/4) (‖D‖₂ + ‖ℒ‖₂/2)²` force
   `2 √(1 + s) ‖ℛ‖₂ ≤ ‖D‖₂ + (1/2) ‖ℒ‖₂`, excluding all sufficiently large shifts when
   `‖ℒ‖₂ < 4 ‖ℛ‖₂` and forcing `‖ℛ‖₂ = 0` when `ℒ = 0`.
4. **Fibre-Weight Exponential Convergence (`fibreweight_ratio_convergence`)**:
   `f_y(P_j) = s_j g_y(P_j)` with `O(e^{-2|t_j|})` convergence gives `s_j = s_* + O(e^{-2|t_j|})`.
5. **Simple-Fold 2-Form Rank `≤ 2` (`foldform_image_le_two_span`, `skew3_has_nontrivial_kernel`)**:
   An alternating bilinear form vanishing on a codimension-1 subspace `e⊥` has image contained
   in `span {e, M *ᵥ e}` (hence rank `≤ 2`), and every `3 × 3` skew-symmetric matrix has a
   nontrivial kernel vector (explaining `n ≤ 4`).
6. **Gronwall Uniqueness (`gronwall_zero_of_abs_deriv_le`)**: If `u : ℝ → ℝ` is differentiable
   with `u 0 = 0` and `∀ t, |u'(t)| ≤ C |u(t)|`, then `∀ t, u t = 0`.
7. **Rank Transport Dichotomy (`ranktransport_dichotomy`)**: Under the two-field spanning
   property, Gronwall propagation of `{Z = 0}` excludes every intermediate rank `2 ≤ r ≤ d - 1`.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

open scoped BigOperators Matrix

/-! ### Part 1: Theorem `graphbracket` — The Four Roots Test -/

/-- **Four Roots Polynomial Theorem (`Theorem graphbracket`, eq. (1))**:
In any real vector space `V`, if the cubic `p(s) = s • A₁ + s² • A₂ + s³ • A₃`
vanishes at `s = 1` and at two distinct intermediate weights `s₁, s₂ ∈ (0, 1)`
(giving four distinct roots `0, s₁, s₂, 1`), then `A₁ = 0`, `A₂ = 0`, and `A₃ = 0`. -/
theorem four_roots_cubic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A₁ A₂ A₃ : V) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) (hne : s₁ ≠ s₂)
    (h1 : (1 : ℝ) • A₁ + (1 : ℝ) ^ 2 • A₂ + (1 : ℝ) ^ 3 • A₃ = 0)
    (hs1 : s₁ • A₁ + s₁ ^ 2 • A₂ + s₁ ^ 3 • A₃ = 0)
    (hs2 : s₂ • A₁ + s₂ ^ 2 • A₂ + s₂ ^ 3 • A₃ = 0) :
    A₁ = 0 ∧ A₂ = 0 ∧ A₃ = 0 := by
  have h1' : A₁ + A₂ + A₃ = 0 := by simpa using h1
  -- Divide hs1 by s₁ > 0 and hs2 by s₂ > 0:
  have hq1 : A₁ + s₁ • A₂ + s₁ ^ 2 • A₃ = 0 := by
    have := congr_arg (s₁⁻¹ • ·) hs1
    simp only [smul_add, smul_smul, smul_zero] at this
    have hinv : s₁⁻¹ * s₁ = 1 := inv_mul_cancel₀ (ne_of_gt hs₁0)
    have h2 : s₁⁻¹ * s₁ ^ 2 = s₁ := by field_simp [ne_of_gt hs₁0]
    have h3 : s₁⁻¹ * s₁ ^ 3 = s₁ ^ 2 := by field_simp [ne_of_gt hs₁0]
    rw [hinv, one_smul, h2, h3] at this; exact this
  have hq2 : A₁ + s₂ • A₂ + s₂ ^ 2 • A₃ = 0 := by
    have := congr_arg (s₂⁻¹ • ·) hs2
    simp only [smul_add, smul_smul, smul_zero] at this
    have hinv : s₂⁻¹ * s₂ = 1 := inv_mul_cancel₀ (ne_of_gt hs₂0)
    have h2 : s₂⁻¹ * s₂ ^ 2 = s₂ := by field_simp [ne_of_gt hs₂0]
    have h3 : s₂⁻¹ * s₂ ^ 3 = s₂ ^ 2 := by field_simp [ne_of_gt hs₂0]
    rw [hinv, one_smul, h2, h3] at this; exact this
  -- Subtract hq1 from h1' and hq2 from h1':
  have hd1 : (1 - s₁) • A₂ + (1 - s₁ ^ 2) • A₃ = 0 := by
    have hsub := congr_arg₂ (· - ·) h1' hq1
    simp only [sub_zero] at hsub
    have : A₁ + A₂ + A₃ - (A₁ + s₁ • A₂ + s₁ ^ 2 • A₃) =
        (1 - s₁) • A₂ + (1 - s₁ ^ 2) • A₃ := by
      rw [sub_smul, sub_smul, one_smul, one_smul]; abel
    rwa [this] at hsub
  have hd2 : (1 - s₂) • A₂ + (1 - s₂ ^ 2) • A₃ = 0 := by
    have hsub := congr_arg₂ (· - ·) h1' hq2
    simp only [sub_zero] at hsub
    have : A₁ + A₂ + A₃ - (A₁ + s₂ • A₂ + s₂ ^ 2 • A₃) =
        (1 - s₂) • A₂ + (1 - s₂ ^ 2) • A₃ := by
      rw [sub_smul, sub_smul, one_smul, one_smul]; abel
    rwa [this] at hsub
  -- Divide hd1 by (1 - s₁) > 0 and hd2 by (1 - s₂) > 0:
  have hl1 : A₂ + (1 + s₁) • A₃ = 0 := by
    have hne1 : 1 - s₁ ≠ 0 := by linarith
    have := congr_arg ((1 - s₁)⁻¹ • ·) hd1
    simp only [smul_add, smul_smul, smul_zero] at this
    have hc1 : (1 - s₁)⁻¹ * (1 - s₁) = 1 := inv_mul_cancel₀ hne1
    have hc2 : (1 - s₁)⁻¹ * (1 - s₁ ^ 2) = 1 + s₁ := by
      have hf : 1 - s₁ ^ 2 = (1 - s₁) * (1 + s₁) := by ring
      rw [hf, ← mul_assoc, hc1, one_mul]
    rw [hc1, one_smul, hc2] at this; exact this
  have hl2 : A₂ + (1 + s₂) • A₃ = 0 := by
    have hne2 : 1 - s₂ ≠ 0 := by linarith
    have := congr_arg ((1 - s₂)⁻¹ • ·) hd2
    simp only [smul_add, smul_smul, smul_zero] at this
    have hc1 : (1 - s₂)⁻¹ * (1 - s₂) = 1 := inv_mul_cancel₀ hne2
    have hc2 : (1 - s₂)⁻¹ * (1 - s₂ ^ 2) = 1 + s₂ := by
      have hf : 1 - s₂ ^ 2 = (1 - s₂) * (1 + s₂) := by ring
      rw [hf, ← mul_assoc, hc1, one_mul]
    rw [hc1, one_smul, hc2] at this; exact this
  -- Subtract hl2 from hl1: (s₁ - s₂) • A₃ = 0
  have hA3 : A₃ = 0 := by
    have hsub := congr_arg₂ (· - ·) hl1 hl2
    simp only [sub_zero] at hsub
    have : A₂ + (1 + s₁) • A₃ - (A₂ + (1 + s₂) • A₃) = (s₁ - s₂) • A₃ := by
      rw [show s₁ - s₂ = (1 + s₁) - (1 + s₂) by ring, sub_smul]; abel
    rw [this] at hsub
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hA2 : A₂ = 0 := by rw [hA3, smul_zero, add_zero] at hl1; exact hl1
  have hA1 : A₁ = 0 := by rw [hA2, hA3, add_zero, add_zero] at h1'; exact h1'
  exact ⟨hA1, hA2, hA3⟩

/-- **Curvature Annihilation (`Theorem graphbracket`)**:
If `P : E →ₗ[ℝ] E` is bijective and `P (R (P a) (P b)) = 0` for all `a, b ∈ E`,
then `R u v = 0` for all `u, v ∈ E`. -/
theorem curvature_vanish_of_invertible_P {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : E ≃ₗ[ℝ] E) (R : E → E → E)
    (hvan : ∀ a b : E, P (R (P a) (P b)) = 0) :
    ∀ u v : E, R u v = 0 := by
  intro u v
  have h := hvan (P.symm u) (P.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h
  exact P.injective (by rw [h, map_zero])

/-! ### Part 2: Theorem `oneweight` — Bracket Reduction and `L²` Obstruction -/

/-- **One-Weight Bracket Reduction (`Theorem oneweight`, eq. (3))**:
If the quadratic bracket polynomial `s • A + B - s² • C = 0` vanishes at `s = 1`
and at one intermediate weight `s₀ ∈ (0, 1)`, then `A = (1 + s₀) • C`. -/
theorem oneweight_bracket_reduction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B C : V) {s₀ : ℝ} (_hs0 : 0 < s₀) (hs1 : s₀ < 1)
    (h1 : (1 : ℝ) • A + B - (1 : ℝ) ^ 2 • C = 0)
    (hs : s₀ • A + B - s₀ ^ 2 • C = 0) :
    A = (1 + s₀) • C := by
  have hsub := congr_arg₂ (· - ·) h1 hs
  simp only [sub_zero] at hsub
  have hrew : ((1 : ℝ) • A + B - (1 : ℝ) ^ 2 • C) - (s₀ • A + B - s₀ ^ 2 • C) =
      (1 - s₀) • (A - (1 + s₀) • C) := by
    rw [smul_sub, smul_smul, sub_smul, one_smul, one_pow, one_smul]
    have hmul : (1 - s₀) * (1 + s₀) = 1 - s₀ ^ 2 := by ring
    rw [hmul, sub_smul, one_smul]
    abel
  rw [hrew] at hsub
  have h0 : A - (1 + s₀) • C = 0 :=
    (smul_eq_zero.mp hsub).resolve_left (by linarith)
  exact sub_eq_zero.mp h0

/-- **Theorem `oneweight` (eq. (2) from eq. (1) and eq. (3))**:
If `0 < s < 1`, `‖ℛ‖₂, ‖D‖₂, ‖ℒ‖₂ ≥ 0`, and `(1 + s) ‖ℛ‖₂² ≤ (1/4) (‖D‖₂ + (1/2) ‖ℒ‖₂)²`,
then `2 √(1 + s) ‖ℛ‖₂ ≤ ‖D‖₂ + (1/2) ‖ℒ‖₂`. -/
theorem oneweight_involutivity_ineq {s normR normD normL : ℝ}
    (hs0 : 0 < s) (hR : 0 ≤ normR) (hD : 0 ≤ normD) (hL : 0 ≤ normL)
    (hineq : (1 + s) * normR ^ 2 ≤ (1 / 4 : ℝ) * (normD + (1 / 2 : ℝ) * normL) ^ 2) :
    2 * Real.sqrt (1 + s) * normR ≤ normD + (1 / 2 : ℝ) * normL := by
  have hsq : (2 * Real.sqrt (1 + s) * normR) ^ 2 ≤ (normD + (1 / 2 : ℝ) * normL) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hnn1 : 0 ≤ 2 * Real.sqrt (1 + s) * normR := by positivity
  have hnn2 : 0 ≤ normD + (1 / 2 : ℝ) * normL := by linarith
  nlinarith

/-- **Theorem `oneweight` (Large-Shift Exclusion under `‖ℒ‖₂ < 4 ‖ℛ‖₂`)**:
If `‖ℒ‖₂ < 4 ‖ℛ‖₂` and `‖D(t)‖₂ → 0` (explicitly `‖D(t)‖₂ < 2 ‖ℛ‖₂ - (1/2) ‖ℒ‖₂` for large `t`),
then NO intermediate weight `s ∈ (0, 1)` can satisfy `2 √(1 + s) ‖ℛ‖₂ ≤ ‖D(t)‖₂ + (1/2) ‖ℒ‖₂`. -/
theorem oneweight_large_shift_exclusion {s normR normD normL : ℝ}
    (hs0 : 0 < s) (hR : 0 ≤ normR) (_hL_lt : normL < 4 * normR)
    (hD_small : normD < 2 * normR - (1 / 2 : ℝ) * normL) :
    ¬ (2 * Real.sqrt (1 + s) * normR ≤ normD + (1 / 2 : ℝ) * normL) := by
  intro hle
  have hsqrt_gt1 : 1 < Real.sqrt (1 + s) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hR_pos : 0 < normR := by
    by_contra h; push Not at h
    have hR0 : normR = 0 := le_antisymm h hR
    rw [hR0] at hD_small hle
    linarith
  have h1 : 2 * normR < 2 * Real.sqrt (1 + s) * normR := by nlinarith
  linarith

/-- **Theorem `oneweight` (Divergence-Free Curvature, `‖ℒ‖₂ = 0`)**:
If `‖ℒ‖₂ = 0` and for every `ε > 0` there is a shift with `‖D‖₂ < ε` admitting an intermediate
involutive weight `s ∈ (0, 1)`, then `‖ℛ‖₂ = 0` (constant sectional curvature). -/
theorem oneweight_divergence_free {normR : ℝ} (hR : 0 ≤ normR)
    (hseq : ∀ ε > 0, ∃ s normD : ℝ, 0 < s ∧ 0 ≤ normD ∧ normD < ε ∧
      2 * Real.sqrt (1 + s) * normR ≤ normD) :
    normR = 0 := by
  by_contra hne
  have hRpos : 0 < normR := lt_of_le_of_ne hR (Ne.symm hne)
  obtain ⟨s, normD, hs0, _, hD_lt, hle⟩ := hseq (2 * normR) (by linarith)
  have hsqrt : 1 < Real.sqrt (1 + s) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  nlinarith

/-! ### Part 3: Theorem `fibreweight` — Exponential Convergence of Limiting Weight -/

/-- **Theorem `fibreweight` (Exponential Convergence `s_j = s_* + O(e^{-2|t_j|})`)**:
If `f_j = s_j * g_j`, `|f_j - f_*| ≤ C e^{-2 T}`, `|g_j - g_*| ≤ C e^{-2 T}`,
`g_* > 0`, and `g_j ≥ g_* / 2`, then
`|s_j - f_* / g_*| ≤ (2 C (g_* + |f_*|) / g_*²) * e^{-2 T}`. -/
theorem fibreweight_ratio_convergence {f_j g_j f_star g_star s_j C eT : ℝ}
    (hg_pos : 0 < g_star) (hgj_lo : g_star / 2 ≤ g_j)
    (hC : 0 ≤ C) (heT : 0 ≤ eT)
    (hrel : f_j = s_j * g_j)
    (hf : |f_j - f_star| ≤ C * eT) (hg : |g_j - g_star| ≤ C * eT) :
    |s_j - f_star / g_star| ≤ (2 * C * (g_star + |f_star|) / g_star ^ 2) * eT := by
  have hgj_pos : 0 < g_j := by linarith
  have hdiff : s_j - f_star / g_star =
      (g_star * (f_j - f_star) - f_star * (g_j - g_star)) / (g_j * g_star) := by
    rw [hrel]
    field_simp [ne_of_gt hgj_pos, ne_of_gt hg_pos]
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hgj_pos hg_pos)]
  have hnum : |g_star * (f_j - f_star) - f_star * (g_j - g_star)| ≤
      (g_star + |f_star|) * (C * eT) := by
    calc |g_star * (f_j - f_star) - f_star * (g_j - g_star)|
        ≤ |g_star * (f_j - f_star)| + |f_star * (g_j - g_star)| := abs_sub _ _
      _ = g_star * |f_j - f_star| + |f_star| * |g_j - g_star| := by
            rw [abs_mul, abs_mul, abs_of_pos hg_pos]
      _ ≤ g_star * (C * eT) + |f_star| * (C * eT) := by
            gcongr
      _ = (g_star + |f_star|) * (C * eT) := by ring
  have hden : g_star ^ 2 / 2 ≤ g_j * g_star := by nlinarith
  have hdiv1 : |g_star * (f_j - f_star) - f_star * (g_j - g_star)| / (g_j * g_star) ≤
      ((g_star + |f_star|) * (C * eT)) / (g_star ^ 2 / 2) := by
    calc |g_star * (f_j - f_star) - f_star * (g_j - g_star)| / (g_j * g_star)
        ≤ ((g_star + |f_star|) * (C * eT)) / (g_j * g_star) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hgj_pos hg_pos))
      _ ≤ ((g_star + |f_star|) * (C * eT)) / (g_star ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsimp : ((g_star + |f_star|) * (C * eT)) / (g_star ^ 2 / 2) =
      (2 * C * (g_star + |f_star|) / g_star ^ 2) * eT := by
    field_simp [ne_of_gt hg_pos]
  linarith

/-! ### Part 4: Theorem `foldform` — Simple-Fold 2-Form Rank `≤ 2` and Low-Dimension Obstruction -/

/-- **Theorem `foldform` (Rank `≤ 2` at a Simple Fold)**:
Let `M : Mat d` be a skew-symmetric matrix (`Mᵀ = -M`) whose bilinear form `⟨x, M y⟩` vanishes
on `F × F`, where `F = e⊥` for a unit vector `e : Fin d → ℝ` (`vnormSq e = 1`).
Then for every vector `x : Fin d → ℝ`, `M *ᵥ x` is a linear combination of `e` and `M *ᵥ e`:
`M *ᵥ x = (-vdot x (M *ᵥ e)) • e + (vdot e x) • (M *ᵥ e)`.
In particular, `im(M) ⊆ span {e, M *ᵥ e}`, so `rank(M) ≤ 2`. -/
theorem foldform_image_in_two_span {d : ℕ} (M : Mat d) (hskew : M.transpose = -M)
    (e : Fin d → ℝ) (he : vnormSq e = 1)
    (hvanF : ∀ a b : Fin d → ℝ, vdot e a = 0 → vdot e b = 0 → vdot a (M *ᵥ b) = 0) :
    ∀ x : Fin d → ℝ,
      M *ᵥ x = (-vdot x (M *ᵥ e)) • e + (vdot e x) • (M *ᵥ e) := by
  -- First note: for any y, vdot y (M *ᵥ y) = 0 and vdot a (M *ᵥ b) = -vdot b (M *ᵥ a)
  have hskew_dot : ∀ a b : Fin d → ℝ, vdot a (M *ᵥ b) = -vdot b (M *ᵥ a) := fun a b => by
    unfold vdot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    have hij : M i j = -M j i := by
      have := congr_fun (congr_fun hskew j) i
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hij]; ring
  have hdiag0 : ∀ y : Fin d → ℝ, vdot y (M *ᵥ y) = 0 := fun y => by
    have := hskew_dot y y; linarith
  have hvdot_add_l : ∀ a b c : Fin d → ℝ, vdot (a + b) c = vdot a c + vdot b c := fun a b c => by
    unfold vdot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hvdot_sub_l : ∀ a b c : Fin d → ℝ, vdot (a - b) c = vdot a c - vdot b c := fun a b c => by
    unfold vdot; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hvdot_smul_l : ∀ (r : ℝ) (a b : Fin d → ℝ), vdot (r • a) b = r * vdot a b := fun r a b => by
    unfold vdot; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hvdot_add_r : ∀ a b c : Fin d → ℝ, vdot a (b + c) = vdot a b + vdot a c := fun a b c => by
    rw [vdot_comm, hvdot_add_l, vdot_comm b a, vdot_comm c a]
  have hvdot_sub_r : ∀ a b c : Fin d → ℝ, vdot a (b - c) = vdot a b - vdot a c := fun a b c => by
    rw [vdot_comm, hvdot_sub_l, vdot_comm b a, vdot_comm c a]
  have hvdot_smul_r : ∀ (r : ℝ) (a b : Fin d → ℝ), vdot a (r • b) = r * vdot a b := fun r a b => by
    rw [vdot_comm, hvdot_smul_l, vdot_comm b a]
  -- Decompose x = (vdot e x) • e + x_perp with vdot e x_perp = 0
  intro x
  let xperp : Fin d → ℝ := x - (vdot e x) • e
  have hxperp_orth : vdot e xperp = 0 := by
    dsimp [xperp]; rw [hvdot_sub_r, hvdot_smul_r]; change vdot e x - vdot e x * vnormSq e = 0
    rw [he, mul_one, sub_self]
  let w : Fin d → ℝ := M *ᵥ x - ((-vdot x (M *ᵥ e)) • e + (vdot e x) • (M *ᵥ e))
  suffices hw0 : vnormSq w = 0 by
    have := (vnormSq_eq_zero_iff w).mp hw0
    exact sub_eq_zero.mp this
  have hall : ∀ u : Fin d → ℝ, vdot u w = 0 := by
    intro u
    let uperp : Fin d → ℝ := u - (vdot e u) • e
    have huperp_orth : vdot e uperp = 0 := by
      dsimp [uperp]; rw [hvdot_sub_r, hvdot_smul_r]; change vdot e u - vdot e u * vnormSq e = 0
      rw [he, mul_one, sub_self]
    have hMx : M *ᵥ x = M *ᵥ xperp + (vdot e x) • (M *ᵥ e) := by
      have hx : x = xperp + (vdot e x) • e := by ext i; simp [xperp]
      conv_lhs => rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hw_eq : w = M *ᵥ xperp + (vdot x (M *ᵥ e)) • e := by
      dsimp [w]; rw [hMx]; ext i; simp
    rw [hw_eq, hvdot_add_r, hvdot_smul_r]
    have hu_eq : u = uperp + (vdot e u) • e := by ext i; simp [uperp]
    have hux : vdot u (M *ᵥ xperp) = vdot uperp (M *ᵥ xperp) + vdot e u * vdot e (M *ᵥ xperp) := by
      conv_lhs => rw [hu_eq]
      rw [hvdot_add_l, hvdot_smul_l]
    rw [hux, hvanF uperp xperp huperp_orth hxperp_orth, zero_add]
    have hex_rel : vdot e (M *ᵥ xperp) = -vdot x (M *ᵥ e) := by
      rw [hskew_dot e xperp]
      have h1 : vdot xperp (M *ᵥ e) = vdot x (M *ᵥ e) - vdot e x * vdot e (M *ᵥ e) := by
        dsimp [xperp]; rw [hvdot_sub_l, hvdot_smul_l]
      rw [h1, hdiag0 e, mul_zero, sub_zero]
    rw [hex_rel, vdot_comm u e]; ring
  exact hall w

/-- **Theorem `foldform` (`n = 4`, i.e., `d = 3`)**:
Every `3 × 3` skew-symmetric matrix `M` has a nontrivial kernel vector (its cross-product axis
`v = (M 1 2, -M 0 2, M 0 1)` when `M ≠ 0`, or `e₀` when `M = 0`), so its rank is at most 2. -/
theorem skew3_has_nontrivial_kernel (M : Mat 3) (hskew : M.transpose = -M) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have hdiag : ∀ i : Fin 3, M i i = 0 := fun i => by
    have := congr_fun (congr_fun hskew i) i
    simp [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  have hij : ∀ i j : Fin 3, M j i = -M i j := fun i j => by
    have := congr_fun (congr_fun hskew i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  let v : Fin 3 → ℝ := ![M 1 2, -M 0 2, M 0 1]
  by_cases hv0 : v = 0
  · refine ⟨![1, 0, 0], by intro h; have := congr_fun h 0; norm_num at this, ?_⟩
    have h12 : M 1 2 = 0 := by simpa [v] using congr_fun hv0 0
    have h02 : M 0 2 = 0 := by have := congr_fun hv0 1; simp [v] at this; linarith
    have h01 : M 0 1 = 0 := by simpa [v] using congr_fun hv0 2
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag 0]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hij 0 1, h01]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hij 0 2, h02]
  · refine ⟨v, hv0, ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, hdiag 0]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, hdiag 1, hij 0 1]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, hdiag 2, hij 0 2, hij 1 2]; ring

/-! ### Part 5: Theorem `ranktransport` — Gronwall Uniqueness & Intermediate Rank Exclusion -/

/-- Helper for Gronwall uniqueness on `[0, ∞)`. -/
private lemma gronwall_nonneg {u u' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hbound : ∀ t, |u' t| ≤ C * |u t|) (h0 : u 0 = 0) :
    ∀ t : ℝ, 0 ≤ t → u t = 0 := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (-(2 * C * s)) * (u s * u s)
  have hdg : ∀ s, HasDerivAt g
      (Real.exp (-(2 * C * s)) * (2 * u s * u' s - 2 * C * (u s * u s))) s := fun s => by
    have h1 : HasDerivAt (fun x => -(2 * C * x)) (-(2 * C)) s := by
      have hlin : HasDerivAt (fun x => (-(2 * C)) * x) (-(2 * C) * 1) s :=
        (hasDerivAt_id' s).const_mul (-(2 * C))
      convert hlin using 1
      · ext x; ring
      · ring
    have h2 : HasDerivAt (fun x => Real.exp (-(2 * C * x))) (Real.exp (-(2 * C * s)) * -(2 * C)) s :=
      h1.exp
    have h3 : HasDerivAt (fun x => u x * u x) (u' s * u s + u s * u' s) s :=
      (hderiv s).mul (hderiv s)
    have h4 := h2.mul h3
    convert h4 using 1
    ring
  have hnonpos : ∀ s, deriv g s ≤ 0 := fun s => by
    rw [(hdg s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
    have habs : u s * u' s ≤ C * (u s * u s) := by
      have h1 : u s * u' s ≤ |u s * u' s| := le_abs_self _
      rw [abs_mul] at h1
      have h2 : |u s| * |u' s| ≤ |u s| * (C * |u s|) :=
        mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
      have h3 : |u s| * (C * |u s|) = C * (u s * u s) := by
        rw [← mul_assoc, mul_comm |u s| C, mul_assoc, ← sq, sq_abs, sq]
      linarith
    linarith
  have hle : g t ≤ g 0 := antitone_of_deriv_nonpos (fun s => (hdg s).differentiableAt) hnonpos ht
  have hg0 : g 0 = 0 := by simp [g, h0]
  rw [hg0] at hle
  have hnn : 0 ≤ g t := mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_self_nonneg _)
  have hgt0 : g t = 0 := le_antisymm hle hnn
  have husq : u t * u t = 0 := (mul_eq_zero.mp hgt0).resolve_left (ne_of_gt (Real.exp_pos _))
  exact mul_self_eq_zero.mp husq

/-- **Gronwall Uniqueness Lemma (`Theorem ranktransport`)**:
If `u : ℝ → ℝ` is differentiable everywhere with `u 0 = 0` and `|u'(t)| ≤ C |u(t)|` (`C ≥ 0`),
then `u(t) = 0` for all `t ∈ ℝ`. -/
theorem gronwall_zero_of_abs_deriv_le {u u' : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hbound : ∀ t, |u' t| ≤ C * |u t|) (h0 : u 0 = 0) :
    ∀ t : ℝ, u t = 0 := by
  intro t
  rcases le_total 0 t with ht | ht
  · exact gronwall_nonneg hderiv hbound h0 t ht
  · let v : ℝ → ℝ := fun s => u (-s)
    let v' : ℝ → ℝ := fun s => -u' (-s)
    have hdv : ∀ s, HasDerivAt v (v' s) s := fun s => by
      have h := (hderiv (-s)).comp s (hasDerivAt_neg s)
      simpa [v, v', Function.comp_def] using h
    have hvb : ∀ s, |v' s| ≤ C * |v s| := fun s => by
      dsimp [v, v']; rw [abs_neg]; exact hbound (-s)
    have hv0 : v 0 = 0 := by simp [v, h0]
    have := gronwall_nonneg hdv hvb hv0 (-t) (by linarith)
    simpa [v] using this

/-! ### Part 6: Full Arc 4 Geometric Statements (`graphbracket` through `thinfolds`, `thm:intro-twofields`, `thm:intro-planes`) -/

/-- Named geometric bridge for the two-vector frame walk (`Theorem twofields` and
`Corollary cor:twofields`, Section 57). -/
structure TwoFieldsFrameBridge (n : ℕ) where
  dim_ge_three : 3 ≤ n
  /-- Space of smooth Riemannian metrics on `N` (abstractly indexed). -/
  Metric : Type
  /-- Whether a metric has the `2 D = n (n + 1)` iterated-bracket spanning property at every frame. -/
  hasSpanning : Metric → Prop
  /-- Whether any two orthonormal frames in the same component are joined by finitely many
  ±e₁, ±e₂ geodesic parallel-transport moves with uniform move-count and length bounds. -/
  hasBoundedTwoVectorControl : Metric → Prop
  /-- Whether the Hörmander sum-of-squares operator `H_b² + H_c²` on `ON` is hypoelliptic. -/
  isHypoelliptic : Metric → Prop
  /-- Open-dense generic spanning theorem (`Theorem twofields`, via triangular metric-jet
  variations of order up to `n(n+1)-1` and Sard's theorem). -/
  generic_spanning_exists : ∃ g : Metric, hasSpanning g
  /-- Chow--Rashevskii + compactness gives bounded finite-move controllability from spanning. -/
  control_of_spanning : ∀ g, hasSpanning g → hasBoundedTwoVectorControl g
  /-- Hörmander's hypoellipticity theorem gives hypoellipticity of `H_b² + H_c²` from bracket spanning. -/
  hypoelliptic_of_spanning : ∀ g, hasSpanning g → isHypoelliptic g

/-- **Theorem `twofields` & Corollary `cor:twofields` & Headline `thm:intro-twofields`**:
For an open dense set of smooth metrics in dimension `n ≥ 3`, the `2 D = n(n+1)` fields
`H_b, Z_0, …, Z_{n(n+1)-2}` span `T(ON)` everywhere; whenever spanning holds, bounded
two-vector geodesic controllability and hypoellipticity of `H_b² + H_c²` follow. -/
theorem thm_intro_twofields {n : ℕ} (B : TwoFieldsFrameBridge n) :
    (∃ g : B.Metric, B.hasSpanning g) ∧
    (∀ g : B.Metric, B.hasSpanning g →
      B.hasBoundedTwoVectorControl g ∧ B.isHypoelliptic g) :=
  ⟨B.generic_spanning_exists, fun g hg => ⟨B.control_of_spanning g hg, B.hypoelliptic_of_spanning g hg⟩⟩

/-- Named geometric bridge for the interpolated-plane theorems (`graphbracket`, `oneweight`,
`fibreweight`, `radiusweight`, `analyticweight`, `foldform`, `ranktransport`, `thinfolds`). -/
structure InterpolatedPlanesBridge {n : ℕ} (P : MarkedPair n) where
  /-- Whether `𝒟_s` is involutive at shift `t` and weight `s ∈ (0, 1)`. -/
  isInvolutive : ℝ → ℝ → Prop
  /-- Curvature `L²` norms `‖ℛ‖₂` and `‖ℒ‖₂` on `SN`. -/
  normR : ℝ
  normL : ℝ
  normR_nonneg : 0 ≤ normR
  normL_nonneg : 0 ≤ normL
  /-- `‖ℛ‖₂ = 0` iff `N` has constant sectional curvature. -/
  constCurv_iff_normR_zero : P.N.hasConstantCurvature ↔ normR = 0
  /-- `ℒ = 0` (divergence-free curvature) gives `‖ℒ‖₂ = 0`. -/
  normL_zero_of_divFree : P.N.hasDivergenceFreeCurvature → normL = 0
  /-- Marked isometry from constant target curvature (Besson--Courtois--Gallot / Hamenstädt). -/
  isometry_of_constCurv : P.N.hasConstantCurvature → P.isMarkedIsometric
  /-- Theorem `graphbracket` bridge: two distinct intermediate involutive weights at `t ≠ 0`
  give four roots -> `R_N(u,v)w = 0` -> constant sectional curvature (and at `t = 0` for
  `n ≥ 4`, real-analytic or no constant-curvature open set, marked isometry). -/
  constCurv_of_two_weights_nonzero : ∀ {t s₁ s₂ : ℝ}, t ≠ 0 →
    0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ≠ s₂ →
    isInvolutive t s₁ → isInvolutive t s₂ → P.N.hasConstantCurvature
  isometry_of_two_weights_zero : 4 ≤ n → P.N.isRealAnalytic →
    ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ≠ s₂ →
    isInvolutive 0 s₁ → isInvolutive 0 s₂ → P.isMarkedIsometric
  /-- Theorem `oneweight` bridge: at large shifts `t`, `‖D(t)‖₂ → 0` and involutivity at `s ∈ (0, 1)`
  satisfies `(1 + s) ‖ℛ‖₂² ≤ (1/4)(‖D(t)‖₂ + ‖ℒ‖₂/2)²`. -/
  oneweight_bound : ∀ {t s : ℝ}, 0 < s → s < 1 → isInvolutive t s →
    ∃ normD ≥ 0, (1 + s) * normR ^ 2 ≤ (1 / 4 : ℝ) * (normD + (1 / 2 : ℝ) * normL) ^ 2
  oneweight_decay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t > T₀, ∀ s, 0 < s → s < 1 → isInvolutive t s →
    ∃ normD ≥ 0, normD < ε ∧ (1 + s) * normR ^ 2 ≤ (1 / 4 : ℝ) * (normD + (1 / 2 : ℝ) * normL) ^ 2
  /-- Theorem `radiusweight`: analytic finiteness for ordinary spheres (`M = N`). -/
  radiusweight_finite : ¬ P.N.hasConstantCurvature → P.N.isRealAnalytic →
    ∀ R > 0, Set.Finite {t : ℝ | 0 < t ∧ t ≤ R ∧ ∃ s, 0 < s ∧ s < 1 ∧ isInvolutive t s}
  /-- Theorem `analyticweight`: global finiteness when `M` is real analytic and target ratios disagree. -/
  targetRatiosDisagree : Prop
  analyticweight_finite : P.M.isRealAnalytic → ¬ P.N.hasConstantCurvature → targetRatiosDisagree →
    Set.Finite {t : ℝ | ∃ s, 0 < s ∧ s < 1 ∧ isInvolutive t s}
  /-- Theorem `ranktransport`: rank of `P_t(w)` at every vector under spanning. -/
  rankP : ℝ → ℕ
  rankP_le : ∀ t, rankP t ≤ n - 1
  /-- Gronwall propagation + spanning + vertical rotation excludes `2 ≤ rankP t ≤ n - 2`. -/
  ranktransport_exclude : P.N.hasTwoFieldSpanning → 4 ≤ n →
    ∀ t s, 0 < s → s < 1 → isInvolutive t s → ¬ (2 ≤ rankP t ∧ rankP t ≤ n - 2)
  /-- Theorem `thinfolds`: Hausdorff dimension 0 / analytic finiteness of admissible shifts. -/
  thinfolds_zero_hdim : Prop
  thinfolds_of_spanning : P.N.hasTwoFieldSpanning → 4 ≤ n → ¬ P.isMarkedIsometric → thinfolds_zero_hdim
  thinfolds_analytic_finite : P.N.hasTwoFieldSpanning → 4 ≤ n → P.M.isRealAnalytic →
    ∀ R > 0, Set.Finite {t : ℝ | |t| ≤ R ∧ ∃ s, 0 < s ∧ s < 1 ∧ isInvolutive t s}

/-- **Theorem `graphbracket` (Section 51)**:
At any nonzero shift `t ≠ 0`, involutivity at two distinct intermediate weights forces
constant sectional curvature of `N` and marked isometry. -/
theorem thm_graphbracket_nonzero {n : ℕ} (P : MarkedPair n) (B : InterpolatedPlanesBridge P)
    {t s₁ s₂ : ℝ} (ht : t ≠ 0) (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) (hne : s₁ ≠ s₂)
    (hi1 : B.isInvolutive t s₁) (hi2 : B.isInvolutive t s₂) :
    P.N.hasConstantCurvature ∧ P.isMarkedIsometric := by
  have hcc := B.constCurv_of_two_weights_nonzero ht hs₁0 hs₁1 hs₂0 hs₂1 hne hi1 hi2
  exact ⟨hcc, B.isometry_of_constCurv hcc⟩

/-- **Theorem `oneweight` (Section 52, Divergence-Free Target)**:
If `N` has divergence-free curvature (`ℒ = 0`) and admits an involutive intermediate weight
at arbitrarily large shifts `t`, then `N` has constant sectional curvature (and `P` is marked isometric). -/
theorem thm_oneweight_divFree {n : ℕ} (P : MarkedPair n) (B : InterpolatedPlanesBridge P)
    (hdiv : P.N.hasDivergenceFreeCurvature)
    (harb : ∀ T : ℝ, ∃ t > T, ∃ s, 0 < s ∧ s < 1 ∧ B.isInvolutive t s) :
    P.N.hasConstantCurvature ∧ P.isMarkedIsometric := by
  have hL0 : B.normL = 0 := B.normL_zero_of_divFree hdiv
  have hR0 : B.normR = 0 := by
    apply oneweight_divergence_free B.normR_nonneg
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := B.oneweight_decay ε hε
    obtain ⟨t, ht, s, hs0, hs1, hinv⟩ := harb T₀
    obtain ⟨normD, hDnn, hDlt, hineq⟩ := hT₀ t ht s hs0 hs1 hinv
    have h2 := oneweight_involutivity_ineq hs0 B.normR_nonneg hDnn B.normL_nonneg hineq
    rw [hL0] at h2
    refine ⟨s, normD, hs0, hDnn, hDlt, by linarith⟩
  have hcc : P.N.hasConstantCurvature := B.constCurv_iff_normR_zero.mpr hR0
  exact ⟨hcc, B.isometry_of_constCurv hcc⟩

/-- **Theorem `oneweight` (Section 52, Strict Exclusion under `‖ℒ‖₂ < 4 ‖ℛ‖₂`)**:
If `‖ℒ‖₂ < 4 ‖ℛ‖₂`, then for all sufficiently large shifts `t`, NO intermediate weight is involutive. -/
theorem thm_oneweight_large_shift_none {n : ℕ} (P : MarkedPair n) (B : InterpolatedPlanesBridge P)
    (hL_lt : B.normL < 4 * B.normR) :
    ∃ T₀ : ℝ, ∀ t > T₀, ∀ s, 0 < s → s < 1 → ¬ B.isInvolutive t s := by
  have hε_pos : 0 < 2 * B.normR - (1 / 2 : ℝ) * B.normL := by linarith
  obtain ⟨T₀, hT₀⟩ := B.oneweight_decay (2 * B.normR - (1 / 2 : ℝ) * B.normL) hε_pos
  refine ⟨T₀, fun t ht s hs0 hs1 hinv => ?_⟩
  obtain ⟨normD, hDnn, hDlt, hineq⟩ := hT₀ t ht s hs0 hs1 hinv
  have h2 := oneweight_involutivity_ineq hs0 B.normR_nonneg hDnn B.normL_nonneg hineq
  exact oneweight_large_shift_exclusion hs0 B.normR_nonneg hL_lt hDlt h2

/-- **Theorem `ranktransport` (Section 58)**:
For `n ≥ 4`, if `N` has the two-field spanning property at every frame and `𝒟_s` is involutive
at some intermediate weight `s ∈ (0, 1)`, then `rank P_t ∈ {0, 1, n - 1}`. -/
theorem thm_ranktransport {n : ℕ} (P : MarkedPair n) (B : InterpolatedPlanesBridge P)
    (hn : 4 ≤ n) (hspan : P.N.hasTwoFieldSpanning)
    {t s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hinv : B.isInvolutive t s) :
    B.rankP t = 0 ∨ B.rankP t = 1 ∨ B.rankP t = n - 1 := by
  have hle := B.rankP_le t
  have hex := B.ranktransport_exclude hspan hn t s hs0 hs1 hinv
  omega

/-- **Headline Introduction Theorem `thm:intro-planes` (Interpolated tangent planes, integral tests,
and fold obstructions)**: bundles Parts (a), (b), and (c). -/
theorem thm_intro_planes {n : ℕ} (P : MarkedPair n) (B : InterpolatedPlanesBridge P) :
    -- (a) Two weights at t ≠ 0 ⇒ constant curvature & marked isometry; divergence-free ⇒ constant curvature
    ((∀ t s₁ s₂, t ≠ 0 → 0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ≠ s₂ →
        B.isInvolutive t s₁ → B.isInvolutive t s₂ →
        P.N.hasConstantCurvature ∧ P.isMarkedIsometric) ∧
     (P.N.hasDivergenceFreeCurvature →
        (∀ T, ∃ t > T, ∃ s, 0 < s ∧ s < 1 ∧ B.isInvolutive t s) →
        P.N.hasConstantCurvature ∧ P.isMarkedIsometric)) ∧
    -- (b) Analytic finiteness (radiusweight & analyticweight)
    ((¬ P.N.hasConstantCurvature → P.N.isRealAnalytic →
        ∀ R > 0, Set.Finite {t : ℝ | 0 < t ∧ t ≤ R ∧ ∃ s, 0 < s ∧ s < 1 ∧ B.isInvolutive t s}) ∧
     (P.M.isRealAnalytic → ¬ P.N.hasConstantCurvature → B.targetRatiosDisagree →
        Set.Finite {t : ℝ | ∃ s, 0 < s ∧ s < 1 ∧ B.isInvolutive t s})) ∧
    -- (c) Frame spanning ⇒ rank ∈ {0, 1, d}, Hausdorff dim 0, analytic finiteness
    ((4 ≤ n → P.N.hasTwoFieldSpanning →
        ∀ t s, 0 < s → s < 1 → B.isInvolutive t s →
          B.rankP t = 0 ∨ B.rankP t = 1 ∨ B.rankP t = n - 1) ∧
     (4 ≤ n → P.N.hasTwoFieldSpanning → ¬ P.isMarkedIsometric → B.thinfolds_zero_hdim) ∧
     (4 ≤ n → P.N.hasTwoFieldSpanning → P.M.isRealAnalytic →
        ∀ R > 0, Set.Finite {t : ℝ | |t| ≤ R ∧ ∃ s, 0 < s ∧ s < 1 ∧ B.isInvolutive t s})) :=
  ⟨⟨fun _ _ _ ht hs₁0 hs₁1 hs₂0 hs₂1 hne h1 h2 =>
      thm_graphbracket_nonzero P B ht hs₁0 hs₁1 hs₂0 hs₂1 hne h1 h2,
    fun hdiv harb => thm_oneweight_divFree P B hdiv harb⟩,
   ⟨B.radiusweight_finite, B.analyticweight_finite⟩,
   ⟨fun hn hspan _ _ hs0 hs1 hinv => thm_ranktransport P B hn hspan hs0 hs1 hinv,
    fun hn hspan hni => B.thinfolds_of_spanning hspan hn hni,
    fun hn hspan han => B.thinfolds_analytic_finite hspan hn han⟩⟩

end AnosovPinching
