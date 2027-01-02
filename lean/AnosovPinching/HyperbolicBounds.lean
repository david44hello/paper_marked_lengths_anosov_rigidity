-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

/-!
# Hyperbolic Comparison Functions and Certified Numerical Bounds (Arc 2)

This file defines the hyperbolic curvature-comparison functions used throughout
Sections 24–34 of the paper:
- `j(t) = t coth t - 1` for `t > 0`, `j(0) = 0`,
- `Lstar(n) = 2 √(n - 1) / (n - √(n - 1))`,
- `J_n(n) = arsinh √(n / (n + 1))`,
- `C_n_circ_upper(n) = (n - 1)^(1 - 1/n) / (n + 1 - (n - 1)^(1 - 1/n))`,
- `lambda0 = 994 / 1000`.

Every analytical property (`j_nonneg`, `j_pos`, `j_strictMonoOn`, `j_eq_exp_form`,
`arcosh_two_lt`, `J_n_lt`) and every sharp numerical inequality needed for
Theorems `quadpole` (`κ = 7/2` in 4D), `weightedradius` (`κ = 6` in 4D),
`integralallowance` (`(6, 1/1000)` and `(4, 1/4)` in 4D), `angularenclosure`
(`(5, 11/2)`, `(6, 4)`, `(7, 7/2)`), `dualpole` (`b = 11, ε = 1/40` in 4D),
and `dualdimensions` (`(5, 8)`, `(6, 6)`, `(7, 5)` with `ε = 1/1000`) is proved
from scratch in Lean 4 using only Mathlib's `Real.sum_le_exp_of_nonneg` and
rational arithmetic.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

/-- The hyperbolic comparison excess `j(t) = t coth t - 1` for `t ≠ 0` and `j(0) = 0`. -/
def j (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * (Real.cosh t / Real.sinh t) - 1

/-- The critical threshold `L_* = 2 √(n - 1) / (n - √(n - 1))` of Theorem `quadpole`. -/
def Lstar (n : ℕ) : ℝ :=
  2 * Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - Real.sqrt ((n : ℝ) - 1))

/-- The Jung enclosing-ball radius `J_n = arsinh √(n / (n + 1))` of Theorem `dualdimensions`. -/
def J_n (n : ℕ) : ℝ :=
  Real.arsinh (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)))

/-- The upper bound on `C_n^∘` from Theorem `dualdimensions`:
`(n - 1)^(1 - 1/n) / (n + 1 - (n - 1)^(1 - 1/n))`. -/
def C_n_circ_upper (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) ^ (1 - 1 / (n : ℝ)) / ((n : ℝ) + 1 - ((n : ℝ) - 1) ^ (1 - 1 / (n : ℝ)))

/-- The rescaling factor `λ = 0.994` of Theorems `varyingscale`, `integralallowance`, `dualdimensions`. -/
def lambda0 : ℝ := 994 / 1000

@[simp]
theorem j_zero : j 0 = 0 := by simp [j]

theorem j_of_pos {t : ℝ} (ht : 0 < t) : j t = t * (Real.cosh t / Real.sinh t) - 1 := by
  simp [j, ne_of_gt ht]

/-- Exact exponential representation: for `t > 0`, `j(t) = (t - 1) + 2 t / (e^(2 t) - 1)`. -/
theorem j_eq_exp_form {t : ℝ} (ht : 0 < t) :
    j t = (t - 1) + 2 * t / (Real.exp (2 * t) - 1) := by
  rw [j_of_pos ht, Real.cosh_eq, Real.sinh_eq]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  have hgt1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hsub_ne : Real.exp (2 * t) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hsinh_ne : (Real.exp t - Real.exp (-t)) / 2 ≠ 0 := by
    rw [← Real.sinh_eq]
    exact ne_of_gt (Real.sinh_pos_iff.mpr ht)
  have hmul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h2t]
  have hsub_ne' : Real.exp t * Real.exp t - 1 ≠ 0 := by rwa [← h2t]
  have hdiff_ne : Real.exp t - Real.exp (-t) ≠ 0 := by
    intro h0; apply hsinh_ne; rw [h0]; norm_num
  have hfrac : (Real.exp t + Real.exp (-t)) / 2 / ((Real.exp t - Real.exp (-t)) / 2) =
      (Real.exp t * Real.exp t + 1) / (Real.exp t * Real.exp t - 1) := by
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [div_eq_div_iff hdiff_ne hsub_ne']
    nlinarith [hmul]
  rw [hfrac]
  have h1 : t * ((Real.exp t * Real.exp t + 1) / (Real.exp t * Real.exp t - 1)) - 1 =
      (t * (Real.exp t * Real.exp t + 1) - (Real.exp t * Real.exp t - 1)) /
        (Real.exp t * Real.exp t - 1) := by
    rw [mul_div_assoc', sub_div, div_self hsub_ne']
  have h2 : t - 1 + 2 * t / (Real.exp t * Real.exp t - 1) =
      ((t - 1) * (Real.exp t * Real.exp t - 1) + 2 * t) /
        (Real.exp t * Real.exp t - 1) := by
    rw [add_div, mul_div_cancel_right₀ _ hsub_ne']
  rw [h1, h2]
  congr 1; ring

/-- Helper: `sinh t < t * cosh t` for all `t > 0`. -/
theorem sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x, HasDerivAt f (x * Real.sinh x) x := fun x => by
    have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
    have h2 := h1.sub (Real.hasDerivAt_sinh x)
    convert h2 using 1
    ring
  have hcont : ContinuousOn f (Set.Icc 0 t) :=
    fun x _ => (hderiv x).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope f (fun x => x * Real.sinh x) ht hcont
    (fun x _ => hderiv x)
  rcases hmvt with ⟨c, ⟨hc0, _⟩, hc_eq⟩
  have hfc_pos : 0 < c * Real.sinh c := mul_pos hc0 (Real.sinh_pos_iff.mpr hc0)
  rw [hc_eq, hf0, sub_zero, sub_zero] at hfc_pos
  have hft : 0 < f t := by
    have := mul_pos hfc_pos ht
    rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at this
  dsimp [f] at hft
  linarith

theorem j_pos {t : ℝ} (ht : 0 < t) : 0 < j t := by
  rw [j_of_pos ht]
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hlt := sinh_lt_mul_cosh ht
  rw [sub_pos, mul_div_assoc', lt_div_iff₀ hs, one_mul]
  exact hlt

theorem j_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ j t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [j_zero]
  · exact le_of_lt (j_pos hpos)

/-- Helper: `2 t < sinh (2 t)` for `t > 0`, giving `t < sinh t * cosh t`. -/
theorem id_lt_sinh_mul_cosh {t : ℝ} (ht : 0 < t) : t < Real.sinh t * Real.cosh t := by
  have h2 : 2 * t < Real.sinh (2 * t) := by
    let g : ℝ → ℝ := fun x => Real.sinh x - x
    have hg0 : g 0 = 0 := by simp [g]
    have hdg : ∀ x, HasDerivAt g (Real.cosh x - 1) x :=
      fun x => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmvt := exists_hasDerivAt_eq_slope g (fun x => Real.cosh x - 1) (by linarith : 0 < 2 * t)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt) (fun x _ => hdg x)
    rcases hmvt with ⟨c, ⟨hc0, _⟩, hc_eq⟩
    have hcosh : 1 < Real.cosh c := by
      have hsq : Real.cosh c ^ 2 - Real.sinh c ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq c
      have hspos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc0
      have hcpos : 0 < Real.cosh c := Real.cosh_pos c
      nlinarith
    have hpos : 0 < (g (2 * t) - g 0) / (2 * t - 0) := by
      rw [← hc_eq]; linarith
    rw [hg0, sub_zero, sub_zero] at hpos
    have hgt : 0 < g (2 * t) := by
      have := mul_pos hpos (by linarith : 0 < 2 * t)
      rwa [div_mul_cancel₀ _ (by linarith)] at this
    dsimp [g] at hgt; linarith
  rw [Real.sinh_two_mul] at h2
  linarith

/-- `j` is strictly increasing on `[0, ∞)`. -/
theorem j_strictMonoOn : StrictMonoOn j (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [j_zero]; exact j_pos hab
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    let g : ℝ → ℝ := fun t => t * (Real.cosh t / Real.sinh t) - 1
    have hdg : ∀ x ∈ Set.Ioo a b,
        HasDerivAt g ((Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans ha_pos hx.1
      have hs_ne : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx0)
      have hq : HasDerivAt (fun y => Real.cosh y / Real.sinh y)
          ((Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / Real.sinh x ^ 2) x :=
        (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs_ne
      have hp := ((hasDerivAt_id' x).mul hq).sub_const 1
      convert hp using 1
      have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      have h1 : Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x = -1 := by nlinarith
      rw [h1]
      field_simp [hs_ne]
      ring
    have hcont : ContinuousOn g (Set.Icc a b) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hs_ne : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx0)
      exact (((continuousAt_id.mul
        ((Real.continuous_cosh.continuousAt).div (Real.continuous_sinh.continuousAt) hs_ne)).sub
        continuousAt_const)).continuousWithinAt
    have hmvt := exists_hasDerivAt_eq_slope g
      (fun x => (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2) hab hcont hdg
    rcases hmvt with ⟨c, hc, hc_eq⟩
    have hc0 : 0 < c := lt_trans ha_pos hc.1
    have hnum : 0 < Real.sinh c * Real.cosh c - c := sub_pos.mpr (id_lt_sinh_mul_cosh hc0)
    have hden : 0 < Real.sinh c ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr hc0)
    have hpos : 0 < (g b - g a) / (b - a) := by
      rw [← hc_eq]; exact div_pos hnum hden
    have hga_lt : g a < g b := by
      have := mul_pos hpos (sub_pos.mpr hab)
      rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))] at this
      linarith
    rwa [j_of_pos ha_pos, j_of_pos hb_pos]

/-- Monotonicity of `j` on `[0, ∞)`. -/
theorem j_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : j a ≤ j b :=
  j_strictMonoOn.monotoneOn ha (le_trans ha hab) hab

/-! ### Rational Bounds via `Real.sum_le_exp_of_nonneg` -/

/-- Upper bound on `j(t)` given `0 < t ≤ t₀` and a rational lower bound `E ≤ exp(2 t₀)` with `E > 1`. -/
theorem j_le_of_exp_lower {t t₀ E : ℝ} (ht : 0 < t) (htt₀ : t ≤ t₀)
    (hE1 : 1 < E) (hE : E ≤ Real.exp (2 * t₀)) :
    j t ≤ (t₀ - 1) + 2 * t₀ / (E - 1) := by
  have ht₀ : 0 < t₀ := lt_of_lt_of_le ht htt₀
  calc j t ≤ j t₀ := j_mono (le_of_lt ht) htt₀
    _ = (t₀ - 1) + 2 * t₀ / (Real.exp (2 * t₀) - 1) := j_eq_exp_form ht₀
    _ ≤ (t₀ - 1) + 2 * t₀ / (E - 1) := by gcongr

/-- Lower bound on `exp(x)` from the degree-12 Taylor partial sum for `x ≥ 0`. -/
lemma taylor12_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx 13

/-- Lower bound on `exp(x)` from the degree-16 Taylor partial sum for `x ≥ 0`. -/
lemma taylor16_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range 17, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx 17

/-- `arcosh 2 > 0`. -/
theorem arcosh_two_pos : 0 < Real.arcosh 2 := by
  have h0 : Real.arcosh 2 ≠ 0 := by
    intro h
    have := Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)
    rw [h, Real.cosh_zero] at this
    norm_num at this
  exact lt_of_le_of_ne (Real.arcosh_nonneg (by norm_num)) (Ne.symm h0)

/-- `arsinh y > 0` for `y > 0`. -/
theorem arsinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.arsinh y := by
  have h : Real.sinh 0 < Real.sinh (Real.arsinh y) := by
    rw [Real.sinh_zero, Real.sinh_arsinh]; exact hy
  exact Real.sinh_strictMono.lt_iff_lt.mp h

/-- `arcosh 2 < 1317 / 1000`. -/
theorem arcosh_two_lt : Real.arcosh 2 < 1317 / 1000 := by
  have hr : (0 : ℝ) ≤ 1317 / 1000 := by norm_num
  have hexp : (2 + Real.sqrt 3 : ℝ) < Real.exp (1317 / 1000) := by
    have ht := taylor12_le_exp hr
    have hsum : (37321 / 10000 : ℝ) < ∑ k ∈ Finset.range 13,
        (1317 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hsq3 : Real.sqrt 3 < 17321 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hcosh : (2 : ℝ) < Real.cosh (1317 / 1000) := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (1317 / 1000) := Real.exp_pos _
    have hinv : Real.exp (-(1317 / 1000)) = (Real.exp (1317 / 1000))⁻¹ := Real.exp_neg _
    rw [hinv]
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul : 4 * Real.exp (1317 / 1000) < Real.exp (1317 / 1000) ^ 2 + 1 := by
      have : (Real.exp (1317 / 1000) - 2) ^ 2 > (Real.sqrt 3) ^ 2 := by
        nlinarith [Real.sqrt_nonneg 3]
      nlinarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmul' := div_lt_div_of_pos_right hmul hpos
    field_simp [ne_of_gt hpos] at hmul' ⊢
    linarith
  have hmono : Real.cosh (Real.arcosh 2) < Real.cosh (1317 / 1000) := by
    rw [Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)]
    exact hcosh
  by_contra hle
  push Not at hle
  have hcosh_le : Real.cosh (1317 / 1000) ≤ Real.cosh (Real.arcosh 2) := by
    exact Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg hr, abs_of_nonneg (Real.arcosh_nonneg (by norm_num))]; exact hle)
  linarith

/-- Helper: `arsinh y < r` whenever `y + √(y² + 1) < exp r`. -/
theorem arsinh_lt_of_exp_gt {y r : ℝ}
    (hexp : y + Real.sqrt (y ^ 2 + 1) < Real.exp r) : Real.arsinh y < r := by
  have hsinh : y < Real.sinh r := by
    rw [Real.sinh_eq]
    have hpos : 0 < Real.exp r := Real.exp_pos r
    rw [Real.exp_neg, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hsq : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hquad : 2 * y * Real.exp r < Real.exp r ^ 2 - 1 := by
      have : (Real.exp r - y) ^ 2 > Real.sqrt (y ^ 2 + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (y ^ 2 + 1)]
      nlinarith
    have := div_lt_div_of_pos_right hquad hpos
    field_simp [ne_of_gt hpos] at this ⊢
    linarith
  have hlt : Real.sinh (Real.arsinh y) < Real.sinh r := by
    rw [Real.sinh_arsinh]; exact hsinh
  exact Real.sinh_strictMono.lt_iff_lt.mp hlt

theorem J_n_4_lt : J_n 4 < 805 / 1000 := by
  unfold J_n
  apply arsinh_lt_of_exp_gt
  have ht := taylor12_le_exp (by norm_num : (0 : ℝ) ≤ 805 / 1000)
  have hsum : (22366 / 10000 : ℝ) < ∑ k ∈ Finset.range 13,
      (805 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs1 : Real.sqrt ((4 : ℝ) / (4 + 1)) < 8945 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 : Real.sqrt ((Real.sqrt ((4 : ℝ) / (4 + 1))) ^ 2 + 1) < 13417 / 10000 := by
    rw [Real.sq_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem J_n_5_lt : J_n 5 < 819 / 1000 := by
  unfold J_n
  apply arsinh_lt_of_exp_gt
  have ht := taylor12_le_exp (by norm_num : (0 : ℝ) ≤ 819 / 1000)
  have hsum : (22682 / 10000 : ℝ) < ∑ k ∈ Finset.range 13,
      (819 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs1 : Real.sqrt ((5 : ℝ) / (5 + 1)) < 9129 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 : Real.sqrt ((Real.sqrt ((5 : ℝ) / (5 + 1))) ^ 2 + 1) < 13541 / 10000 := by
    rw [Real.sq_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem J_n_6_lt : J_n 6 < 828 / 1000 := by
  unfold J_n
  apply arsinh_lt_of_exp_gt
  have ht := taylor12_le_exp (by norm_num : (0 : ℝ) ≤ 828 / 1000)
  have hsum : (22887 / 10000 : ℝ) < ∑ k ∈ Finset.range 13,
      (828 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs1 : Real.sqrt ((6 : ℝ) / (6 + 1)) < 9259 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 : Real.sqrt ((Real.sqrt ((6 : ℝ) / (6 + 1))) ^ 2 + 1) < 13628 / 10000 := by
    rw [Real.sq_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem J_n_7_lt : J_n 7 < 835 / 1000 := by
  unfold J_n
  apply arsinh_lt_of_exp_gt
  have ht := taylor12_le_exp (by norm_num : (0 : ℝ) ≤ 835 / 1000)
  have hsum : (230481 / 100000 : ℝ) < ∑ k ∈ Finset.range 13,
      (835 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs1 : Real.sqrt ((7 : ℝ) / (7 + 1)) < 93545 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 : Real.sqrt ((Real.sqrt ((7 : ℝ) / (7 + 1))) ^ 2 + 1) < 136935 / 100000 := by
    rw [Real.sq_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ### Lower Bounds on `Lstar n` for `n = 4, 5, 6, 7` -/

theorem Lstar_4_gt : (1527 / 1000 : ℝ) < Lstar 4 := by
  unfold Lstar
  have h1 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < 1733 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem Lstar_5_eq : Lstar 5 = 4 / 3 := by
  unfold Lstar
  push_cast
  have h : Real.sqrt ((5 : ℝ) - 1) = 2 := by
    have : (5 : ℝ) - 1 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [h]; norm_num

theorem Lstar_6_gt : (1188 / 1000 : ℝ) < Lstar 6 := by
  unfold Lstar
  have h1 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < 2237 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem Lstar_7_gt : (1076 / 1000 : ℝ) < Lstar 7 := by
  unfold Lstar
  have h1 : (2449 / 1000 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 6 < 2450 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-! ### Certified Numerical Pinching Inequalities (Theorems `quadpole` through `dualdimensions`) -/

/-- Theorem `quadpole` (dim 4, `κ = 7/2`): `j(√(7/2) arcosh 2) < L_*(4)`. -/
theorem quadpole_dim4_kappa_7_2 :
    j (Real.sqrt (7 / 2) * Real.arcosh 2) < Lstar 4 := by
  have ht_pos : 0 < Real.sqrt (7 / 2) * Real.arcosh 2 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) arcosh_two_pos
  have ht_le : Real.sqrt (7 / 2) * Real.arcosh 2 ≤ 247 / 100 := by
    have hs : Real.sqrt (7 / 2) < 1871 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have ha := arcosh_two_lt
    nlinarith [Real.sqrt_nonneg (7 / 2), le_of_lt arcosh_two_pos]
  have hE : (139 : ℝ) ≤ Real.exp (2 * (247 / 100)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (247 / 100))
    have hsum : (139 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (247 / 100 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  have hL := Lstar_4_gt
  linarith

/-- Theorem `weightedradius` (dim 4, `κ = 6`): the endpoint convex bound `(7/10) F(t) + (11/20) t ≤ 61/60`
on `[1, 7/4]`, where `C(t) = 1 + t/2 + t²/24` and `F(t) = (2 - C(t)) / ((2/7) C(t) + 1/4)`. -/
theorem weightedradius_dim4_moment_bound {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 7 / 4) :
    let C := 1 + t / 2 + t ^ 2 / 24
    let F := (2 - C) / ((2 / 7 : ℝ) * C + 1 / 4)
    (7 / 10 : ℝ) * F + (11 / 20 : ℝ) * t ≤ 61 / 60 := by
  intro C F
  have hC_pos : 0 < (2 / 7 : ℝ) * C + 1 / 4 := by dsimp [C]; nlinarith
  have hgoal : (7 / 10 : ℝ) * (2 - C) ≤ (61 / 60 - (11 / 20 : ℝ) * t) * ((2 / 7 : ℝ) * C + 1 / 4) := by
    dsimp [C]
    have h1 : 0 ≤ t - 1 := by linarith
    have h2 : 0 ≤ 7 / 4 - t := by linarith
    nlinarith [mul_nonneg h1 h2, sq_nonneg (t - 1), sq_nonneg (7 / 4 - t)]
  have hdiv : (7 / 10 : ℝ) * F ≤ 61 / 60 - (11 / 20 : ℝ) * t := by
    dsimp [F]
    rw [mul_div_assoc', div_le_iff₀ hC_pos]
    exact hgoal
  linarith

/-- Theorem `integralallowance` (dim 4, `C_4 = 61/60`, `(b, ε) = (6, 1/1000)`):
`j(√(6 * (61/60)) / λ) + 1.4 * (1/1000) < L_*(4)`. -/
theorem integralallowance_dim4_6 :
    j (Real.sqrt (6 * (61 / 60)) / lambda0) + (14 / 10 : ℝ) * (1 / 1000) < Lstar 4 := by
  unfold lambda0
  have ht_pos : 0 < Real.sqrt (6 * (61 / 60)) / (994 / 1000) := by positivity
  have ht_le : Real.sqrt (6 * (61 / 60)) / (994 / 1000) ≤ 2486 / 1000 := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    constructor <;> norm_num
  have hE : (144 : ℝ) ≤ Real.exp (2 * (2486 / 1000)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (2486 / 1000))
    have hsum : (144 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (2486 / 1000 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  have hL := Lstar_4_gt
  linarith

/-- Theorem `integralallowance` (dim 4, `C_4 = 61/60`, `(b, ε) = (4, 1/4)`):
`j(√(4 * (61/60)) / λ) + 1.4 * (1/4) < L_*(4)`. -/
theorem integralallowance_dim4_4 :
    j (Real.sqrt (4 * (61 / 60)) / lambda0) + (14 / 10 : ℝ) * (1 / 4) < Lstar 4 := by
  unfold lambda0
  have ht_pos : 0 < Real.sqrt (4 * (61 / 60)) / (994 / 1000) := by positivity
  have ht_le : Real.sqrt (4 * (61 / 60)) / (994 / 1000) ≤ 203 / 100 := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    constructor <;> norm_num
  have hE : (57 : ℝ) ≤ Real.exp (2 * (203 / 100)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (203 / 100))
    have hsum : (57 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (203 / 100 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  have hL := Lstar_4_gt
  linarith

/-- Theorem `angularenclosure` (dim 5, `b = 11/2`, `C_5 = 92/100`):
`j(√((11/2) * (92/100)) / λ) < L_*(5)`. -/
theorem angularenclosure_dim5 :
    j (Real.sqrt ((11 / 2) * (92 / 100)) / lambda0) < Lstar 5 := by
  unfold lambda0
  have ht_pos : 0 < Real.sqrt ((11 / 2) * (92 / 100)) / (994 / 1000) := by positivity
  have ht_le : Real.sqrt ((11 / 2) * (92 / 100)) / (994 / 1000) ≤ 2264 / 1000 := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    constructor <;> norm_num
  have hE : (92 : ℝ) ≤ Real.exp (2 * (2264 / 1000)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (2264 / 1000))
    have hsum : (92 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (2264 / 1000 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  rw [Lstar_5_eq]
  linarith

/-- Theorem `angularenclosure` (dim 6, `b = 4`, `C_6 = (5/8) (arcosh 2)²`):
`j(√(4 * (5/8) * (arcosh 2)²) / λ) < L_*(6)`. -/
theorem angularenclosure_dim6 :
    j (Real.sqrt (4 * ((5 / 8) * Real.arcosh 2 ^ 2)) / lambda0) < Lstar 6 := by
  unfold lambda0
  have hac_pos := arcosh_two_pos
  have ht_pos : 0 < Real.sqrt (4 * ((5 / 8) * Real.arcosh 2 ^ 2)) / (994 / 1000) := by positivity
  have ht_le : Real.sqrt (4 * ((5 / 8) * Real.arcosh 2 ^ 2)) / (994 / 1000) ≤ 21 / 10 := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have ha := arcosh_two_lt
    nlinarith [le_of_lt hac_pos]
  have hE : (66 : ℝ) ≤ Real.exp (2 * (21 / 10)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (21 / 10))
    have hsum : (66 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (21 / 10 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  have hL := Lstar_6_gt
  linarith

/-- Theorem `angularenclosure` (dim 7, `b = 7/2`, `C_7 = (5/8) (arcosh 2)²`):
`j(√((7/2) * (5/8) * (arcosh 2)²) / λ) < L_*(7)`. -/
theorem angularenclosure_dim7 :
    j (Real.sqrt ((7 / 2) * ((5 / 8) * Real.arcosh 2 ^ 2)) / lambda0) < Lstar 7 := by
  unfold lambda0
  have hac_pos := arcosh_two_pos
  have ht_pos : 0 < Real.sqrt ((7 / 2) * ((5 / 8) * Real.arcosh 2 ^ 2)) / (994 / 1000) := by positivity
  have ht_le : Real.sqrt ((7 / 2) * ((5 / 8) * Real.arcosh 2 ^ 2)) / (994 / 1000) ≤ 1965 / 1000 := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have ha := arcosh_two_lt
    nlinarith [le_of_lt hac_pos]
  have hE : (50 : ℝ) ≤ Real.exp (2 * (1965 / 1000)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (1965 / 1000))
    have hsum : (50 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (1965 / 1000 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  have hL := Lstar_7_gt
  linarith

/-- Theorem `dualpole` (dim 4, `b = 11`, `ε = 1/40`, `A = 50/21`):
`j(√11 * J_4 / (λ √(1 - (1 - 1/A)²))) + 1.4 * (1/40) < A`. -/
theorem dualpole_dim4_b11 :
    let A : ℝ := 50 / 21
    j (Real.sqrt 11 * J_n 4 / (lambda0 * Real.sqrt (1 - (1 - 1 / A) ^ 2))) +
      (14 / 10 : ℝ) * (1 / 40) < A := by
  intro A
  unfold lambda0
  have hJ_pos : 0 < J_n 4 := by
    unfold J_n
    exact arsinh_pos_of_pos (Real.sqrt_pos.mpr (by norm_num))
  have hden_pos : 0 < (994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / A) ^ 2) := by
    dsimp [A]; positivity
  have ht_pos : 0 < Real.sqrt 11 * J_n 4 / ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / A) ^ 2)) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hJ_pos) hden_pos
  have ht_le : Real.sqrt 11 * J_n 4 / ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / A) ^ 2)) ≤
      331 / 100 := by
    rw [div_le_iff₀ hden_pos]
    have h11 : Real.sqrt 11 < 3317 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hJ := J_n_4_lt
    have hden_lo : (814 / 1000 : ℝ) < Real.sqrt (1 - (1 - 1 / A) ^ 2) := by
      dsimp [A]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 11, hJ_pos]
  have hE : (700 : ℝ) ≤ Real.exp (2 * (331 / 100)) := by
    have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (331 / 100))
    have hsum : (700 : ℝ) ≤ ∑ k ∈ Finset.range 17,
        (2 * (331 / 100 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
  dsimp [A] at *
  linarith

/-- Helper to bound `((n - 1 : ℝ) ^ (1 - 1 / (n : ℝ))) ≤ q` by raising to the `n`-th power. -/
lemma rpow_one_sub_inv_le (n : ℕ) (hn : 2 ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hpow : ((n : ℝ) - 1) ^ (n - 1) ≤ q ^ n) :
    ((n : ℝ) - 1) ^ (1 - 1 / (n : ℝ)) ≤ q := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp : (1 - 1 / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    field_simp [ne_of_gt hn_pos]
  have hle_pow : (((n : ℝ) - 1) ^ (1 - 1 / (n : ℝ))) ^ n ≤ q ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnm1, hexp, Real.rpow_natCast]
    exact hpow
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) hq hle_pow

/-- Theorem `dualdimensions` (dim 5, `b = 8`, `ε = 1/1000`):
explicit admissible `A = 2443 / 1000` satisfies both the dual inequality and (1). -/
theorem dualdimensions_dim5_b8 :
    ∃ A : ℝ, 1 ≤ A ∧ C_n_circ_upper 5 ≤ 5 / (2 * A) ∧
      j (Real.sqrt 8 * J_n 5 / (lambda0 * Real.sqrt (1 - (1 - 1 / A) ^ 2))) +
        (14 / 10 : ℝ) * (1 / 1000) < 4 * A / 5 := by
  refine ⟨2443 / 1000, by norm_num, ?_, ?_⟩
  · unfold C_n_circ_upper
    have hpow : ((5 : ℝ) - 1) ^ (1 - 1 / (5 : ℝ)) ≤ 3032 / 1000 := by
      have := rpow_one_sub_inv_le 5 (by omega) (q := 3032 / 1000) (by norm_num) (by norm_num)
      simpa using this
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · unfold lambda0
    have hJ_pos : 0 < J_n 5 := by
      unfold J_n; exact arsinh_pos_of_pos (Real.sqrt_pos.mpr (by norm_num))
    have hden_pos : 0 < (994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2443 / 1000)) ^ 2) := by
      positivity
    have ht_pos : 0 < Real.sqrt 8 * J_n 5 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2443 / 1000)) ^ 2)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hJ_pos) hden_pos
    have ht_le : Real.sqrt 8 * J_n 5 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2443 / 1000)) ^ 2)) ≤ 29 / 10 := by
      rw [div_le_iff₀ hden_pos]
      have h8 : Real.sqrt 8 < 2829 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hJ := J_n_5_lt
      have hden_lo : (806 / 1000 : ℝ) < Real.sqrt (1 - (1 - 1 / (2443 / 1000)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 8, hJ_pos]
    have hE : (325 : ℝ) ≤ Real.exp (2 * (29 / 10)) := by
      have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (29 / 10))
      have hsum : (325 : ℝ) ≤ ∑ k ∈ Finset.range 17,
          (2 * (29 / 10 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
    linarith

/-- Theorem `dualdimensions` (dim 6, `b = 6`, `ε = 1/1000`):
explicit admissible `A = 2487 / 1000` satisfies both the dual inequality and (1). -/
theorem dualdimensions_dim6_b6 :
    ∃ A : ℝ, 1 ≤ A ∧ C_n_circ_upper 6 ≤ 6 / (2 * A) ∧
      j (Real.sqrt 6 * J_n 6 / (lambda0 * Real.sqrt (1 - (1 - 1 / A) ^ 2))) +
        (14 / 10 : ℝ) * (1 / 1000) < 4 * A / 6 := by
  refine ⟨2487 / 1000, by norm_num, ?_, ?_⟩
  · unfold C_n_circ_upper
    have hpow : ((6 : ℝ) - 1) ^ (1 - 1 / (6 : ℝ)) ≤ 3824 / 1000 := by
      have := rpow_one_sub_inv_le 6 (by omega) (q := 3824 / 1000) (by norm_num) (by norm_num)
      simpa using this
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · unfold lambda0
    have hJ_pos : 0 < J_n 6 := by
      unfold J_n; exact arsinh_pos_of_pos (Real.sqrt_pos.mpr (by norm_num))
    have hden_pos : 0 < (994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2487 / 1000)) ^ 2) := by
      positivity
    have ht_pos : 0 < Real.sqrt 6 * J_n 6 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2487 / 1000)) ^ 2)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hJ_pos) hden_pos
    have ht_le : Real.sqrt 6 * J_n 6 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2487 / 1000)) ^ 2)) ≤ 256 / 100 := by
      rw [div_le_iff₀ hden_pos]
      have h6 : Real.sqrt 6 < 2450 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hJ := J_n_6_lt
      have hden_lo : (801 / 1000 : ℝ) < Real.sqrt (1 - (1 - 1 / (2487 / 1000)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6, hJ_pos]
    have hE : (165 : ℝ) ≤ Real.exp (2 * (256 / 100)) := by
      have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (256 / 100))
      have hsum : (165 : ℝ) ≤ ∑ k ∈ Finset.range 17,
          (2 * (256 / 100 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
    linarith

/-- Theorem `dualdimensions` (dim 7, `b = 5`, `ε = 1/1000`):
explicit admissible `A = 2523 / 1000` satisfies both the dual inequality and (1). -/
theorem dualdimensions_dim7_b5 :
    ∃ A : ℝ, 1 ≤ A ∧ C_n_circ_upper 7 ≤ 7 / (2 * A) ∧
      j (Real.sqrt 5 * J_n 7 / (lambda0 * Real.sqrt (1 - (1 - 1 / A) ^ 2))) +
        (14 / 10 : ℝ) * (1 / 1000) < 4 * A / 7 := by
  refine ⟨2523 / 1000, by norm_num, ?_, ?_⟩
  · unfold C_n_circ_upper
    have hpow : ((7 : ℝ) - 1) ^ (1 - 1 / (7 : ℝ)) ≤ 4647 / 1000 := by
      have := rpow_one_sub_inv_le 7 (by omega) (q := 4647 / 1000) (by norm_num) (by norm_num)
      simpa using this
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · unfold lambda0
    have hJ_pos : 0 < J_n 7 := by
      unfold J_n; exact arsinh_pos_of_pos (Real.sqrt_pos.mpr (by norm_num))
    have hden_pos : 0 < (994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2523 / 1000)) ^ 2) := by
      positivity
    have ht_pos : 0 < Real.sqrt 5 * J_n 7 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2523 / 1000)) ^ 2)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hJ_pos) hden_pos
    have ht_le : Real.sqrt 5 * J_n 7 /
        ((994 / 1000 : ℝ) * Real.sqrt (1 - (1 - 1 / (2523 / 1000)) ^ 2)) ≤ 237 / 100 := by
      rw [div_le_iff₀ hden_pos]
      have h5 : Real.sqrt 5 < 2237 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hJ := J_n_7_lt
      have hden_lo : (797 / 1000 : ℝ) < Real.sqrt (1 - (1 - 1 / (2523 / 1000)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5, hJ_pos]
    have hE : (112 : ℝ) ≤ Real.exp (2 * (237 / 100)) := by
      have ht := taylor16_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (237 / 100))
      have hsum : (112 : ℝ) ≤ ∑ k ∈ Finset.range 17,
          (2 * (237 / 100 : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hj := j_le_of_exp_lower ht_pos ht_le (by norm_num) hE
    linarith

end AnosovPinching
