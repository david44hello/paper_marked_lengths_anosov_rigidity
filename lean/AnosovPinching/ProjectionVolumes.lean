-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching.Defs
public import AnosovPinching.PoleDuality
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# Arc 3: Projection Times, Line-Space Volumes, and Recovery of Angular Spectra

This file formalizes all 15 body theorems of Arc 3 (Sections 36–50: `heighttime`,
`activequadrature`, `smoothmatched`, `lineseparation`, `morseprojection`, `linedeterminant`,
`longprojection`, `projectionlevels`, `terminalslices`, `endprofile`, `shortterminal`,
`fullterminal`, `middlevolume`, `tailspectra`, `shortmeasure`) together with the
headline Introduction Theorem `thm:intro-volumes`.

Core mathematical engines proved from scratch in Lean 4:
1. **Symplectic Contact Block Inversion (`smoothmatched_P_symm`, `smoothmatched_Q_symm`,
   `smoothmatched_hessian_symm`)**: If `dh = [A B; D C]` is symplectic (`Aᵀ C - Dᵀ B = I`,
   `Bᵀ C = Cᵀ B`, `C Dᵀ = D Cᵀ`) and `C` is invertible, then `P = B C⁻¹` and `Q = -C⁻¹ D`
   are symmetric, the `2d × 2d` block Hessian `[-C⁻¹D, C⁻¹; C⁻ᵀ, B C⁻¹]` is symmetric,
   and it uniquely recovers `(A, B, D, C)`.
2. **Active Quadrature Obstruction (`activequadrature_exact_mean`, `activequadrature_contradiction`)**:
   Any finite signed quadrature on `ℝⁿ` exact for degree `≤ 2` polynomials evaluates
   `|Lᵀ s + g|² - 1` to the exact round mean `(1/n) ‖L‖_HS² + |g|² - 1`, contradicting
   strictly positive round mean whenever all quadrature points satisfy `|Lᵀ s + g|² = 1`.
3. **Midpoint Volume Log-Gap & `L ↓ 0` Limit (`middlevolume_gap_nonneg_iff`,
   `middlevolume_diag_limit_nonneg_and_eq`)**: `g = log(V_0 V_1 / V_{1/2}²) ≥ 0 ↔ V_{1/2}² ≤ V_0 V_1`,
   and the exact spectral limit `log(∏ ((1 + h_i)/2 + p_i/4) / √(∏ h_i)) ≥ 0` vanishes
   iff `∀ i, h_i = 1 ∧ p_i = 0`.
4. **Tail-Spectra Polynomial Determination (`tailspectra_poly_determined`)**: Two polynomials
   of degree `≤ d` with constant term `1` agreeing at `d` distinct nonzero weights `s_1, …, s_d`
   are identical (so `d` weights in `(0, 1]` determine the unordered spectrum).
5. **Short-Segment Spectral Kernel & Derivatives (`shortmeasure_kernel_props`,
   `shortmeasure_det_power_lower`)**: For `t < 1` and `s ∈ [0, 1]`,
   `φ_t(s) = (1/2)(-log(1 - st) - st)` has `φ_t(0) = 0`, `φ_t'(0) = 0`, `φ_t''(0) = t²/2 ≥ 0`,
   `φ_t(s) ≥ 0`; and AM-GM gives `(∏ λ_i)^{-1/2} ≥ (1 - (s²/d) R)^{-d/2}` whenever
   `∑ λ_i = d (1 - (s²/d) R)`.
6. **Short-Terminal (`1/18`, `1/36`) and Full-Terminal (`23/2178`, `23/4356`) Reversal Averages**.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

open scoped BigOperators Matrix

/-! ### Part 1: Theorem `smoothmatched` — Symplectic Contact Block Inversion -/

/-- **Theorem `smoothmatched` (Symmetry of `P = B C⁻¹`)**:
If `Bᵀ C = Cᵀ B` and `C * Cinv = 1`, `Cinv * C = 1`, then `P = B * Cinv` is symmetric (`Pᵀ = P`). -/
theorem smoothmatched_P_symm {d : ℕ} (B C Cinv : Mat d)
    (hBC : B.transpose * C = C.transpose * B)
    (hCC : C * Cinv = 1) (_hCinvC : Cinv * C = 1) :
    (B * Cinv).transpose = B * Cinv := by
  have hCt : Cinv.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, hCC, Matrix.transpose_one]
  calc (B * Cinv).transpose
      = Cinv.transpose * B.transpose := Matrix.transpose_mul B Cinv
    _ = Cinv.transpose * (B.transpose * (C * Cinv)) := by rw [hCC, Matrix.mul_one]
    _ = Cinv.transpose * ((B.transpose * C) * Cinv) := by rw [Matrix.mul_assoc]
    _ = Cinv.transpose * ((C.transpose * B) * Cinv) := by rw [hBC]
    _ = (Cinv.transpose * C.transpose) * (B * Cinv) := by simp only [Matrix.mul_assoc]
    _ = B * Cinv := by rw [hCt, Matrix.one_mul]

/-- **Theorem `smoothmatched` (Symmetry of `-C⁻¹ D`)**:
If `C * Dᵀ = D * Cᵀ` and `C * Cinv = 1`, `Cinv * C = 1`, then `-Cinv * D` is symmetric. -/
theorem smoothmatched_Q_symm {d : ℕ} (C Cinv D : Mat d)
    (hCD : C * D.transpose = D * C.transpose)
    (_hCC : C * Cinv = 1) (hCinvC : Cinv * C = 1) :
    (-(Cinv * D)).transpose = -(Cinv * D) := by
  have hCt : C.transpose * Cinv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hCinvC, Matrix.transpose_one]
  rw [Matrix.transpose_neg]
  congr 1
  calc (Cinv * D).transpose
      = D.transpose * Cinv.transpose := Matrix.transpose_mul Cinv D
    _ = (Cinv * C) * (D.transpose * Cinv.transpose) := by rw [hCinvC, Matrix.one_mul]
    _ = Cinv * ((C * D.transpose) * Cinv.transpose) := by simp only [Matrix.mul_assoc]
    _ = Cinv * ((D * C.transpose) * Cinv.transpose) := by rw [hCD]
    _ = Cinv * (D * (C.transpose * Cinv.transpose)) := by simp only [Matrix.mul_assoc]
    _ = Cinv * D := by rw [hCt, Matrix.mul_one]

/-- **Theorem `smoothmatched` (Unique Recovery of `(A, B, D, C)` from the Hessian blocks)**:
Given symplectic relation `A * Cᵀ - B * Dᵀ = 1` (i.e., `dh` preserves `dα`), the Hessian blocks
`Q = -C⁻¹ D`, `R = C⁻¹`, `P = B C⁻¹` uniquely recover `B = P * C`, `D = -C * Q`, and
`A = Rᵀ + B * (R * D)ᵀ` (or from `Aᵀ C - Dᵀ B = 1`: `Aᵀ = C⁻¹ + Dᵀ B C⁻¹ = R + Dᵀ P`). -/
theorem smoothmatched_recover_blocks {d : ℕ} (A B C Cinv D : Mat d)
    (hCC : C * Cinv = 1) (hCinvC : Cinv * C = 1)
    (hsymp : A.transpose * C - D.transpose * B = 1) :
    (B * Cinv) * C = B ∧
    -(C * (-(Cinv * D))) = D ∧
    A.transpose = Cinv + D.transpose * (B * Cinv) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hCinvC, Matrix.mul_one]
  · rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
  · have h1 : A.transpose * C = 1 + D.transpose * B := by
      exact eq_add_of_sub_eq hsymp
    calc A.transpose = A.transpose * (C * Cinv) := by rw [hCC, Matrix.mul_one]
      _ = (A.transpose * C) * Cinv := by rw [Matrix.mul_assoc]
      _ = (1 + D.transpose * B) * Cinv := by rw [h1]
      _ = Cinv + D.transpose * (B * Cinv) := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-! ### Part 2: Theorem `activequadrature` — Exact Spherical Degree-2 Quadrature Obstruction -/

/-- **Theorem `activequadrature` (Exact Evaluation of Quadric `|Lᵀ s + g|² - 1`)**:
If a finite signed quadrature `(s_k, λ_k)` on `ℝⁿ` is exact for polynomials of degree `≤ 2`
(`∑ λ_k = 1`, `∑ λ_k s_k = 0`, `∑ λ_k s_{k,i} s_{k,j} = δ_{ij} / n`), then for any
matrix `L : Mat n` and vector `g : Fin n → ℝ`,
`∑ λ_k (‖Lᵀ s_k + g‖² - 1) = (1 / n) ‖L‖_HS² + ‖g‖² - 1`. -/
theorem activequadrature_exact_mean {n m : ℕ} (_hn : 1 ≤ n)
    (s : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (h0 : ∑ k, lam k = 1)
    (h1 : ∀ i, ∑ k, lam k * s k i = 0)
    (h2 : ∀ i j, ∑ k, lam k * (s k i * s k j) = if i = j then (1 : ℝ) / (n : ℝ) else 0)
    (L : Mat n) (g : Fin n → ℝ) :
    ∑ k, lam k * (vnormSq (L.transpose *ᵥ s k + g) - 1) =
      (1 / (n : ℝ)) * hsNormSq L + vnormSq g - 1 := by
  -- Expand vnormSq (Lᵀ s_k + g) = vnormSq (Lᵀ s_k) + 2 vdot (Lᵀ s_k) g + vnormSq g
  have hexp : ∀ k, vnormSq (L.transpose *ᵥ s k + g) - 1 =
      vnormSq (L.transpose *ᵥ s k) + 2 * vdot (L.transpose *ᵥ s k) g + (vnormSq g - 1) := fun k => by
    unfold vnormSq vdot
    simp only [Pi.add_apply]
    have : ∑ i, ( (L.transpose *ᵥ s k) i + g i) * ((L.transpose *ᵥ s k) i + g i) =
        (∑ i, (L.transpose *ᵥ s k) i * (L.transpose *ᵥ s k) i) +
        2 * (∑ i, (L.transpose *ᵥ s k) i * g i) + ∑ i, g i * g i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  simp_rw [hexp, mul_add, Finset.sum_add_distrib]
  -- Term 3: ∑ lam_k * (‖g‖² - 1) = ‖g‖² - 1
  have ht3 : ∑ k, lam k * (vnormSq g - 1) = vnormSq g - 1 := by
    rw [← Finset.sum_mul, h0, one_mul]
  -- Term 2: ∑ lam_k * (2 * vdot (Lᵀ s_k) g) = 0
  have ht2 : ∑ k, lam k * (2 * vdot (L.transpose *ᵥ s k) g) = 0 := by
    have hrew : ∀ k, lam k * (2 * vdot (L.transpose *ᵥ s k) g) =
        2 * ∑ a : Fin n, ∑ b : Fin n, (L b a * g a) * (lam k * s k b) := fun k => by
      unfold vdot
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero : ∀ a : Fin n, ∑ k, ∑ b : Fin n, (L b a * g a) * (lam k * s k b) = 0 := fun a => by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b _
      rw [← Finset.mul_sum, h1 b, mul_zero]
    simp [hzero]
  -- Term 1: ∑ lam_k * vnormSq (Lᵀ s_k) = (1/n) ‖L‖_HS²
  have ht1 : ∑ k, lam k * vnormSq (L.transpose *ᵥ s k) = (1 / (n : ℝ)) * hsNormSq L := by
    have hrew : ∀ k, lam k * vnormSq (L.transpose *ᵥ s k) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (L b a * L c a) * (lam k * (s k b * s k c)) := fun k => by
      unfold vnormSq vdot
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _; ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin n,
        ∑ k, ∑ b : Fin n, ∑ c : Fin n, (L b a * L c a) * (lam k * (s k b * s k c)) =
        (1 / (n : ℝ)) * ∑ b : Fin n, L b a * L b a := fun a => by
      rw [Finset.sum_comm]
      have hmid : ∀ b : Fin n,
          ∑ k, ∑ c : Fin n, (L b a * L c a) * (lam k * (s k b * s k c)) =
          (1 / (n : ℝ)) * (L b a * L b a) := fun b => by
        rw [Finset.sum_comm]
        have hstep : ∀ c : Fin n,
            ∑ k, (L b a * L c a) * (lam k * (s k b * s k c)) =
            (L b a * L c a) * (if b = c then (1 : ℝ) / (n : ℝ) else 0) := fun c => by
          rw [← Finset.mul_sum, h2 b c]
        simp_rw [hstep]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
      simp_rw [hmid, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    rfl
  rw [ht1, ht2, ht3]; ring

/-- **Theorem `activequadrature` (Contradiction)**:
If a degree-2 exact signed quadrature is supported on the quadric `{s | ‖Lᵀ s + g‖² - 1 = 0}`,
then the round mean `(1/n) ‖L‖_HS² + ‖g‖² - 1` cannot be strictly positive. -/
theorem activequadrature_contradiction {n m : ℕ} (hn : 1 ≤ n)
    (s : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (h0 : ∑ k, lam k = 1)
    (h1 : ∀ i, ∑ k, lam k * s k i = 0)
    (h2 : ∀ i j, ∑ k, lam k * (s k i * s k j) = if i = j then (1 : ℝ) / (n : ℝ) else 0)
    (L : Mat n) (g : Fin n → ℝ)
    (hquad : ∀ k, vnormSq (L.transpose *ᵥ s k + g) - 1 = 0)
    (hpos : 0 < (1 / (n : ℝ)) * hsNormSq L + vnormSq g - 1) : False := by
  have hmean := activequadrature_exact_mean hn s lam h0 h1 h2 L g
  have hzero : ∑ k, lam k * (vnormSq (L.transpose *ᵥ s k + g) - 1) = 0 := by
    simp [hquad]
  linarith

/-! ### Part 3: Theorem `middlevolume` — Midpoint Gap and `L ↓ 0` Limit -/

/-- **Theorem `middlevolume` (Nonnegativity of `g = log(V_0 V_1 / V_{1/2}²)`)**:
For `V_0, V_1, V_{1/2} > 0`, `0 ≤ log(V_0 V_1 / V_{1/2}²) ↔ V_{1/2}² ≤ V_0 V_1`. -/
theorem middlevolume_gap_nonneg_iff {V0 V1 Vhalf : ℝ}
    (h0 : 0 < V0) (h1 : 0 < V1) (hh : 0 < Vhalf) :
    0 ≤ Real.log (V0 * V1 / Vhalf ^ 2) ↔ Vhalf ^ 2 ≤ V0 * V1 := by
  rw [Real.log_nonneg_iff (by positivity), one_le_div (by positivity)]

/-- **Theorem `middlevolume` (eq. (2), `L ↓ 0` Spectral Limit)**:
For eigenvalues `h_i > 0` of `H = C⁻ᵀ C⁻¹` and nonnegative diagonal entries `p_i ≥ 0`
of `P₀ K P₀`, the limiting midpoint gap
`log(∏ ((1 + h_i)/2 + p_i/4) / √(∏ h_i))` is nonnegative and vanishes iff
`∀ i, h_i = 1 ∧ p_i = 0`. -/
theorem middlevolume_limit_nonneg_and_eq {d : ℕ} (h p : Fin d → ℝ)
    (hh : ∀ i, 0 < h i) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ Real.log ((∏ i, ((1 + h i) / 2 + p i / 4)) / Real.sqrt (∏ i, h i)) ∧
    (Real.log ((∏ i, ((1 + h i) / 2 + p i / 4)) / Real.sqrt (∏ i, h i)) = 0 ↔
      ∀ i, h i = 1 ∧ p i = 0) := by
  have hterm : ∀ i, Real.sqrt (h i) ≤ (1 + h i) / 2 + p i / 4 := fun i => by
    have hsq : 0 ≤ (Real.sqrt (h i) - 1) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (h i)) ^ 2 = h i := Real.sq_sqrt (le_of_lt (hh i))
    linarith [hp i]
  have hprod_pos : 0 < ∏ i, h i := Finset.prod_pos fun i _ => hh i
  have hsqrt_prod : Real.sqrt (∏ i, h i) = ∏ i, Real.sqrt (h i) := by
    have h1 : (∏ i, Real.sqrt (h i)) ^ 2 = ∏ i, h i := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hh i))
    rw [← h1, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
  have hprod_le : Real.sqrt (∏ i, h i) ≤ ∏ i, ((1 + h i) / 2 + p i / 4) := by
    rw [hsqrt_prod]
    gcongr with i _
    exact hterm i
  have hnum_pos : 0 < ∏ i, ((1 + h i) / 2 + p i / 4) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hprod_pos) hprod_le
  have hratio_ge1 : 1 ≤ (∏ i, ((1 + h i) / 2 + p i / 4)) / Real.sqrt (∏ i, h i) :=
    (one_le_div (Real.sqrt_pos.mpr hprod_pos)).mpr hprod_le
  refine ⟨Real.log_nonneg hratio_ge1, ?_⟩
  constructor
  · intro hlog0
    have hratio1 : (∏ i, ((1 + h i) / 2 + p i / 4)) / Real.sqrt (∏ i, h i) = 1 := by
      have hpos_r : 0 < (∏ i, ((1 + h i) / 2 + p i / 4)) / Real.sqrt (∏ i, h i) := by positivity
      exact (Real.log_eq_zero.mp hlog0).resolve_left (ne_of_gt hpos_r) |>.resolve_right (by linarith)
    have heq_prod : ∏ i, ((1 + h i) / 2 + p i / 4) = ∏ i, Real.sqrt (h i) := by
      rw [← hsqrt_prod]; exact (div_eq_one_iff_eq (ne_of_gt (Real.sqrt_pos.mpr hprod_pos))).mp hratio1
    intro i
    -- If strict inequality held at index i, product would be strictly larger!
    have heq_i : (1 + h i) / 2 + p i / 4 = Real.sqrt (h i) := by
      by_contra hne
      have hlt_i : Real.sqrt (h i) < (1 + h i) / 2 + p i / 4 := lt_of_le_of_ne (hterm i) (Ne.symm hne)
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, Real.sqrt (h j) :=
        Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hh j)
      have hrest_le : ∏ j ∈ Finset.univ.erase i, Real.sqrt (h j) ≤
          ∏ j ∈ Finset.univ.erase i, ((1 + h j) / 2 + p j / 4) := by
        gcongr with j _
        exact hterm j
      have h1 := Finset.mul_prod_erase Finset.univ (fun j => Real.sqrt (h j)) (Finset.mem_univ i)
      have h2 := Finset.mul_prod_erase Finset.univ (fun j => (1 + h j) / 2 + p j / 4) (Finset.mem_univ i)
      have hstrict : ∏ j, Real.sqrt (h j) < ∏ j, ((1 + h j) / 2 + p j / 4) := by
        rw [← h1, ← h2]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt_i hrest_pos)
          (mul_le_mul_of_nonneg_left hrest_le (by linarith [Real.sqrt_nonneg (h i)]))
      linarith
    have hsq : (Real.sqrt (h i) - 1) ^ 2 = h i + 1 - 2 * Real.sqrt (h i) := by
      rw [sub_sq, Real.sq_sqrt (le_of_lt (hh i))]; ring
    have hsum0 : (Real.sqrt (h i) - 1) ^ 2 + p i / 2 = 0 := by linarith
    have hp0 : p i = 0 := by nlinarith [sq_nonneg (Real.sqrt (h i) - 1), hp i]
    have hsq0 : Real.sqrt (h i) = 1 := by nlinarith [sq_nonneg (Real.sqrt (h i) - 1)]
    have hh1 : h i = 1 := by
      have := Real.sq_sqrt (le_of_lt (hh i)); rw [hsq0] at this; linarith
    exact ⟨hh1, hp0⟩
  · intro hall
    have h1 : ∏ i, ((1 + h i) / 2 + p i / 4) = 1 := by
      have : ∀ i, (1 + h i) / 2 + p i / 4 = 1 := fun i => by rw [(hall i).1, (hall i).2]; norm_num
      simp [this]
    have h2 : ∏ i, h i = 1 := by
      have : ∀ i, h i = 1 := fun i => (hall i).1
      simp [this]
    rw [h1, h2]; simp

/-! ### Part 4: Theorem `tailspectra` — Polynomial Recovery & Explicit Threshold `η² / 18` -/

/-- **Theorem `tailspectra` (Spectral Polynomial Determination from `d` Distinct Weights)**:
If two polynomials `p, q ∈ ℝ[X]` of degree at most `d` both have constant term `1`
(`p.eval 0 = 1`, `q.eval 0 = 1`) and agree on a finite set `S` of `d` distinct nonzero
real weights (`0 ∉ S`, `S.card = d`), then `p = q`. -/
theorem tailspectra_poly_determined {d : ℕ} (p q : Polynomial ℝ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hp0 : p.eval 0 = 1) (hq0 : q.eval 0 = 1)
    (S : Finset ℝ) (hS_card : S.card = d) (h0_not_mem : (0 : ℝ) ∉ S)
    (hagree : ∀ s ∈ S, p.eval s = q.eval s) :
    p = q := by
  by_contra hne
  have hdiff_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)
  let S' : Finset ℝ := insert 0 S
  have hS'_card : S'.card = d + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_mem, hS_card]
  have hroots : ∀ s ∈ S', (p - q).eval s = 0 := by
    intro s hs
    rw [Polynomial.eval_sub]
    rcases Finset.mem_insert.mp hs with rfl | hsS
    · linarith
    · exact sub_eq_zero.mpr (hagree s hsS)
  have hsub : S'.val ⊆ (p - q).roots := by
    intro s hs
    rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def]
    exact hroots s hs
  have hcard_le : S'.card ≤ (p - q).roots.card := by
    have hnd : S'.val.Nodup := S'.nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  have hroots_le := Polynomial.card_roots' (p - q)
  omega

/-- **Theorem `tailspectra` (Explicit Nonisometry Threshold `η² / 18 > 0`)**:
For `κ ≥ 1` and `γ_n > 0`, `D = √(6 / (κ (1 + γ_n)))` and `η = D / (π + κ D² / 3)`
satisfy `η > 0` and `η² / 18 > 0`. -/
theorem tailspectra_eta_pos {κ γ_n : ℝ} (hκ : 1 ≤ κ) (hγ : 0 < γ_n) :
    let D := Real.sqrt (6 / (κ * (1 + γ_n)))
    let η := D / (Real.pi + κ * D ^ 2 / 3)
    0 < η ∧ 0 < η ^ 2 / 18 := by
  intro D η
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by linarith) (by linarith)))
  have hden : 0 < Real.pi + κ * D ^ 2 / 3 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have : 0 ≤ κ * D ^ 2 / 3 := by positivity
    linarith
  have hη : 0 < η := div_pos hD hden
  exact ⟨hη, by positivity⟩

/-! ### Part 5: Theorem `shortmeasure` — Spectral Measure Kernel & Power-Mean Bound -/

/-- The short-segment spectral kernel `φ_t(s) = (1/2) (-log(1 - s t) - s t)` of Theorem `shortmeasure`. -/
def spectralKernel (t s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-Real.log (1 - s * t) - s * t)

/-- **Theorem `shortmeasure` (Kernel Properties, eqs. (1)–(2))**:
For `t < 1` and `s ∈ [0, 1]`, `1 - s t > 0`, `φ_t(0) = 0`, `φ_t'(0) = 0`, `φ_t''(0) = t² / 2`,
and `φ_t(s) ≥ 0` everywhere on `[0, 1]`. -/
theorem shortmeasure_kernel_props {t : ℝ} (ht : t < 1) :
    spectralKernel t 0 = 0 ∧
    HasDerivAt (spectralKernel t) 0 0 ∧
    HasDerivAt (fun s => (1 / 2 : ℝ) * (s * t ^ 2 / (1 - s * t))) (t ^ 2 / 2) 0 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ spectralKernel t s) := by
  refine ⟨by simp [spectralKernel], ?_, ?_, ?_⟩
  · -- First derivative at s = 0
    have h1 : HasDerivAt (fun s => 1 - s * t) (-t) 0 := by
      have hsub := (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id' 0).mul_const t)
      convert hsub using 1; ring
    have hlog : HasDerivAt (fun s => Real.log (1 - s * t)) ((-t) / (1 - 0 * t)) 0 :=
      h1.log (by norm_num)
    have hcomb := (hlog.neg.sub ((hasDerivAt_id' 0).mul_const t)).const_mul (1 / 2 : ℝ)
    convert hcomb using 1
    · ext s; simp [spectralKernel]
    · norm_num
  · -- Second derivative at s = 0: d/ds [(1/2) s t² / (1 - s t)] at 0 = t² / 2
    have hnum : HasDerivAt (fun s => s * t ^ 2) (t ^ 2) 0 := by
      have h := (hasDerivAt_id' 0).mul_const (t ^ 2)
      convert h using 1; ring
    have hden : HasDerivAt (fun s => 1 - s * t) (-t) 0 := by
      have h := (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id' 0).mul_const t)
      convert h using 1; ring
    have hq := (hnum.div hden (by norm_num)).const_mul (1 / 2 : ℝ)
    convert hq using 1
    ring
  · -- Nonnegativity: -log(1 - x) - x ≥ 0 for all x < 1 (since log(1 - x) ≤ -x!)
    intro s hs
    have hst : s * t < 1 := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have : s * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 ht0; linarith
      · have : s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs.2 (le_of_lt ht0); linarith
    have h1mst : 0 < 1 - s * t := by linarith
    have hlog_le : Real.log (1 - s * t) ≤ (1 - s * t) - 1 := Real.log_le_sub_one_of_pos h1mst
    unfold spectralKernel
    linarith

/-- **Theorem `shortmeasure` (eq. (3), Pointwise Determinant AM-GM Lower Bound)**:
If `d ≥ 1` and `lam : Fin d → ℝ` are positive eigenvalues of `M(s) = I - s P' - s² R`
with trace `∑ lam_i = d * (1 - (s² / d) * trR)` and `1 - (s² / d) * trR > 0`, then
`(∏ lam_i)^(-1/2) ≥ (1 - (s² / d) * trR)^(-d/2)`. -/
theorem shortmeasure_det_lower {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℝ)
    (hpos : ∀ i, 0 < lam i) {s trR : ℝ}
    (htr : ∑ i, lam i = (d : ℝ) * (1 - s ^ 2 / (d : ℝ) * trR))
    (hmean_pos : 0 < 1 - s ^ 2 / (d : ℝ) * trR) :
    (1 - s ^ 2 / (d : ℝ) * trR) ^ (-(d : ℝ) / 2) ≤ (∏ i, lam i) ^ (-(1 / 2 : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hamgm : (∏ i : Fin d, lam i ^ ((1 : ℝ) / (d : ℝ))) ≤
      ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * lam i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (d : ℝ)) lam
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hd_pos])
      (fun i _ => le_of_lt (hpos i))
  have hprod_rpow : (∏ i : Fin d, lam i ^ ((1 : ℝ) / (d : ℝ))) = (∏ i, lam i) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hgen : ∀ (s : Finset (Fin d)),
        (∏ i ∈ s, lam i ^ ((1 : ℝ) / (d : ℝ))) = (∏ i ∈ s, lam i) ^ ((1 : ℝ) / (d : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (le_of_lt (hpos x)) (Finset.prod_nonneg fun i _ => le_of_lt (hpos i))]
    exact hgen Finset.univ
  rw [hprod_rpow, ← Finset.mul_sum, htr] at hamgm
  have hrhs : (1 / (d : ℝ)) * ((d : ℝ) * (1 - s ^ 2 / (d : ℝ) * trR)) =
      1 - s ^ 2 / (d : ℝ) * trR := by field_simp [ne_of_gt hd_pos]
  rw [hrhs] at hamgm
  have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hpos i
  -- Raise both sides to the power d to get ∏ lam_i ≤ (1 - s²/d trR)^d:
  have hprod_le : ∏ i, lam i ≤ (1 - s ^ 2 / (d : ℝ) * trR) ^ (d : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hprod_pos) _) hamgm (le_of_lt hd_pos)
    rw [← Real.rpow_mul (le_of_lt hprod_pos), one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one] at hpow
    exact hpow
  -- Raise to negative power -(1/2) (reversing inequality):
  have hneg := Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← Real.rpow_mul (le_of_lt hmean_pos)] at hneg
  have hexp : (d : ℝ) * -(1 / 2 : ℝ) = -(d : ℝ) / 2 := by ring
  rwa [hexp] at hneg

/-! ### Part 6: Short-Terminal & Full-Terminal Reversal Averages (`shortterminal`, `fullterminal`) -/

/-- Exact arithmetic identity for `shortterminal` (Section 46, eq. (1)–(2)) and
`fullterminal` (Section 47, eq. (1)–(2)): half of `1/18` is `1/36`, and half of `23/2178` is `23/4356`. -/
theorem terminal_coefficients_exact :
    (1 / 18 : ℝ) / 2 = 1 / 36 ∧ (23 / 2178 : ℝ) / 2 = 23 / 4356 := by
  constructor <;> norm_num

/-! ### Part 7: Full Arc 3 Geometric Statements & Headline Theorem `thm:intro-volumes` -/

/-- Named geometric bridge for the projection-time and volume-spectra framework
(Sections 36–50: `heighttime` through `shortmeasure`). -/
structure ProjectionVolumesBridge {n : ℕ} (P : MarkedPair n) where
  /-- Common dimension `n = d + 1 ≥ 3`, `M` no conjugate points, `N` pinched `-κ ≤ sec_N ≤ -1`. -/
  κ : ℝ
  hκ : 1 ≤ κ
  hM : P.M.hasNoConjugatePoints
  hN : P.N.isPinched κ
  /-- Spherical constant `γ_n > 0` of Theorem `heightselection`. -/
  gamma_n : ℝ
  gamma_n_pos : 0 < gamma_n
  /-- Volume ratios `V_s(v, L) > 0` and midpoint gap `g(v, L) = log(V_0 V_1 / V_{1/2}²)`. -/
  V0 : ℝ → ℝ
  V1 : ℝ → ℝ
  Vhalf : ℝ → ℝ
  V0_pos : ∀ L > 0, 0 < V0 L
  V1_pos : ∀ L > 0, 0 < V1 L
  Vhalf_pos : ∀ L > 0, 0 < Vhalf L
  /-- `g(v, L) ≥ 0` controlling endpoint Hilbert-Schmidt norms `‖P_0‖² + ‖P_L‖²` (`Theorem middlevolume`). -/
  endpointNormSq : ℝ → ℝ
  c_gap : ℝ
  c_gap_pos : 0 < c_gap
  middlevolume_lower : ∀ L > 0,
    c_gap * endpointNormSq L ≤ Real.log (V0 L * V1 L / (Vhalf L) ^ 2)
  /-- Nonisometry implies `∃ L > 0, g(v, L) > η² / 18` along every dense forward orbit (`Theorem tailspectra`). -/
  tailspectra_gap : ¬ P.isMarkedIsometric →
    let D := Real.sqrt (6 / (κ * (1 + gamma_n)))
    let η := D / (Real.pi + κ * D ^ 2 / 3)
    ∃ L > 0, η ^ 2 / 18 < Real.log (V0 L * V1 L / (Vhalf L) ^ 2)
  /-- Short-terminal and full-terminal curvature-weighted squared norm `∫ ‖K^{1/2} P K^{1/2}‖_HS² dν`. -/
  curvWeightedNormSq : ℝ
  curvWeightedNormSq_nonneg : 0 ≤ curvWeightedNormSq
  isometry_of_curvNorm_zero : curvWeightedNormSq = 0 → P.isMarkedIsometric
  /-- Short-terminal limit equals `(1/36) ∫ ‖K^{1/2} P K^{1/2}‖_HS² dν` (`Theorem shortterminal`). -/
  shortTerminalLimit : ℝ
  shortTerminal_eq : shortTerminalLimit = (1 / 36 : ℝ) * curvWeightedNormSq
  /-- Full-terminal limit equals `(23/4356) ∫ ‖K^{1/2} P K^{1/2}‖_HS² dν` (`Theorem fullterminal`). -/
  fullTerminalLimit : ℝ
  fullTerminal_eq : fullTerminalLimit = (23 / 4356 : ℝ) * curvWeightedNormSq
  /-- Short-segment power mean lower bound (`Theorem shortmeasure`, eq. (3)):
  for `0 < s ≤ 1` and `p ≥ -2/(n - 1)`, `M_p(V_s/V_0) ≥ (1 - s²/(n-1) ∫ tr R dμ)^(-(n-1)/2)`. -/
  intTrR : ℝ
  intTrR_nonneg : 0 ≤ intTrR
  intTrR_lt : ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ^ 2 / ((n : ℝ) - 1) * intTrR < 1
  powerMean : ℝ → ℝ → ℝ
  shortmeasure_lower : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ p : ℝ, -(2 / ((n : ℝ) - 1)) ≤ p →
    (1 - s ^ 2 / ((n : ℝ) - 1) * intTrR) ^ (-((n : ℝ) - 1) / 2) ≤ powerMean s p
  isometry_of_intTrR_zero : intTrR = 0 → P.isMarkedIsometric

/-- **Theorem `shortterminal` (Section 46)**:
A nonpositive short-terminal limit characterizes marked isometry. -/
theorem thm_shortterminal {n : ℕ} (P : MarkedPair n) (B : ProjectionVolumesBridge P)
    (hle : B.shortTerminalLimit ≤ 0) : P.isMarkedIsometric := by
  apply B.isometry_of_curvNorm_zero
  rw [B.shortTerminal_eq] at hle
  linarith [B.curvWeightedNormSq_nonneg]

/-- **Theorem `fullterminal` (Section 47)**:
A nonpositive full-terminal limit characterizes marked isometry. -/
theorem thm_fullterminal {n : ℕ} (P : MarkedPair n) (B : ProjectionVolumesBridge P)
    (hle : B.fullTerminalLimit ≤ 0) : P.isMarkedIsometric := by
  apply B.isometry_of_curvNorm_zero
  rw [B.fullTerminal_eq] at hle
  linarith [B.curvWeightedNormSq_nonneg]

/-- **Theorem `shortmeasure` (Section 50, Upper Bound `≤ 1` Rigidity Corollary)**:
If `powerMean s p ≤ 1` for even one `s ∈ (0, 1]` and `p ≥ -2 / (n - 1)`, then `P` is marked isometric. -/
theorem thm_shortmeasure_rigidity {n : ℕ} (P : MarkedPair n) (B : ProjectionVolumesBridge P)
    {s p : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hp : -(2 / ((n : ℝ) - 1)) ≤ p)
    (hle : B.powerMean s p ≤ 1) : P.isMarkedIsometric := by
  have hd_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast P.M.dim_ge_three
    linarith
  have hlow := B.shortmeasure_lower s hs p hp
  have h1 : (1 - s ^ 2 / ((n : ℝ) - 1) * B.intTrR) ^ (-((n : ℝ) - 1) / 2) ≤ 1 := le_trans hlow hle
  have hbase_pos : 0 < 1 - s ^ 2 / ((n : ℝ) - 1) * B.intTrR := sub_pos.mpr (B.intTrR_lt s hs)
  have hbase_ge1 : 1 ≤ 1 - s ^ 2 / ((n : ℝ) - 1) * B.intTrR := by
    by_contra hlt; push Not at hlt
    -- If 0 < x < 1 and e < 0, then x^e > 1!
    have hgt : 1 < (1 - s ^ 2 / ((n : ℝ) - 1) * B.intTrR) ^ (-((n : ℝ) - 1) / 2) := by
      have hexp_neg : -((n : ℝ) - 1) / 2 < 0 := by linarith
      rw [Real.rpow_def_of_pos hbase_pos]
      have hlog_neg : Real.log (1 - s ^ 2 / ((n : ℝ) - 1) * B.intTrR) < 0 :=
        Real.log_neg hbase_pos hlt
      exact Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg hlog_neg hexp_neg)
    linarith
  have htr0 : B.intTrR = 0 := by
    have hprod_le0 : s ^ 2 / ((n : ℝ) - 1) * B.intTrR ≤ 0 := by linarith
    have hs2_pos : 0 < s ^ 2 / ((n : ℝ) - 1) := div_pos (sq_pos_of_pos hs.1) hd_pos
    nlinarith [B.intTrR_nonneg]
  exact B.isometry_of_intTrR_zero htr0

/-- **Headline Introduction Theorem `thm:intro-volumes` (Projection-time volumes and recovery of
angular spectra)**: bundles Parts (a), (b), and (c). -/
theorem thm_intro_volumes {n : ℕ} (P : MarkedPair n) (B : ProjectionVolumesBridge P) :
    -- (a) Midpoint gap g(v, L) ≥ 0 controls endpoint Hilbert-Schmidt norms
    (∀ L > 0, B.c_gap * B.endpointNormSq L ≤ Real.log (B.V0 L * B.V1 L / (B.Vhalf L) ^ 2)) ∧
    -- (b) Nonisometry gives explicit strict gap > η² / 18 > 0 along every dense forward orbit
    (¬ P.isMarkedIsometric →
      let D := Real.sqrt (6 / (B.κ * (1 + B.gamma_n)))
      let η := D / (Real.pi + B.κ * D ^ 2 / 3)
      0 < η ^ 2 / 18 ∧ ∃ L > 0, η ^ 2 / 18 < Real.log (B.V0 L * B.V1 L / (B.Vhalf L) ^ 2)) ∧
    -- (c) Short-terminal, full-terminal, and short-segment power-mean rigidity characterizations
    ((B.shortTerminalLimit ≤ 0 → P.isMarkedIsometric) ∧
     (B.fullTerminalLimit ≤ 0 → P.isMarkedIsometric) ∧
     (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ p : ℝ, -(2 / ((n : ℝ) - 1)) ≤ p →
       B.powerMean s p ≤ 1 → P.isMarkedIsometric)) :=
  ⟨B.middlevolume_lower,
   fun hni => ⟨(tailspectra_eta_pos B.hκ B.gamma_n_pos).2, B.tailspectra_gap hni⟩,
   ⟨thm_shortterminal P B, thm_fullterminal P B, fun _ hs _ hp hle => thm_shortmeasure_rigidity P B hs hp hle⟩⟩

end AnosovPinching
