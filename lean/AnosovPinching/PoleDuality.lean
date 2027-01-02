-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnosovPinching.Defs
public import AnosovPinching.HyperbolicBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pole Duality, Quadpole Determinant Minimum, and Mixture Variance Engine (Arc 2)

This file proves the core linear-algebraic, spectral, convex-duality, and probabilistic
lemmas driving Theorems `quadpole`, `weightedradius`, `dualpole`, `dualdimensions`,
and `geometricpole` (Sections 24–35 of version 2):

1. **Quadpole Trace Comparison (`quadpole_trace_bound`)**: For `E = n ∑ w_k (s_k ⊗ (K_k s_k)ᵀ)`
   with symmetric PSD `K_k` and `D = (E + Eᵀ)/2`, if `n ∑ w_k ⟨K_k (D s_k), D s_k⟩ ≤ L ‖D‖_HS²`,
   then `‖D‖_HS² ≤ L tr(D)`, and `D = 0 → E = 0`.
2. **Quadpole Eigenvalue Determinant Minimum (`quadpole_prod_ge_one`)**: For `n ≥ 3`,
   `0 < L < L_*(n)`, and real eigenvalues `λ_i` with `∑ λ_i² ≤ L ∑ λ_i`, every `1 + λ_i > 0`
   and `∏ (1 + λ_i) ≥ 1`, with equality iff every `λ_i = 0`.
3. **Dual Pole Pointwise Bound (`dQ_nonneg`, `dQ_le_half_n_hQ`)**: For symmetric PSD `Q`
   with eigenvalues `λ_1, …, λ_n ≥ 0`, `0 ≤ d_Q(s) ≤ (n / 2) h_Q`.
4. **Dual Pole Padding & Bounded-Density Criterion (`dualpole_density_criterion`,
   `dualdimensions_density_criterion`)**: Padding `d_Q / h_Q` to a bounded probability
   density `0 ≤ W ≤ A` yields `∑ w_k L_k d_Q(s_k) < 2 h_Q` from `∑ w_k W_k L_k < 4 A / n`.
5. **Dual Pole Trace Inequality (`dualpole_trace_lower`)**: For symmetric `0 ≤ K_k ≤ L_k I`
   and symmetric PSD `Q`, `tr(Q (I + E)) / n ≥ tr(Q) / n - (1/2) ∑ w_k L_k d_Q(s_k)`.
6. **Dual Pole Determinant Bound (`dualpole_det_ge_one`)**: If `tr(P⁻¹ P) / n > (det P⁻¹)^(1/n)`
   (from the trace test for nonscalar `P > 0`), then `det P > 1`.
7. **Mixture Variance Inequality (`dualdimensions_mixture_variance`)**: For `A > 1`, `p = 1/A`,
   `c = (1 - p)²`, zero-mean vectors `z_k` enclosed in a Euclidean ball of radius `J`, and
   any density `0 ≤ W_k ≤ A` with `∑ w_k W_k = 1`,
   `∑ w_k W_k ‖z_k‖² ≤ J² / (1 - (1 - 1/A)²)`.
8. **Geometric Pole Strict Improvement (`geometricpole_trace_lower`)**:
   Under `∑ w_k L_k d_Q(s_k) ≤ (2 + η) h_Q` and the geometric excess `≥ (3/2) η h_Q`,
   `tr(Q(I+E))/n ≥ (det Q)^(1/n) + (η/2) h_Q`.
-/

@[expose] public section

noncomputable section

namespace AnosovPinching

open scoped BigOperators Matrix

/-! ### Part 1: Basic Hilbert--Schmidt, Outer-Product, and PSD Form Algebra -/

/-- Dot product of two vectors in `Fin n → ℝ`. -/
def vdot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm of a vector in `Fin n → ℝ`. -/
def vnormSq {n : ℕ} (u : Fin n → ℝ) : ℝ := vdot u u

lemma vdot_comm {n : ℕ} (u v : Fin n → ℝ) : vdot u v = vdot v u := by
  unfold vdot; apply Finset.sum_congr rfl; intro i _; ring

lemma vnormSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vnormSq u := by
  unfold vnormSq vdot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma vnormSq_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : vnormSq u = 0 ↔ u = 0 := by
  unfold vnormSq vdot
  constructor
  · intro h
    funext i
    have hi : u i * u i = 0 := by
      have hle := Finset.single_le_sum (f := fun j => u j * u j)
        (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      linarith [mul_self_nonneg (u i)]
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- Cauchy--Schwarz for `vdot`: `(vdot u v)² ≤ vnormSq u * vnormSq v`. -/
theorem vdot_sq_le {n : ℕ} (u v : Fin n → ℝ) :
    (vdot u v) ^ 2 ≤ vnormSq u * vnormSq v := by
  unfold vnormSq vdot
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  convert h using 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- A matrix `K : Mat n` is symmetric positive semidefinite (in coordinate form). -/
structure IsSymPSD {n : ℕ} (K : Mat n) : Prop where
  symm : K.transpose = K
  psd : ∀ x : Fin n → ℝ, 0 ≤ vdot x (K *ᵥ x)

/-- Cauchy--Schwarz for a symmetric PSD quadratic form `⟨K x, y⟩`. -/
theorem psd_cauchy_schwarz {n : ℕ} {K : Mat n} (hK : IsSymPSD K) (x y : Fin n → ℝ) :
    (vdot x (K *ᵥ y)) ^ 2 ≤ vdot x (K *ᵥ x) * vdot y (K *ᵥ y) := by
  have hsym : ∀ a b : Fin n → ℝ, vdot a (K *ᵥ b) = vdot b (K *ᵥ a) := fun a b => by
    unfold vdot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    have hij : K i j = K j i := by
      have := congr_fun (congr_fun hK.symm j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have hquad : ∀ t : ℝ, 0 ≤ vdot x (K *ᵥ x) * t ^ 2 + 2 * vdot x (K *ᵥ y) * t + vdot y (K *ᵥ y) := by
    intro t
    have h := hK.psd (t • x + y)
    have hexp : vdot (t • x + y) (K *ᵥ (t • x + y)) =
        vdot x (K *ᵥ x) * t ^ 2 + 2 * vdot x (K *ᵥ y) * t + vdot y (K *ᵥ y) := by
      have h1 : K *ᵥ (t • x + y) = t • (K *ᵥ x) + K *ᵥ y := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [h1]
      have hlin : vdot (t • x + y) (t • (K *ᵥ x) + K *ᵥ y) =
          t ^ 2 * vdot x (K *ᵥ x) + t * vdot x (K *ᵥ y) + t * vdot y (K *ᵥ x) + vdot y (K *ᵥ y) := by
        unfold vdot
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin, hsym y x]; ring
    linarith
  have ha := hK.psd x
  have hc := hK.psd y
  by_cases ha0 : vdot x (K *ᵥ x) = 0
  · -- If a = 0 then 2 b t + c ≥ 0 for all t, so b = 0
    have hb0 : vdot x (K *ᵥ y) = 0 := by
      by_contra hne
      have h := hquad (-(vdot y (K *ᵥ y) + 1) / (2 * vdot x (K *ᵥ y)))
      rw [ha0, zero_mul, zero_add] at h
      have hmul : 2 * vdot x (K *ᵥ y) * (-(vdot y (K *ᵥ y) + 1) / (2 * vdot x (K *ᵥ y))) =
          -(vdot y (K *ᵥ y) + 1) := by field_simp [hne]
      linarith
    rw [ha0, hb0]; norm_num
  · have ha_pos : 0 < vdot x (K *ᵥ x) := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-vdot x (K *ᵥ y) / vdot x (K *ᵥ x))
    have hsimp : vdot x (K *ᵥ x) * (-vdot x (K *ᵥ y) / vdot x (K *ᵥ x)) ^ 2 +
        2 * vdot x (K *ᵥ y) * (-vdot x (K *ᵥ y) / vdot x (K *ᵥ x)) + vdot y (K *ᵥ y) =
        (vdot x (K *ᵥ x) * vdot y (K *ᵥ y) - (vdot x (K *ᵥ y)) ^ 2) / vdot x (K *ᵥ x) := by
      field_simp [ne_of_gt ha_pos]; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- If `K` is symmetric PSD and `⟨K x, x⟩ = 0`, then `K x = 0`. -/
theorem psd_mulVec_eq_zero_of_quad_eq_zero {n : ℕ} {K : Mat n} (hK : IsSymPSD K)
    {x : Fin n → ℝ} (hx : vdot x (K *ᵥ x) = 0) : K *ᵥ x = 0 := by
  have h1 := psd_cauchy_schwarz hK x (K *ᵥ x)
  rw [hx, zero_mul] at h1
  -- Wait: ⟨x, K(Kx)⟩ = ⟨Kx, Kx⟩ by symmetry!
  have hsym : vdot x (K *ᵥ (K *ᵥ x)) = vnormSq (K *ᵥ x) := by
    unfold vnormSq vdot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro l _
    have hlj : K l j = K j l := by
      have := congr_fun (congr_fun hK.symm j) l
      simpa [Matrix.transpose_apply] using this
    rw [hlj]; ring
  rw [hsym] at h1
  have h0 : vnormSq (K *ᵥ x) = 0 := le_antisymm (by nlinarith [vnormSq_nonneg (K *ᵥ x)]) (vnormSq_nonneg _)
  exact (vnormSq_eq_zero_iff _).mp h0

lemma hsInner_eq_sum {n : ℕ} (A B : Mat n) :
    hsInner A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma hsNormSq_nonneg {n : ℕ} (A : Mat n) : 0 ≤ hsNormSq A := by
  unfold hsNormSq
  rw [hsInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma hsNormSq_eq_zero_iff {n : ℕ} (A : Mat n) : hsNormSq A = 0 ↔ A = 0 := by
  unfold hsNormSq
  rw [hsInner_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, A i j' * A i j' = 0 := by
      have hle := Finset.single_le_sum (f := fun i' => ∑ j', A i' j' * A i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ j', A i j' * A i j' := Finset.sum_nonneg fun j' _ => mul_self_nonneg _
      linarith
    have hij : A i j * A i j = 0 := by
      have hle := Finset.single_le_sum (f := fun j' => A i j' * A i j')
        (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
      linarith [mul_self_nonneg (A i j)]
    simpa using mul_self_eq_zero.mp hij
  · rintro rfl; simp

lemma hsInner_symPart_eq {n : ℕ} (E : Mat n) :
    hsInner (symPart E) E = hsNormSq (symPart E) := by
  unfold hsNormSq
  rw [hsInner_eq_sum, hsInner_eq_sum]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, symPart E i j * E i j =
      ∑ i : Fin n, ∑ j : Fin n, symPart E i j * E j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hsym : symPart E j i = symPart E i j := by
      simp [symPart, Matrix.transpose_apply]; ring
    rw [hsym]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, symPart E i j * symPart E i j =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, symPart E i j * E i j) +
        (∑ i, ∑ j, symPart E i j * E j i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp [symPart, Matrix.transpose_apply]; ring
  linarith

lemma hsInner_outerProd {n : ℕ} (A : Mat n) (u v : Fin n → ℝ) :
    hsInner A (outerProd u v) = vdot (A.transpose *ᵥ u) v := by
  rw [hsInner_eq_sum]
  unfold outerProd vdot
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; ring

lemma trace_symPart {n : ℕ} (E : Mat n) : (symPart E).trace = E.trace := by
  simp [symPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose]; ring

lemma trace_poleOperator {n m : ℕ} (μ : SphereLaw n m) (K : Fin m → Mat n) :
    (poleOperator μ K).trace = (n : ℝ) * ∑ k : Fin m, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) := by
  unfold poleOperator
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1

/-! ### Part 2: Theorem `quadpole` — Trace Comparison & Determinant Minimum -/

/-- **Theorem `quadpole` (Trace Comparison, eq. (4))**:
Given a discrete sphere law `μ`, symmetric PSD operators `K_k`, `E = poleOperator μ K`,
and `D = symPart E`: if `n ∑ w_k ⟨K_k (D s_k), D s_k⟩ ≤ L ‖D‖_HS²` with `L ≥ 0`, then
`‖D‖_HS² ≤ L tr(D)`. Moreover, `D = 0` implies `E = 0`. -/
theorem quadpole_trace_bound {n m : ℕ} (μ : SphereLaw n m) (K : Fin m → Mat n)
    (hK : ∀ k, IsSymPSD (K k)) {L : ℝ} (hL : 0 ≤ L)
    (hquad : (n : ℝ) * ∑ k : Fin m, μ.w k * vdot (symPart (poleOperator μ K) *ᵥ μ.s k)
        (K k *ᵥ (symPart (poleOperator μ K) *ᵥ μ.s k)) ≤
      L * hsNormSq (symPart (poleOperator μ K))) :
    hsNormSq (symPart (poleOperator μ K)) ≤ L * (symPart (poleOperator μ K)).trace := by
  set E := poleOperator μ K
  set D := symPart E
  have hDsym : D.transpose = D := by
    ext i j; simp [D, symPart, Matrix.transpose_apply]; ring
  have hDE : hsNormSq D = (n : ℝ) * ∑ k : Fin m, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k) := by
    rw [← hsInner_symPart_eq E]
    change hsInner D (poleOperator μ K) = _
    unfold poleOperator hsInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have h1 := hsInner_outerProd D (μ.s k) (K k *ᵥ μ.s k)
    rw [hDsym] at h1
    exact h1
  have htr : D.trace = (n : ℝ) * ∑ k : Fin m, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) := by
    rw [trace_symPart, trace_poleOperator]
  -- Apply Cauchy--Schwarz across k and each PSD form K_k:
  have hcs : (∑ k : Fin m, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)) ^ 2 ≤
      (∑ k : Fin m, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
      (∑ k : Fin m, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) := by
    let a : Fin m → ℝ := fun k => Real.sqrt (μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k))
    let b : Fin m → ℝ := fun k => Real.sqrt (μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k)))
    have hab : |∑ k : Fin m, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)| ≤
        ∑ k : Fin m, a k * b k := by
      calc |∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)|
          ≤ ∑ k, |μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, a k * b k := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul, abs_of_nonneg (μ.w_nonneg k)]
            have h1 := psd_cauchy_schwarz (hK k) (D *ᵥ μ.s k) (μ.s k)
            have h2 : |vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)| ≤
                Real.sqrt (vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k)) * vdot (μ.s k) (K k *ᵥ μ.s k)) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
            have h3 : μ.w k * |vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)| ≤
                Real.sqrt (μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
                Real.sqrt (μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) := by
              have hnn1 : 0 ≤ vdot (μ.s k) (K k *ᵥ μ.s k) := (hK k).psd _
              have hnn2 : 0 ≤ vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k)) := (hK k).psd _
              have hw := μ.w_nonneg k
              rw [← Real.sqrt_mul (mul_nonneg hw hnn1)]
              have heq : μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) *
                  (μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) =
                  (μ.w k) ^ 2 * (vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k)) *
                    vdot (μ.s k) (K k *ᵥ μ.s k)) := by ring
              rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]
              exact mul_le_mul_of_nonneg_left h2 hw
            exact h3
    have hsq1 : (∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)) ^ 2 ≤ (∑ k, a k * b k) ^ 2 := by
      have hnn : 0 ≤ ∑ k, a k * b k := Finset.sum_nonneg fun k _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact hab)
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have ha_sq : ∑ k, a k ^ 2 = ∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) := by
      apply Finset.sum_congr rfl; intro k _
      exact Real.sq_sqrt (mul_nonneg (μ.w_nonneg k) ((hK k).psd _))
    have hb_sq : ∑ k, b k ^ 2 = ∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k)) := by
      apply Finset.sum_congr rfl; intro k _
      exact Real.sq_sqrt (mul_nonneg (μ.w_nonneg k) ((hK k).psd _))
    rw [ha_sq, hb_sq] at hcs2
    exact le_trans hsq1 hcs2
  have hsq_D : (hsNormSq D) ^ 2 ≤ D.trace * (L * hsNormSq D) := by
    have hnn_tr : 0 ≤ (n : ℝ) * ∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) :=
      mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun k _ => mul_nonneg (μ.w_nonneg k) ((hK k).psd _))
    calc (hsNormSq D) ^ 2
        = ((n : ℝ) * ∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)) ^ 2 := by rw [hDE]
      _ = ((n : ℝ) * ∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
          ((n : ℝ) * ∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) -
          (n : ℝ) ^ 2 * ((∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
            (∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) -
            (∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)) ^ 2) := by ring
      _ ≤ ((n : ℝ) * ∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
          ((n : ℝ) * ∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) := by
            have : 0 ≤ (n : ℝ) ^ 2 * ((∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) *
              (∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ (D *ᵥ μ.s k))) -
              (∑ k, μ.w k * vdot (D *ᵥ μ.s k) (K k *ᵥ μ.s k)) ^ 2) :=
              mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs)
            linarith
      _ ≤ ((n : ℝ) * ∑ k, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k)) * (L * hsNormSq D) :=
            mul_le_mul_of_nonneg_left hquad hnn_tr
      _ = D.trace * (L * hsNormSq D) := by rw [htr]
  by_cases hD0 : hsNormSq D = 0
  · rw [hD0]
    have htr_nn : 0 ≤ D.trace := by
      rw [htr]
      exact mul_nonneg (Nat.cast_nonneg n)
        (Finset.sum_nonneg fun k _ => mul_nonneg (μ.w_nonneg k) ((hK k).psd _))
    exact mul_nonneg hL htr_nn
  · have hDpos : 0 < hsNormSq D := lt_of_le_of_ne (hsNormSq_nonneg D) (Ne.symm hD0)
    nlinarith

/-- Equality case in Theorem `quadpole`: if `n ≥ 1` and `symPart (poleOperator μ K) = 0`,
then `poleOperator μ K = 0`. -/
theorem quadpole_eq_zero_of_symPart_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    (μ : SphereLaw n m) (K : Fin m → Mat n) (hK : ∀ k, IsSymPSD (K k))
    (hD0 : symPart (poleOperator μ K) = 0) : poleOperator μ K = 0 := by
  have htr0 : (poleOperator μ K).trace = 0 := by
    rw [← trace_symPart, hD0, Matrix.trace_zero]
  rw [trace_poleOperator] at htr0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum0 : ∑ k : Fin m, μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) = 0 :=
    (mul_eq_zero.mp htr0).resolve_left (ne_of_gt hn_pos)
  unfold poleOperator
  have hterms : ∀ k : Fin m, μ.w k • outerProd (μ.s k) (K k *ᵥ μ.s k) = 0 := by
    intro k
    have hk0 : μ.w k * vdot (μ.s k) (K k *ᵥ μ.s k) = 0 := by
      have hle := Finset.single_le_sum (f := fun j => μ.w j * vdot (μ.s j) (K j *ᵥ μ.s j))
        (fun j _ => mul_nonneg (μ.w_nonneg j) ((hK j).psd _)) (Finset.mem_univ k)
      have hnn := mul_nonneg (μ.w_nonneg k) ((hK k).psd (μ.s k))
      linarith
    rcases mul_eq_zero.mp hk0 with hw0 | hq0
    · rw [hw0, zero_smul]
    · have hKv : K k *ᵥ μ.s k = 0 := psd_mulVec_eq_zero_of_quad_eq_zero (hK k) hq0
      rw [hKv]
      ext i j; simp [outerProd]
  simp [hterms]

/-- **Theorem `quadpole` (Eigenvalue Determinant Minimum)**:
Let `n ≥ 3` and `a > n / √(n - 1)`. Then for every `q : Fin n → ℝ` with `∑ q_i² ≤ n`,
every `a - q_i > 0` and `∏ i, (a - q_i) ≥ (a - 1)^n`, with equality iff `∀ i, q i = 1`. -/
theorem quadpole_sphere_prod_ge {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (ha : (n : ℝ) / Real.sqrt ((n : ℝ) - 1) < a) :
    ∀ q : Fin n → ℝ, (∑ i, (q i) ^ 2 ≤ (n : ℝ)) →
      (∀ i, 0 < a - q i) ∧
      ((a - 1) ^ n ≤ ∏ i, (a - q i)) ∧
      ((∏ i, (a - q i) = (a - 1) ^ n) → ∀ i, q i = 1) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_gt : Real.sqrt (n : ℝ) < (n : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hnm1_pos)]
    rw [← Real.sqrt_mul (le_of_lt hn_pos)]
    rw [Real.sqrt_lt' hn_pos]
    nlinarith
  have ha_gt_sqrtn : Real.sqrt (n : ℝ) < a := lt_trans hsqrt_gt ha
  have ha_gt_one : 1 < a := by
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  -- Step 1: every point in the closed ball S = {q | ∑ q_i² ≤ n} satisfies 0 < a - q_i
  have hpos_ball : ∀ q : Fin n → ℝ, (∑ i, (q i) ^ 2 ≤ (n : ℝ)) → ∀ i, 0 < a - q i := by
    intro q hq i
    have hqi : (q i) ^ 2 ≤ (n : ℝ) :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)) hq
    have hle : q i ≤ Real.sqrt (n : ℝ) := by
      have := Real.sqrt_le_sqrt hqi
      rw [Real.sqrt_sq_eq_abs] at this
      exact le_trans (le_abs_self _) this
    linarith
  -- Step 2: compact ball S attains minimum of f(q) = ∏ i, (a - q i)
  let S : Set (Fin n → ℝ) := {q | ∑ i, (q i) ^ 2 ≤ (n : ℝ)}
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
    have hbounded : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt (n : ℝ), fun q hq => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      have hqi : (q i) ^ 2 ≤ (n : ℝ) :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)) hq
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hqi
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  let f : (Fin n → ℝ) → ℝ := fun q => ∏ i, (a - q i)
  have hf_cont : Continuous f := by fun_prop
  have h1_mem : (fun _ : Fin n => (1 : ℝ)) ∈ S := by
    change ∑ _ : Fin n, (1 : ℝ) ^ 2 ≤ (n : ℝ); simp
  obtain ⟨q0, hq0_mem, hq0_min⟩ := hS_compact.exists_isMinOn ⟨_, h1_mem⟩ hf_cont.continuousOn
  -- Show any minimizer q_star ∈ S must be identically 1!
  have hmin_eq_one : ∀ qstar ∈ S, (∀ q ∈ S, f qstar ≤ f q) → ∀ i, qstar i = 1 := by
    intro qstar hqstar_mem hqstar_min
    -- (a) Every coordinate qstar i ≥ 0 (flipping a negative coordinate strictly decreases f)
    have hnn : ∀ i, 0 ≤ qstar i := by
      intro i
      by_contra hneg
      push Not at hneg
      let q' := Function.update qstar i (-qstar i)
      have hq'_mem : q' ∈ S := by
        change ∑ j, (q' j) ^ 2 ≤ (n : ℝ)
        have : ∑ j, (q' j) ^ 2 = ∑ j, (qstar j) ^ 2 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : j = i
          · subst hj; simp [q']
          · simp [q', hj]
        rw [this]; exact hqstar_mem
      have hlt : f q' < f qstar := by
        dsimp [f]
        have hpos_other : 0 < ∏ j ∈ Finset.univ.erase i, (a - qstar j) :=
          Finset.prod_pos fun j _ => hpos_ball qstar hqstar_mem j
        have h1 : ∏ j, (a - q' j) = (a - (-qstar i)) * ∏ j ∈ Finset.univ.erase i, (a - qstar j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp [q']
          · apply Finset.prod_congr rfl; intro j hj
            simp [q', Finset.ne_of_mem_erase hj]
        have h2 : ∏ j, (a - qstar j) = (a - qstar i) * ∏ j ∈ Finset.univ.erase i, (a - qstar j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [h1, h2]
        nlinarith
      linarith [hqstar_min q' hq'_mem]
    -- (b) Norm is saturated: ∑ (qstar i)² = n
    have hsat : ∑ i, (qstar i) ^ 2 = (n : ℝ) := by
      by_contra hne
      have hlt : ∑ i, (qstar i) ^ 2 < (n : ℝ) := lt_of_le_of_ne hqstar_mem hne
      let i0 : Fin n := ⟨0, by omega⟩
      let δ := Real.sqrt ((n : ℝ) - ∑ j ∈ Finset.univ.erase i0, (qstar j) ^ 2)
      have hδ_gt : qstar i0 < δ := by
        dsimp [δ]
        rw [Real.lt_sqrt (hnn i0)]
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => (qstar j) ^ 2) (Finset.mem_univ i0)
        linarith
      let q' := Function.update qstar i0 δ
      have hq'_mem : q' ∈ S := by
        change ∑ j, (q' j) ^ 2 ≤ (n : ℝ)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : ∑ j ∈ Finset.univ.erase i0, (q' j) ^ 2 =
            ∑ j ∈ Finset.univ.erase i0, (qstar j) ^ 2 := by
          apply Finset.sum_congr rfl; intro j hj; simp [q', Finset.ne_of_mem_erase hj]
        rw [hrest]
        have hqi0 : q' i0 = δ := Function.update_self i0 δ qstar
        rw [hqi0]
        have hnn_sub : 0 ≤ (n : ℝ) - ∑ j ∈ Finset.univ.erase i0, (qstar j) ^ 2 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun j => (qstar j) ^ 2) (Finset.mem_univ i0)
          nlinarith [sq_nonneg (qstar i0)]
        rw [Real.sq_sqrt hnn_sub]; linarith
      have hflt : f q' < f qstar := by
        dsimp [f]
        have hpos_other : 0 < ∏ j ∈ Finset.univ.erase i0, (a - qstar j) :=
          Finset.prod_pos fun j _ => hpos_ball qstar hqstar_mem j
        have h1 : ∏ j, (a - q' j) = (a - δ) * ∏ j ∈ Finset.univ.erase i0, (a - qstar j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
          have hqi0 : q' i0 = δ := Function.update_self i0 δ qstar
          have hrest' : ∏ j ∈ Finset.univ.erase i0, (a - q' j) =
              ∏ j ∈ Finset.univ.erase i0, (a - qstar j) :=
            Finset.prod_congr rfl fun j hj => by simp [q', Finset.ne_of_mem_erase hj]
          rw [hqi0, hrest']
        have h2 : ∏ j, (a - qstar j) = (a - qstar i0) * ∏ j ∈ Finset.univ.erase i0, (a - qstar j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
        rw [h1, h2]; nlinarith
      linarith [hqstar_min q' hq'_mem]
    -- (c) Stationarity under 2D coordinate rotations: for all i ≠ j, (qstar i - qstar j) * (a - (qstar i + qstar j)) = 0
    have hrot : ∀ i j : Fin n, i ≠ j → (qstar i - qstar j) * (a - (qstar i + qstar j)) = 0 := by
      intro i j hij
      let g : ℝ → ℝ := fun θ =>
        (a - (qstar i * Real.cos θ + qstar j * Real.sin θ)) *
        (a - (-qstar i * Real.sin θ + qstar j * Real.cos θ))
      have hg_min : IsMinOn g Set.univ 0 := by
        intro θ _
        let qθ : Fin n → ℝ := fun k =>
          if k = i then qstar i * Real.cos θ + qstar j * Real.sin θ
          else if k = j then -qstar i * Real.sin θ + qstar j * Real.cos θ
          else qstar k
        have hqθ_mem : qθ ∈ S := by
          change ∑ k, (qθ k) ^ 2 ≤ (n : ℝ)
          have hsum_eq : ∑ k, (qθ k) ^ 2 = ∑ k, (qstar k) ^ 2 := by
            have h1 := Finset.add_sum_erase Finset.univ (fun k => (qθ k) ^ 2) (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (qθ k) ^ 2)
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            have h3 := Finset.add_sum_erase Finset.univ (fun k => (qstar k) ^ 2) (Finset.mem_univ i)
            have h4 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (qstar k) ^ 2)
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (qθ k) ^ 2 =
                ∑ k ∈ (Finset.univ.erase i).erase j, (qstar k) ^ 2 := by
              apply Finset.sum_congr rfl; intro k hk
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [qθ, hki, hkj]
            have htrig : (qθ i) ^ 2 + (qθ j) ^ 2 = (qstar i) ^ 2 + (qstar j) ^ 2 := by
              have hqi : qθ i = qstar i * Real.cos θ + qstar j * Real.sin θ := by simp [qθ]
              have hqj : qθ j = -qstar i * Real.sin θ + qstar j * Real.cos θ := by simp [qθ, hij.symm]
              rw [hqi, hqj]
              have hc := Real.sin_sq_add_cos_sq θ
              nlinarith
            linarith
          rw [hsum_eq]; exact hqstar_mem
        have hpos_rest : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, (a - qstar k) :=
          Finset.prod_pos fun k _ => hpos_ball qstar hqstar_mem k
        have hfqθ : f qθ = g θ * ∏ k ∈ (Finset.univ.erase i).erase j, (a - qstar k) := by
          dsimp [f, g]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          rw [← mul_assoc]
          congr 1
          · congr 1
            · simp [qθ]
            · simp [qθ, hij.symm]
          · apply Finset.prod_congr rfl; intro k hk
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [qθ, hki, hkj]
        have hfq0 : f qstar = g 0 * ∏ k ∈ (Finset.univ.erase i).erase j, (a - qstar k) := by
          dsimp [f, g]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          rw [← mul_assoc]
          simp
        have hle := hqstar_min qθ hqθ_mem
        rw [hfq0, hfqθ] at hle
        exact le_of_mul_le_mul_right hle hpos_rest
      have hderiv : HasDerivAt g ((qstar i - qstar j) * (a - (qstar i + qstar j))) 0 := by
        have h1 : HasDerivAt (fun θ => a - (qstar i * Real.cos θ + qstar j * Real.sin θ))
            (-qstar j) 0 := by
          have := (hasDerivAt_const 0 a).sub
            (((Real.hasDerivAt_cos 0).const_mul (qstar i)).add
              ((Real.hasDerivAt_sin 0).const_mul (qstar j)))
          convert this using 1; simp
        have h2 : HasDerivAt (fun θ => a - (-qstar i * Real.sin θ + qstar j * Real.cos θ))
            (qstar i) 0 := by
          have := (hasDerivAt_const 0 a).sub
            (((Real.hasDerivAt_sin 0).const_mul (-qstar i)).add
              ((Real.hasDerivAt_cos 0).const_mul (qstar j)))
          convert this using 1; simp
        have h3 := h1.mul h2
        convert h3 using 1; simp; ring
      exact (hg_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hderiv
    -- (d) Show all coordinates of qstar are equal (else two distinct values b, c with b + c = a contradict a > n / √(n-1))
    have hall_eq : ∀ i j : Fin n, qstar i = qstar j := by
      by_contra hne
      push Not at hne
      rcases hne with ⟨i0, j0, hij0⟩
      have hij_ne : i0 ≠ j0 := fun h => hij0 (by rw [h])
      have hsum_ab : qstar i0 + qstar j0 = a := by
        have h := hrot i0 j0 hij_ne
        rcases mul_eq_zero.mp h with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hij0
        · linarith
      set b := qstar i0
      set c := qstar j0
      have htwo : ∀ k : Fin n, qstar k = b ∨ qstar k = c := by
        intro k
        by_cases hkb : qstar k = b
        · left; exact hkb
        · right
          have hki : k ≠ i0 := fun h => hkb (by rw [h])
          have h := hrot k i0 hki
          rcases mul_eq_zero.mp h with h1 | h2
          · exact absurd (sub_eq_zero.mp h1) hkb
          · linarith
      let B : Finset (Fin n) := Finset.univ.filter fun k => qstar k = b
      let m := B.card
      have hm_ge1 : 1 ≤ m := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hm_le : m ≤ n - 1 := by
        have hj_not : j0 ∉ B := by simp [B, b, c, Ne.symm hij0]
        have hlt : B.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq => hj_not (heq ▸ Finset.mem_univ j0)⟩)
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      have hsum_split : (m : ℝ) * b ^ 2 + ((n - m : ℕ) : ℝ) * c ^ 2 = (n : ℝ) := by
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => qstar k = b) (fun k => (qstar k) ^ 2)).symm
        rw [hsat] at hpart
        have hB : ∑ k ∈ B, (qstar k) ^ 2 = (m : ℝ) * b ^ 2 := by
          have : ∑ k ∈ B, (qstar k) ^ 2 = ∑ _ ∈ B, b ^ 2 :=
            Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        have hBc_card : (Finset.univ.filter fun k => ¬qstar k = b).card = n - m := by
          have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun k => qstar k = b) (f := fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
          change m + (Finset.univ.filter fun k => ¬qstar k = b).card = n at h
          omega
        have hBc : ∑ k ∈ Finset.univ.filter (fun k => ¬qstar k = b), (qstar k) ^ 2 =
            ((n - m : ℕ) : ℝ) * c ^ 2 := by
          have : ∑ k ∈ Finset.univ.filter (fun k => ¬qstar k = b), (qstar k) ^ 2 =
              ∑ _ ∈ Finset.univ.filter (fun k => ¬qstar k = b), c ^ 2 :=
            Finset.sum_congr rfl fun k hk => by
              rcases htwo k with h1 | h2
              · exact absurd h1 (Finset.mem_filter.mp hk).2
              · rw [h2]
          rw [this, Finset.sum_const, hBc_card, nsmul_eq_mul]
        linarith
      -- Cauchy-Schwarz: (b + c)² ≤ (m b² + (n-m) c²) (1/m + 1/(n-m)) = n² / (m(n-m)) ≤ n² / (n-1)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
      have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by
        have : 1 ≤ n - m := by omega
        exact_mod_cast this
      have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcs : (b + c) ^ 2 ≤ ((m : ℝ) * b ^ 2 + ((n - m : ℕ) : ℝ) * c ^ 2) *
          (1 / (m : ℝ) + 1 / ((n - m : ℕ) : ℝ)) := by
        have hsq : 0 ≤ (b * Real.sqrt (m : ℝ) / Real.sqrt ((n - m : ℕ) : ℝ) -
            c * Real.sqrt ((n - m : ℕ) : ℝ) / Real.sqrt (m : ℝ)) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        have h2 : (Real.sqrt ((n - m : ℕ) : ℝ)) ^ 2 = ((n - m : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hnm_pos)
        have hden1 : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
        have hden2 : Real.sqrt ((n - m : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnm_pos)
        have hexp : ((m : ℝ) * b ^ 2 + ((n - m : ℕ) : ℝ) * c ^ 2) *
            (1 / (m : ℝ) + 1 / ((n - m : ℕ) : ℝ)) - (b + c) ^ 2 =
            (b * Real.sqrt (m : ℝ) / Real.sqrt ((n - m : ℕ) : ℝ) -
              c * Real.sqrt ((n - m : ℕ) : ℝ) / Real.sqrt (m : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hnm_pos, hden1, hden2]
          rw [h1, h2]; ring
        linarith
      rw [hsum_ab, hsum_split] at hcs
      have hprod_ge : (n : ℝ) - 1 ≤ (m : ℝ) * ((n - m : ℕ) : ℝ) := by
        rw [hnm_cast]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
        have hm2 : (m : ℝ) ≤ (n : ℝ) - 1 := by
          have : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        nlinarith
      have hfrac : (n : ℝ) * (1 / (m : ℝ) + 1 / ((n - m : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 / ((n : ℝ) - 1) := by
        have heq : (n : ℝ) * (1 / (m : ℝ) + 1 / ((n - m : ℕ) : ℝ)) =
            (n : ℝ) ^ 2 / ((m : ℝ) * ((n - m : ℕ) : ℝ)) := by
          rw [hnm_cast]; field_simp [ne_of_gt hm_pos, show (n : ℝ) - (m : ℝ) ≠ 0 by linarith]
          ring
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hnm1_pos hprod_ge
      have ha_sq : a ^ 2 ≤ (n : ℝ) ^ 2 / ((n : ℝ) - 1) := le_trans hcs hfrac
      have ha_gt_sq : (n : ℝ) ^ 2 / ((n : ℝ) - 1) < a ^ 2 := by
        have h1 : ((n : ℝ) / Real.sqrt ((n : ℝ) - 1)) ^ 2 < a ^ 2 := by
          nlinarith [div_nonneg (le_of_lt hn_pos) (Real.sqrt_nonneg ((n : ℝ) - 1))]
        rw [div_pow, Real.sq_sqrt (le_of_lt hnm1_pos)] at h1
        exact h1
      linarith
    -- (e) Since all coordinates are equal, nonnegative, and sum of squares is n, every qstar i = 1
    intro i
    have hconst : ∑ _ : Fin n, (qstar i) ^ 2 = (n : ℝ) := by
      rw [← hsat]; apply Finset.sum_congr rfl; intro j _; rw [hall_eq j i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
    have hsq1 : (qstar i) ^ 2 = 1 := by nlinarith
    have := hnn i
    nlinarith
  -- Step 3: conclude for every q ∈ S!
  have hq0_one : ∀ i, q0 i = 1 := hmin_eq_one q0 hq0_mem hq0_min
  have hf_q0 : f q0 = (a - 1) ^ n := by
    dsimp [f]
    have : ∏ i : Fin n, (a - q0 i) = ∏ _ : Fin n, (a - 1) :=
      Finset.prod_congr rfl fun i _ => by rw [hq0_one i]
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro q hq
  refine ⟨hpos_ball q hq, ?_, ?_⟩
  · have hle : f q0 ≤ f q := hq0_min hq
    dsimp [f] at hle hf_q0
    linarith
  · intro heq
    apply hmin_eq_one q hq
    intro q' hq'
    have hle : f q0 ≤ f q' := hq0_min hq'
    dsimp [f] at hle hf_q0 ⊢
    linarith

/-- **Theorem `quadpole` (Eigenvalue Determinant Corollary)**:
If `n ≥ 3`, `0 < L < L_*(n)`, and real eigenvalues `λ_i` satisfy `∑ λ_i² ≤ L ∑ λ_i`,
then every `1 + λ_i > 0` and `∏ (1 + λ_i) ≥ 1`, with equality iff every `λ_i = 0`. -/
theorem quadpole_eigenvalue_det_ge_one {n : ℕ} (hn : 3 ≤ n) {L : ℝ}
    (hLpos : 0 < L) (hLlt : L < Lstar n) (lam : Fin n → ℝ)
    (hbound : ∑ i, (lam i) ^ 2 ≤ L * ∑ i, lam i) :
    (∀ i, 0 < 1 + lam i) ∧
    (1 ≤ ∏ i, (1 + lam i)) ∧
    ((∏ i, (1 + lam i) = 1) → ∀ i, lam i = 0) := by
  set a : ℝ := 1 + 2 / L
  set q : Fin n → ℝ := fun i => 1 - (2 / L) * lam i
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
    have hlt : Real.sqrt ((n : ℝ) - 1) < (n : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    linarith
  have ha_gt : (n : ℝ) / Real.sqrt ((n : ℝ) - 1) < a := by
    unfold Lstar at hLlt
    have h2 : 2 / L > ((n : ℝ) - Real.sqrt ((n : ℝ) - 1)) / Real.sqrt ((n : ℝ) - 1) := by
      have hspos := Real.sqrt_pos.mpr hnm1_pos
      rw [gt_iff_lt, div_lt_div_iff₀ hspos hLpos]
      rw [lt_div_iff₀ hden_pos] at hLlt
      linarith
    dsimp [a]
    have hsplit : ((n : ℝ) - Real.sqrt ((n : ℝ) - 1)) / Real.sqrt ((n : ℝ) - 1) =
        (n : ℝ) / Real.sqrt ((n : ℝ) - 1) - 1 := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hnm1_pos)]
    linarith
  have hq_sphere : ∑ i, (q i) ^ 2 ≤ (n : ℝ) := by
    have hexp : ∑ i, (q i) ^ 2 = (n : ℝ) + (4 / L ^ 2) * (∑ i, (lam i) ^ 2 - L * ∑ i, lam i) := by
      have h1 : ∀ i, (q i) ^ 2 = 1 + (4 / L ^ 2) * ((lam i) ^ 2 - L * lam i) := fun i => by
        dsimp [q]; field_simp [ne_of_gt hLpos]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]
    have : (4 / L ^ 2) * (∑ i, (lam i) ^ 2 - L * ∑ i, lam i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hbound)
    linarith
  obtain ⟨hpos, hprod, heq_one⟩ := quadpole_sphere_prod_ge hn ha_gt q hq_sphere
  have hfactor : ∀ i, 1 + lam i = (L / 2) * (a - q i) := fun i => by
    dsimp [a, q]; field_simp [ne_of_gt hLpos]; ring
  have hprod_eq : ∏ i, (1 + lam i) = (L / 2) ^ n * ∏ i, (a - q i) := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha1 : (L / 2) * (a - 1) = 1 := by
    dsimp [a]; field_simp [ne_of_gt hLpos]; ring
  have hpow1 : (L / 2) ^ n * (a - 1) ^ n = 1 := by
    rw [← mul_pow, ha1, one_pow]
  refine ⟨fun i => by rw [hfactor i]; exact mul_pos (by linarith) (hpos i), ?_, ?_⟩
  · rw [hprod_eq, ← hpow1]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  · intro h1
    rw [hprod_eq] at h1
    have hq_prod : ∏ i, (a - q i) = (a - 1) ^ n := by
      have hpos_pow : (0 : ℝ) < (L / 2) ^ n := by positivity
      nlinarith
    intro i
    have hqi := heq_one hq_prod i
    dsimp [q] at hqi
    have : (2 / L) * lam i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-! ### Part 3: Theorem `dualpole` — Pointwise Bound, Trace Test, and Padding -/

/-- `d_Q(s) ≥ 0` for any matrix `Q` and unit vector `s` (`∑ s_i² = 1`). -/
theorem dQ_nonneg {n : ℕ} (Q : Mat n) {s : Fin n → ℝ} (hs : vnormSq s = 1) :
    0 ≤ dQ Q s := by
  unfold dQ
  have hcs := vdot_sq_le s (Q *ᵥ s)
  rw [hs, one_mul] at hcs
  have h1 : vdot s (Q *ᵥ s) ≤ Real.sqrt (vnormSq (Q *ᵥ s)) := by
    have := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs] at this
    exact le_trans (le_abs_self _) this
  have hv : vnormSq (Q *ᵥ s) = ∑ i, ((Q *ᵥ s) i) ^ 2 := by
    unfold vnormSq vdot; apply Finset.sum_congr rfl; intro i _; ring
  rw [← hv]
  exact sub_nonneg.mpr h1

/-- Elementary scalar inequality from Theorem `dualpole` (Pointwise bound):
for `0 ≤ b ≤ t ≤ a` with `a > 0`, `√((a + b) t - a b) - t ≤ (1/2) (√a - √b)²`. -/
theorem dualpole_scalar_pointwise {a b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (hta : t ≤ a) :
    Real.sqrt ((a + b) * t - a * b) - t ≤ (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have ha : 0 ≤ a := le_trans hb (le_trans hbt hta)
  have hnn : 0 ≤ (a + b) * t - a * b := by nlinarith
  have hrhs_nn : 0 ≤ t + (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
    have : 0 ≤ t := le_trans hb hbt
    positivity
  rw [sub_le_iff_le_add']
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  set δ := (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2
  have hδ_eq : 2 * δ = a + b - 2 * Real.sqrt (a * b) := by
    dsimp [δ]
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc (2 : ℝ), ← Real.sqrt_mul ha]
    ring
  -- Check: (t + δ)² - ((a + b) t - ab) = (t - (a+b)/2 + δ)² + ... ≥ 0!
  -- Actually: (a + b) t - ab ≤ (t + δ)² ⇔ t² + (2δ - (a+b)) t + δ² + ab ≥ 0
  -- Here 2δ - (a+b) = -2 √(ab), so LHS = (t - √(ab))² + δ² ≥ 0!!
  have hid : (t + δ) ^ 2 - ((a + b) * t - a * b) = (t - Real.sqrt (a * b)) ^ 2 + δ ^ 2 := by
    have hsq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
    nlinarith [hδ_eq, hsq]
  nlinarith [sq_nonneg (t - Real.sqrt (a * b)), sq_nonneg δ]

/-- AM-GM spectral lower bound from Theorem `dualpole`:
for `n ≥ 2` and `lam : Fin n → ℝ` with `0 ≤ lam i`, `b ≤ lam i ≤ a`, and indices `i_a, i_b`
attaining `a = lam i_a`, `b = lam i_b` (with `i_a ≠ i_b`),
`(√a - √b)² ≤ ∑ i, lam i - n * (∏ i, lam i)^(1/n)`. -/
theorem dualpole_amgm_gap {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ)
    (hnn : ∀ i, 0 ≤ lam i) {ia ib : Fin n} (hab_ne : ia ≠ ib) :
    (Real.sqrt (lam ia) - Real.sqrt (lam ib)) ^ 2 ≤
      (∑ i, lam i) - (n : ℝ) * (∏ i, lam i) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Replace lam ia and lam ib by √(lam ia * lam ib) and apply AM-GM!
  let μ : Fin n → ℝ := fun i =>
    if i = ia ∨ i = ib then Real.sqrt (lam ia * lam ib) else lam i
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i => by
    dsimp [μ]; split_ifs
    · exact Real.sqrt_nonneg _
    · exact hnn i
  have hprod_eq : ∏ i, μ i = ∏ i, lam i := by
    have h1 := Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ ia)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase ia) μ
      (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ ib⟩)
    have h3 := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ ia)
    have h4 := Finset.mul_prod_erase (Finset.univ.erase ia) lam
      (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ ib⟩)
    have hrest : ∏ i ∈ (Finset.univ.erase ia).erase ib, μ i =
        ∏ i ∈ (Finset.univ.erase ia).erase ib, lam i := by
      apply Finset.prod_congr rfl; intro i hi
      have hib : i ≠ ib := Finset.ne_of_mem_erase hi
      have hia : i ≠ ia := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [μ, hia, hib]
    have hpair : μ ia * μ ib = lam ia * lam ib := by
      simp [μ, Real.mul_self_sqrt (mul_nonneg (hnn ia) (hnn ib))]
    rw [← h1, ← h2, ← h3, ← h4, hrest, ← mul_assoc, ← mul_assoc, hpair]
  have hsum_diff : (∑ i, lam i) - (∑ i, μ i) = (Real.sqrt (lam ia) - Real.sqrt (lam ib)) ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ ia)
    have h2 := Finset.add_sum_erase (Finset.univ.erase ia) lam
      (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ ib⟩)
    have h3 := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ ia)
    have h4 := Finset.add_sum_erase (Finset.univ.erase ia) μ
      (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ ib⟩)
    have hrest : ∑ i ∈ (Finset.univ.erase ia).erase ib, μ i =
        ∑ i ∈ (Finset.univ.erase ia).erase ib, lam i := by
      apply Finset.sum_congr rfl; intro i hi
      have hib : i ≠ ib := Finset.ne_of_mem_erase hi
      have hia : i ≠ ia := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [μ, hia, hib]
    have hμia : μ ia = Real.sqrt (lam ia * lam ib) := by simp [μ]
    have hμib : μ ib = Real.sqrt (lam ia * lam ib) := by simp [μ]
    have hsq : (Real.sqrt (lam ia) - Real.sqrt (lam ib)) ^ 2 =
        lam ia + lam ib - 2 * Real.sqrt (lam ia * lam ib) := by
      rw [sub_sq, Real.sq_sqrt (hnn ia), Real.sq_sqrt (hnn ib), mul_assoc (2 : ℝ), ← Real.sqrt_mul (hnn ia)]
      ring
    linarith
  -- Weighted AM-GM on μ with equal weights 1/n:
  have hamgm : (∏ i : Fin n, μ i ^ ((1 : ℝ) / (n : ℝ))) ≤ ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * μ i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (n : ℝ)) μ
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hn_pos])
      (fun i _ => hμ_nn i)
  have hprod_rpow : (∏ i : Fin n, μ i ^ ((1 : ℝ) / (n : ℝ))) = (∏ i, μ i) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hgen : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, μ i ^ ((1 : ℝ) / (n : ℝ))) = (∏ i ∈ s, μ i) ^ ((1 : ℝ) / (n : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hμ_nn x) (Finset.prod_nonneg fun i _ => hμ_nn i)]
    exact hgen Finset.univ
  rw [hprod_rpow, hprod_eq, ← Finset.mul_sum] at hamgm
  have hmul : (n : ℝ) * (∏ i, lam i) ^ ((1 : ℝ) / (n : ℝ)) ≤ ∑ i, μ i := by
    have := mul_le_mul_of_nonneg_left hamgm (le_of_lt hn_pos)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hn_pos), one_mul] at this
  linarith

/-- **Theorem `dualpole` (Pointwise Bound in Eigenbasis)**:
For diagonal PSD `Q = diag(lam)` in dimension `n ≥ 2` and any unit vector `s`,
`0 ≤ d_Q(s) ≤ (n / 2) h_Q`. -/
theorem dualpole_pointwise_diag {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ)
    (hnn : ∀ i, 0 ≤ lam i) (s : Fin n → ℝ) (hs : vnormSq s = 1) :
    0 ≤ dQ (Matrix.diagonal lam) s ∧
      dQ (Matrix.diagonal lam) s ≤ ((n : ℝ) / 2) * hQ (Matrix.diagonal lam) := by
  refine ⟨dQ_nonneg _ hs, ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨ia, _, hia_max⟩ := Finset.exists_max_image Finset.univ lam hne
  obtain ⟨ib, _, hib_min⟩ := Finset.exists_min_image Finset.univ lam hne
  set a := lam ia
  set b := lam ib
  have hba : b ≤ a := hia_max ib (Finset.mem_univ _)
  have hdiag_mul : ∀ i, (Matrix.diagonal lam *ᵥ s) i = lam i * s i := fun i => by
    simp [Matrix.mulVec_diagonal]
  set t := ∑ i, lam i * (s i) ^ 2
  have ht_eq : ∑ i, s i * (Matrix.diagonal lam *ᵥ s) i = t := by
    apply Finset.sum_congr rfl; intro i _; rw [hdiag_mul i]; ring
  have hbt : b ≤ t := by
    have : ∑ i, b * (s i) ^ 2 ≤ ∑ i, lam i * (s i) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hib_min i (Finset.mem_univ _)) (sq_nonneg _)
    rw [← Finset.mul_sum] at this
    have hs' : ∑ i, (s i) ^ 2 = 1 := by
      simpa [vnormSq, vdot, sq] using hs
    rw [hs', mul_one] at this; exact this
  have hta : t ≤ a := by
    have : ∑ i, lam i * (s i) ^ 2 ≤ ∑ i, a * (s i) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hia_max i (Finset.mem_univ _)) (sq_nonneg _)
    rw [← Finset.mul_sum] at this
    have hs' : ∑ i, (s i) ^ 2 = 1 := by simpa [vnormSq, vdot, sq] using hs
    rw [hs', mul_one] at this; exact this
  have hnorm_le : ∑ i, ((Matrix.diagonal lam *ᵥ s) i) ^ 2 ≤ (a + b) * t - a * b := by
    have hdiff : 0 ≤ ∑ i, (a - lam i) * (lam i - b) * (s i) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (hia_max i (Finset.mem_univ _)))
          (sub_nonneg.mpr (hib_min i (Finset.mem_univ _)))) (sq_nonneg _)
    have hexp : ∑ i, (a - lam i) * (lam i - b) * (s i) ^ 2 =
        (a + b) * t - a * b - ∑ i, ((Matrix.diagonal lam *ᵥ s) i) ^ 2 := by
      have hs' : ∑ i, (s i) ^ 2 = 1 := by simpa [vnormSq, vdot, sq] using hs
      have h1 : ∀ i, (a - lam i) * (lam i - b) * (s i) ^ 2 =
          (a + b) * (lam i * (s i) ^ 2) - a * b * (s i) ^ 2 - (lam i * s i) ^ 2 := fun i => by ring
      simp_rw [h1, hdiag_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs', mul_one]
      rfl
    linarith
  have hd_le : dQ (Matrix.diagonal lam) s ≤ (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
    unfold dQ
    rw [ht_eq]
    have := dualpole_scalar_pointwise (hnn ib) hbt hta
    have hsq := Real.sqrt_le_sqrt hnorm_le
    linarith
  -- Now compare (1/2) (√a - √b)² ≤ (n/2) hQ
  have hQ_eq : (n : ℝ) * hQ (Matrix.diagonal lam) =
      (∑ i, lam i) - (n : ℝ) * (∏ i, lam i) ^ ((1 : ℝ) / (n : ℝ)) := by
    unfold hQ
    rw [Matrix.trace_diagonal, Matrix.det_diagonal]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  by_cases hab : ia = ib
  · -- Scalar case: a = b, so (√a - √b)² = 0 ≤ (n/2) hQ
    have hab_eq : a = b := by dsimp [a, b]; rw [hab]
    have h0 : (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by rw [hab_eq]; ring
    have hhQ_nn : 0 ≤ hQ (Matrix.diagonal lam) := by
      have h1 : ∀ i, lam i = a := fun i => le_antisymm (hia_max i (Finset.mem_univ _))
        (hab_eq ▸ hib_min i (Finset.mem_univ _))
      have hsum : ∑ i : Fin n, lam i = (n : ℝ) * a := by
        simp [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hprod : ∏ i : Fin n, lam i = a ^ n := by
        simp [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hge : 0 ≤ (n : ℝ) * hQ (Matrix.diagonal lam) := by
        rw [hQ_eq, hsum, hprod, ← Real.rpow_natCast, ← Real.rpow_mul (hnn ia)]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        rw [mul_one_div_cancel hn_ne, Real.rpow_one]; linarith
      have hn_pos : (0 : ℝ) < n := by positivity
      nlinarith
    have : 0 ≤ ((n : ℝ) / 2) * hQ (Matrix.diagonal lam) := mul_nonneg (by positivity) hhQ_nn
    linarith
  · have hgap := dualpole_amgm_gap hn lam hnn hab
    linarith

/-- **Theorem `dualpole` (Trace Lower Bound)**:
If symmetric matrices `K_k` satisfy `0 ≤ ⟨K_k u, u⟩ ≤ L_k ‖u‖²` (i.e. `‖K_k - (L_k/2) I‖_op ≤ L_k/2`,
here phrased via the Cauchy--Schwarz bound `|(K_k - (L_k/2)I) s_k| ≤ (L_k/2) |s_k|`), then
for `E = poleOperator μ K` and any matrix `Q`:
`tr(Q (I + E)) / n ≥ tr(Q) / n - (1/2) ∑ w_k L_k d_Q(s_k)`. -/
theorem dualpole_trace_lower {n m : ℕ} (hn : 1 ≤ n) (μ : SphereLaw n m)
    (K : Fin m → Mat n) (L : Fin m → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hK_ball : ∀ k, vnormSq (K k *ᵥ μ.s k - (L k / 2) • μ.s k) ≤ (L k / 2) ^ 2)
    (Q : Mat n) (hQsym : Q.transpose = Q) :
    (Q * (1 + poleOperator μ K)).trace / (n : ℝ) ≥
      Q.trace / (n : ℝ) - (1 / 2 : ℝ) * ∑ k : Fin m, μ.w k * L k * dQ Q (μ.s k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htr_QE : (Q * poleOperator μ K).trace =
      (n : ℝ) * ∑ k : Fin m, μ.w k * vdot (Q *ᵥ μ.s k) (K k *ᵥ μ.s k) := by
    unfold poleOperator
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have h1 := hsInner_outerProd Q (μ.s k) (K k *ᵥ μ.s k)
    unfold hsInner at h1
    rw [hQsym] at h1
    exact h1
  have htr_add : (Q * (1 + poleOperator μ K)).trace / (n : ℝ) =
      Q.trace / (n : ℝ) + ∑ k : Fin m, μ.w k * vdot (Q *ᵥ μ.s k) (K k *ᵥ μ.s k) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr_QE, add_div,
      mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
  rw [htr_add, ge_iff_le]
  suffices hsum : -(1 / 2 : ℝ) * ∑ k : Fin m, μ.w k * L k * dQ Q (μ.s k) ≤
      ∑ k : Fin m, μ.w k * vdot (Q *ᵥ μ.s k) (K k *ᵥ μ.s k) by linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  -- Show vdot (Q s_k) (K_k s_k) ≥ -(L_k / 2) d_Q(s_k)
  set qs := Q *ᵥ μ.s k
  set r := K k *ᵥ μ.s k - (L k / 2) • μ.s k
  have hsplit : vdot qs (K k *ᵥ μ.s k) = (L k / 2) * vdot (μ.s k) qs + vdot qs r := by
    unfold vdot r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hcs := vdot_sq_le qs r
  have hr_le : vnormSq r ≤ (L k / 2) ^ 2 := hK_ball k
  have habs : |vdot qs r| ≤ (L k / 2) * Real.sqrt (vnormSq qs) := by
    have h1 : (vdot qs r) ^ 2 ≤ ((L k / 2) * Real.sqrt (vnormSq qs)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (vnormSq_nonneg qs)]
      calc (vdot qs r) ^ 2 ≤ vnormSq qs * vnormSq r := hcs
        _ ≤ vnormSq qs * (L k / 2) ^ 2 := mul_le_mul_of_nonneg_left hr_le (vnormSq_nonneg qs)
        _ = (L k / 2) ^ 2 * vnormSq qs := by ring
    have hnn : 0 ≤ (L k / 2) * Real.sqrt (vnormSq qs) := mul_nonneg (by linarith [hL k]) (Real.sqrt_nonneg _)
    exact abs_le_of_sq_le_sq h1 hnn
  have hlb : -(L k / 2) * Real.sqrt (vnormSq qs) ≤ vdot qs r := by
    have := neg_abs_le (vdot qs r); linarith
  have hterm : -(1 / 2 : ℝ) * (L k * dQ Q (μ.s k)) ≤ vdot qs (K k *ᵥ μ.s k) := by
    rw [hsplit]
    unfold dQ
    have hv : vnormSq qs = ∑ i, (qs i) ^ 2 := by
      unfold vnormSq vdot; apply Finset.sum_congr rfl; intro i _; ring
    have hvdot : ∑ i, μ.s k i * qs i = vdot (μ.s k) qs := rfl
    rw [hv] at hlb
    rw [hvdot]
    linarith
  have hw := μ.w_nonneg k
  have := mul_le_mul_of_nonneg_left hterm hw
  linarith

/-- **Theorem `dualpole` & `dualdimensions` (Padding Lemma)**:
If `0 ≤ d_k ≤ (n / 2) h` with `h > 0`, `A ≥ 1`, and `∑ w_k d_k ≤ (n / (2 A)) h`,
then there exists a bounded density `0 ≤ W_k ≤ A` with `∑ w_k W_k = 1` and
`d_k / h ≤ (n / (2 A)) W_k` for all `k`. Consequently, if `∑ w_k W_k L_k < 4 A / n`
for every such density (with `L_k ≥ 0`), then `∑ w_k L_k d_k < 2 h`. -/
theorem dualpole_padding_criterion {n m : ℕ} (hn : 1 ≤ n) (μ : SphereLaw n m)
    {A h : ℝ} (hA : 1 ≤ A) (hh : 0 < h)
    (d L : Fin m → ℝ) (hd_nn : ∀ k, 0 ≤ d k) (hd_top : ∀ k, d k ≤ ((n : ℝ) / 2) * h)
    (hd_mean : ∑ k, μ.w k * d k ≤ ((n : ℝ) / (2 * A)) * h)
    (hL_nn : ∀ k, 0 ≤ L k)
    (hW_bound : ∀ W : Fin m → ℝ, (∀ k, 0 ≤ W k) → (∀ k, W k ≤ A) →
      (∑ k, μ.w k * W k = 1) → ∑ k, μ.w k * W k * L k < 4 * A / (n : ℝ)) :
    ∑ k, μ.w k * L k * d k < 2 * h := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hA_pos : 0 < A := by linarith
  -- Normalize f_k = d_k / h ∈ [0, n/2] with mean M ≤ n/(2A)
  let f : Fin m → ℝ := fun k => d k / h
  let M := ∑ k, μ.w k * f k
  have hf_nn : ∀ k, 0 ≤ f k := fun k => div_nonneg (hd_nn k) (le_of_lt hh)
  have hf_top : ∀ k, f k ≤ (n : ℝ) / 2 := fun k => (div_le_iff₀ hh).mpr (hd_top k)
  have hM_le : M ≤ (n : ℝ) / (2 * A) := by
    dsimp [M, f]
    have : ∑ k, μ.w k * (d k / h) = (∑ k, μ.w k * d k) / h := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
    rw [this, div_le_iff₀ hh]; exact hd_mean
  have hM_lt_top : M ≤ (n : ℝ) / 2 := by
    have : (n : ℝ) / (2 * A) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) (by linarith)
    linarith
  -- Interpolate f toward constant n/2 to raise mean to exactly n/(2A):
  by_cases hM_eq : M = (n : ℝ) / 2
  · -- Then A = 1 and W_k = 1 works directly!
    have hA1 : A = 1 := by
      have : (n : ℝ) / 2 ≤ (n : ℝ) / (2 * A) := by linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at this
      nlinarith
    have hW1 := hW_bound (fun _ => 1) (fun _ => by norm_num) (fun _ => by linarith) (by simp [μ.w_sum])
    have hstep : ∑ k, μ.w k * L k * d k ≤ ((n : ℝ) / 2 * h) * ∑ k, μ.w k * 1 * L k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      have := mul_le_mul_of_nonneg_left (hd_top k) (mul_nonneg (μ.w_nonneg k) (hL_nn k))
      linarith
    have hstrict : ((n : ℝ) / 2 * h) * ∑ k, μ.w k * 1 * L k < ((n : ℝ) / 2 * h) * (4 * A / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hW1 (by positivity)
    have hrhs : ((n : ℝ) / 2 * h) * (4 * A / (n : ℝ)) = 2 * A * h := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hrhs, hA1] at hstrict
    linarith
  · have hden_pos : 0 < (n : ℝ) / 2 - M := sub_pos.mpr (lt_of_le_of_ne hM_lt_top hM_eq)
    let θ : ℝ := ((n : ℝ) / (2 * A) - M) / ((n : ℝ) / 2 - M)
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hM_le) (le_of_lt hden_pos)
    have hθ_le1 : θ ≤ 1 := by
      rw [div_le_one hden_pos]
      have : (n : ℝ) / (2 * A) ≤ (n : ℝ) / 2 :=
        div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) (by linarith)
      linarith
    let g : Fin m → ℝ := fun k => (1 - θ) * f k + θ * ((n : ℝ) / 2)
    let W : Fin m → ℝ := fun k => (2 * A / (n : ℝ)) * g k
    have hg_ge : ∀ k, f k ≤ g k := fun k => by
      dsimp [g]; nlinarith [hf_top k]
    have hg_nn : ∀ k, 0 ≤ g k := fun k => le_trans (hf_nn k) (hg_ge k)
    have hg_le : ∀ k, g k ≤ (n : ℝ) / 2 := fun k => by
      dsimp [g]; nlinarith [hf_top k]
    have hg_mean : ∑ k, μ.w k * g k = (n : ℝ) / (2 * A) := by
      have hexp : ∑ k, μ.w k * g k = (1 - θ) * M + θ * ((n : ℝ) / 2) := by
        dsimp [g, M]
        have : ∀ k, μ.w k * ((1 - θ) * f k + θ * ((n : ℝ) / 2)) =
            (1 - θ) * (μ.w k * f k) + (θ * ((n : ℝ) / 2)) * μ.w k := fun k => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, μ.w_sum, mul_one]
      rw [hexp]
      dsimp [θ]
      have h1 : (1 - ((n : ℝ) / (2 * A) - M) / ((n : ℝ) / 2 - M)) * M +
          (((n : ℝ) / (2 * A) - M) / ((n : ℝ) / 2 - M)) * ((n : ℝ) / 2) =
          M + (((n : ℝ) / (2 * A) - M) / ((n : ℝ) / 2 - M)) * ((n : ℝ) / 2 - M) := by ring
      rw [h1, div_mul_cancel₀ _ (ne_of_gt hden_pos)]; ring
    have hW_nn : ∀ k, 0 ≤ W k := fun k => mul_nonneg (by positivity) (hg_nn k)
    have hW_le : ∀ k, W k ≤ A := fun k => by
      dsimp [W]
      have := mul_le_mul_of_nonneg_left (hg_le k) (by positivity : 0 ≤ 2 * A / (n : ℝ))
      have hsimp : 2 * A / (n : ℝ) * ((n : ℝ) / 2) = A := by field_simp [ne_of_gt hn_pos]
      linarith
    have hW_sum : ∑ k, μ.w k * W k = 1 := by
      have : ∑ k, μ.w k * W k = (2 * A / (n : ℝ)) * ∑ k, μ.w k * g k := by
        dsimp [W]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, hg_mean]
      field_simp [ne_of_gt hn_pos, ne_of_gt hA_pos]
    have hW_lt := hW_bound W hW_nn hW_le hW_sum
    have hdom : ∑ k, μ.w k * L k * d k ≤ ((n : ℝ) / (2 * A) * h) * ∑ k, μ.w k * W k * L k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      have hd_le_W : d k ≤ ((n : ℝ) / (2 * A) * h) * W k := by
        dsimp [W]
        have hsimp : ((n : ℝ) / (2 * A) * h) * (2 * A / (n : ℝ) * g k) = h * g k := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hA_pos]
        rw [hsimp]
        have := (div_le_iff₀ hh).mp (hg_ge k)
        linarith
      have := mul_le_mul_of_nonneg_left hd_le_W (mul_nonneg (μ.w_nonneg k) (hL_nn k))
      linarith
    have hstrict := mul_lt_mul_of_pos_left hW_lt (by positivity : 0 < (n : ℝ) / (2 * A) * h)
    have hrhs : ((n : ℝ) / (2 * A) * h) * (4 * A / (n : ℝ)) = 2 * h := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hA_pos]; ring
    linarith

/-! ### Part 4: Theorem `dualdimensions` — Mixture Variance Inequality -/

/-- **Theorem `dualdimensions` (Mixture Variance Inequality)**:
Let `A > 1`, `p = 1/A`, `c = (1 - p)²`. Suppose vectors `z : Fin m → Fin n → ℝ` have
weighted mean zero (`∑ w_k z_k = 0`) and lie in a closed Euclidean ball of radius `J`
about some center `z₀` (`∀ k, ‖z_k - z₀‖² ≤ J²`). Then for every bounded density
`0 ≤ W_k ≤ A` with `∑ w_k W_k = 1`,
`∑ w_k W_k ‖z_k‖² ≤ J² / (1 - (1 - 1/A)²)`. -/
theorem dualdimensions_mixture_variance {n m : ℕ} (μ : SphereLaw n m)
    {A J : ℝ} (hA : 1 < A) (z : Fin m → Fin n → ℝ) (z0 : Fin n → ℝ)
    (hmean : ∀ i, ∑ k, μ.w k * z k i = 0)
    (hball : ∀ k, vnormSq (fun i => z k i - z0 i) ≤ J ^ 2)
    (W : Fin m → ℝ) (hW_nn : ∀ k, 0 ≤ W k) (hW_le : ∀ k, W k ≤ A)
    (hW_sum : ∑ k, μ.w k * W k = 1) :
    ∑ k, μ.w k * W k * vnormSq (z k) ≤ J ^ 2 / (1 - (1 - 1 / A) ^ 2) := by
  set p : ℝ := 1 / A
  set c : ℝ := (1 - p) ^ 2
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by dsimp [p]; rw [div_lt_one (by linarith)]; exact hA
  have h1mp_pos : 0 < 1 - p := by linarith
  have hc_nn : 0 ≤ c := sq_nonneg _
  have h1mc_pos : 0 < 1 - c := by dsimp [c]; nlinarith
  -- Define probability weights μ1_k = w_k W_k and μ2_k = w_k (1 - p W_k) / (1 - p)
  let μ1 : Fin m → ℝ := fun k => μ.w k * W k
  let μ2 : Fin m → ℝ := fun k => μ.w k * (1 - p * W k) / (1 - p)
  have hμ1_nn : ∀ k, 0 ≤ μ1 k := fun k => mul_nonneg (μ.w_nonneg k) (hW_nn k)
  have hμ2_nn : ∀ k, 0 ≤ μ2 k := fun k => by
    dsimp [μ2]
    apply div_nonneg (mul_nonneg (μ.w_nonneg k) _) (le_of_lt h1mp_pos)
    have : p * W k ≤ 1 := by
      dsimp [p]; rw [one_div_mul_eq_div, div_le_one (by linarith)]; exact hW_le k
    linarith
  have hμ1_sum : ∑ k, μ1 k = 1 := hW_sum
  have hμ2_sum : ∑ k, μ2 k = 1 := by
    dsimp [μ2]
    rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt h1mp_pos)]
    have : ∑ k, μ.w k * (1 - p * W k) = (∑ k, μ.w k) - p * ∑ k, μ.w k * W k := by
      have h1 : ∀ k, μ.w k * (1 - p * W k) = μ.w k - p * (μ.w k * W k) := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [this, μ.w_sum, hW_sum]; ring
  -- Means of μ1 and μ2
  let m1 : Fin n → ℝ := fun i => ∑ k, μ1 k * z k i
  let m2 : Fin n → ℝ := fun i => ∑ k, μ2 k * z k i
  have hm_rel : ∀ i, p * m1 i + (1 - p) * m2 i = 0 := fun i => by
    dsimp [m1, m2, μ1, μ2]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : ∑ k, (p * (μ.w k * W k * z k i) + (1 - p) * (μ.w k * (1 - p * W k) / (1 - p) * z k i)) =
        ∑ k, μ.w k * z k i := by
      apply Finset.sum_congr rfl; intro k _
      field_simp [ne_of_gt h1mp_pos]; ring
    rw [this, hmean i]
  have hm1_eq : ∀ i, m1 i = -(1 - p) * (m2 i - m1 i) := fun i => by
    have := hm_rel i; linarith
  -- Mixture law ρ = (1 - c) μ1 + c μ2
  let ρ : Fin m → ℝ := fun k => (1 - c) * μ1 k + c * μ2 k
  have hρ_nn : ∀ k, 0 ≤ ρ k := fun k => add_nonneg (mul_nonneg (le_of_lt h1mc_pos) (hμ1_nn k))
    (mul_nonneg hc_nn (hμ2_nn k))
  have hρ_sum : ∑ k, ρ k = 1 := by
    dsimp [ρ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1_sum, hμ2_sum]; ring
  -- Variance of ρ is ≤ ∑ ρ_k ‖z_k - z0‖² ≤ J²
  let mρ : Fin n → ℝ := fun i => (1 - c) * m1 i + c * m2 i
  have hmρ_eq : ∀ i, ∑ k, ρ k * z k i = mρ i := fun i => by
    dsimp [ρ, mρ, m1, m2]
    have h1 : ∀ k, ((1 - c) * μ1 k + c * μ2 k) * z k i =
        (1 - c) * (μ1 k * z k i) + c * (μ2 k * z k i) := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvar_le_J2 : ∑ k, ρ k * vnormSq (fun i => z k i - mρ i) ≤ J ^ 2 := by
    -- Variance identity: ∑ ρ_k ‖z_k - z0‖² = ∑ ρ_k ‖z_k - mρ‖² + ‖mρ - z0‖²
    have hshift : ∑ k, ρ k * vnormSq (fun i => z k i - z0 i) =
        ∑ k, ρ k * vnormSq (fun i => z k i - mρ i) + vnormSq (fun i => mρ i - z0 i) := by
      unfold vnormSq vdot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      conv_rhs =>
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hexp : ∀ k, ρ k * ((z k i - z0 i) * (z k i - z0 i)) =
          ρ k * ((z k i - mρ i) * (z k i - mρ i)) +
          2 * (mρ i - z0 i) * (ρ k * z k i - ρ k * mρ i) +
          ρ k * ((mρ i - z0 i) * (mρ i - z0 i)) := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hρ_sum, hmρ_eq i]
      ring
    have hJ : ∑ k, ρ k * vnormSq (fun i => z k i - z0 i) ≤ J ^ 2 := by
      calc ∑ k, ρ k * vnormSq (fun i => z k i - z0 i)
          ≤ ∑ k, ρ k * J ^ 2 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hball k) (hρ_nn k)
        _ = (∑ k, ρ k) * J ^ 2 := by rw [← Finset.sum_mul]
        _ = J ^ 2 := by rw [hρ_sum, one_mul]
    linarith [vnormSq_nonneg (fun i => mρ i - z0 i)]
  -- Exact mixture variance identity:
  -- Var(ρ) = (1-c) Var(μ1) + c Var(μ2) + c(1-c) ‖m2 - m1‖²
  have hvar_mix : ∑ k, ρ k * vnormSq (fun i => z k i - mρ i) =
      (1 - c) * ∑ k, μ1 k * vnormSq (fun i => z k i - m1 i) +
      c * ∑ k, μ2 k * vnormSq (fun i => z k i - m2 i) +
      c * (1 - c) * vnormSq (fun i => m2 i - m1 i) := by
    unfold vnormSq vdot
    have h1 : ∀ k, ρ k * ∑ i, (z k i - mρ i) * (z k i - mρ i) =
        (1 - c) * (μ1 k * ∑ i, (z k i - mρ i) * (z k i - mρ i)) +
        c * (μ2 k * ∑ i, (z k i - mρ i) * (z k i - mρ i)) := fun k => by dsimp [ρ]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift1 : ∑ k, μ1 k * ∑ i, (z k i - mρ i) * (z k i - mρ i) =
        (∑ k, μ1 k * ∑ i, (z k i - m1 i) * (z k i - m1 i)) +
        c ^ 2 * ∑ i, (m2 i - m1 i) * (m2 i - m1 i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hexp : ∀ k, μ1 k * ((z k i - mρ i) * (z k i - mρ i)) =
          μ1 k * ((z k i - m1 i) * (z k i - m1 i)) -
          2 * c * (m2 i - m1 i) * (μ1 k * z k i - μ1 k * m1 i) +
          μ1 k * (c ^ 2 * ((m2 i - m1 i) * (m2 i - m1 i))) := fun k => by dsimp [mρ]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hμ1_sum]
      have hz : ∑ k, (μ1 k * z k i - μ1 k * m1 i) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1_sum, one_mul]; exact sub_self _
      rw [hz]; ring
    have hshift2 : ∑ k, μ2 k * ∑ i, (z k i - mρ i) * (z k i - mρ i) =
        (∑ k, μ2 k * ∑ i, (z k i - m2 i) * (z k i - m2 i)) +
        (1 - c) ^ 2 * ∑ i, (m2 i - m1 i) * (m2 i - m1 i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hexp : ∀ k, μ2 k * ((z k i - mρ i) * (z k i - mρ i)) =
          μ2 k * ((z k i - m2 i) * (z k i - m2 i)) +
          2 * (1 - c) * (m2 i - m1 i) * (μ2 k * z k i - μ2 k * m2 i) +
          μ2 k * ((1 - c) ^ 2 * ((m2 i - m1 i) * (m2 i - m1 i))) := fun k => by dsimp [mρ]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hμ2_sum]
      have hm2' : ∑ x, μ2 x * z x i = m2 i := rfl
      rw [hm2']; ring
    rw [hshift1, hshift2]; ring
  -- Second moment of μ1 equals Var(μ1) + c ‖m2 - m1‖²
  have hmom1 : ∑ k, μ1 k * vnormSq (z k) =
      (∑ k, μ1 k * vnormSq (fun i => z k i - m1 i)) + c * vnormSq (fun i => m2 i - m1 i) := by
    have hshift0 : ∑ k, μ1 k * vnormSq (z k) =
        (∑ k, μ1 k * vnormSq (fun i => z k i - m1 i)) + vnormSq m1 := by
      unfold vnormSq vdot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hexp : ∀ k, μ1 k * (z k i * z k i) =
          μ1 k * ((z k i - m1 i) * (z k i - m1 i)) +
          2 * m1 i * (μ1 k * z k i - μ1 k * m1 i) + μ1 k * (m1 i * m1 i) := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hμ1_sum]
      have hm1' : ∑ x, μ1 x * z x i = m1 i := rfl
      rw [hm1']; ring
    have hm1_sq : vnormSq m1 = c * vnormSq (fun i => m2 i - m1 i) := by
      unfold vnormSq vdot; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [hm1_eq i]; dsimp [c]; ring
    rw [hshift0, hm1_sq]
  have hvar2_nn : 0 ≤ ∑ k, μ2 k * vnormSq (fun i => z k i - m2 i) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hμ2_nn k) (vnormSq_nonneg _)
  have hmul_le : (1 - c) * ∑ k, μ1 k * vnormSq (z k) ≤ J ^ 2 := by
    rw [hmom1]
    have : (1 - c) * ((∑ k, μ1 k * vnormSq (fun i => z k i - m1 i)) +
        c * vnormSq (fun i => m2 i - m1 i)) ≤
        ∑ k, ρ k * vnormSq (fun i => z k i - mρ i) := by
      rw [hvar_mix]; nlinarith
    linarith
  rw [le_div_iff₀ h1mc_pos]
  linarith

/-! ### Part 5: Theorem `dualpole` Determinant Conclusion & `geometricpole` Improvement -/

/-- If `P` is positive definite with `tr(P⁻¹ P) / n > (det P⁻¹)^(1/n)` (i.e. `1 > (det P)^(-1/n)`),
then `det P > 1`. -/
theorem det_gt_one_of_inv_rpow_lt_one {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd_pos : 0 < d)
    (hlt : d⁻¹ ^ ((1 : ℝ) / (n : ℝ)) < 1) : 1 < d := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle; push Not at hle
  have h1 : 1 ≤ d⁻¹ := one_le_inv₀ hd_pos |>.mpr hle
  have h2 : (1 : ℝ) ≤ d⁻¹ ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.one_le_rpow h1 (by positivity)
  linarith

/-- **Theorem `geometricpole` (eq. (1))**:
If the geometric pole operator satisfies `tr(Q(I + E)) / n ≥ tr(Q)/n - (1/2) ∑ w_k L_k d_Q(s_k) + (3/2) η h_Q`
(the strict geometric excess over the worst-case matrix bound) and `∑ w_k L_k d_Q(s_k) ≤ (2 + η) h_Q`,
then `tr(Q(I + E)) / n ≥ (det Q)^(1/n) + η h_Q`. -/
theorem geometricpole_trace_lower {n : ℕ} {trQ detQ trQIE intLd η hQ_val : ℝ}
    (hQ_def : hQ_val = trQ / (n : ℝ) - detQ ^ ((1 : ℝ) / (n : ℝ)))
    (hgeom : trQIE / (n : ℝ) ≥ trQ / (n : ℝ) - (1 / 2 : ℝ) * intLd + (3 / 2 : ℝ) * η * hQ_val)
    (hL : intLd ≤ (2 + η) * hQ_val) :
    trQIE / (n : ℝ) ≥ detQ ^ ((1 : ℝ) / (n : ℝ)) + η * hQ_val := by
  linarith

end AnosovPinching
