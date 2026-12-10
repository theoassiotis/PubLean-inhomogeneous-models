module

public import InhomogeneousModels.GraphDualityNormal
public import InhomogeneousModels.GraphDualityBasisMass
public import InhomogeneousModels.GraphDualityAnalytic
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Topology.Algebra.MvPolynomial

/-! The generating transform (121) and its factorization (122).
For the determinant calculation we keep the Vandermonde visible. -/
@[expose] public section
open Set Filter Metric
open scoped BigOperators Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

/-- The mixture of the source polynomials in the local variables w=1-z. -/
def generatingTransform (a : Rates) {n : ℕ} (μ : W n → ℝ) (w : Fin n → ℂ) : ℂ :=
  ∑' y : W n, (μ y : ℂ) * basis a y w

/-- The common determinant normalizer from (117). -/
def vandermondeFactor {n : ℕ} (w : Fin n → ℂ) : ℂ :=
  (Matrix.vandermonde (fun i => -w i)).det

theorem alternantTransform_eq_vandermonde (a : Rates) {n : ℕ} (μ : W n → ℝ) (w : Fin n → ℂ) :
    alternantTransform a μ w = vandermondeFactor w * generatingTransform a μ w := by
  rw [alternantTransform, generatingTransform, ← tsum_mul_left]
  apply tsum_congr
  intro y
  rw [alternantTerm, evaluationDet, ← basis_det]
  push_cast
  unfold vandermondeFactor
  field_simp [rowH_cast_ne_zero a y]

theorem continuous_basis (a : Rates) {n : ℕ} (y : W n) :
    Continuous (basis a y) := by
  rw [show basis a y = fun w => MvPolynomial.eval w (basisPolynomial a y) from
    funext (fun w => (basisPolynomial_eval a y w).symm)]
  exact MvPolynomial.continuous_eval (basisPolynomial a y)

theorem analytic_basis_line (a : Rates) {n : ℕ} (y : W n) (w : Fin n → ℂ) (i : Fin n) :
    AnalyticOnNhd ℂ (fun u => basis a y (Function.update w i u)) univ := by
  have h (j : Fin n) : AnalyticOnNhd ℂ (fun u => Function.update w i u j) univ := by
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using (analyticOnNhd_id : AnalyticOnNhd ℂ (id : ℂ → ℂ) univ)
    · simpa only [Function.update_of_ne hj] using (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : ℂ => w j) univ)
  simpa only [MvPolynomial.aeval_eq_eval, basisPolynomial_eval] using
    AnalyticOnNhd.aeval_mvPolynomial (f := fun u : ℂ => Function.update w i u) h (basisPolynomial a y)

private theorem norm_basis_le_of_closedBall (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ}
    (y : W n) (w : Fin n → ℂ) (hw : ∀ i, w i ∈ closedBall (1 : ℂ) 1) :
    ‖basis a y w‖ ≤ 1 := by
  let z (i : Fin n) := 1 - w i
  have hwz : (fun i => 1 - z i) = w := by
    funext i
    dsimp only [z]
    ring
  rw [← hwz]
  exact basis_one_sub_norm_le_one a ha y z (fun i => by
    simpa only [z, ← dist_eq_norm, dist_comm (1 : ℂ)] using mem_closedBall.mp (hw i))

theorem generatingTerm_le_of_closedBall (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ}
    (μ : W n → ℝ) (y : W n) (w : Fin n → ℂ) (hw : ∀ i, w i ∈ closedBall (1 : ℂ) 1) :
    ‖(μ y : ℂ) * basis a y w‖ ≤ ‖μ y‖ := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_basis_le_of_closedBall a ha y w hw)

/-- Compact uniform convergence follows from the positive coefficient
expansion on the closed unit polydisk in z. -/
theorem generatingTransform_uniform (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ}
    (μ : W n → ℝ) (hμ : Summable (fun y => ‖μ y‖)) :
    TendstoUniformlyOn (fun s : Finset (W n) => fun w => ∑ y ∈ s, (μ y : ℂ) * basis a y w)
      (generatingTransform a μ) atTop {w | ∀ i, w i ∈ closedBall (1 : ℂ) 1} :=
  tendstoUniformlyOn_tsum hμ (fun y w hw => generatingTerm_le_of_closedBall a ha μ y w hw)

theorem generatingTransform_continuousOn (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ}
    (μ : W n → ℝ) (hμ : Summable (fun y => ‖μ y‖)) :
    ContinuousOn (generatingTransform a μ) {w | ∀ i, w i ∈ closedBall (1 : ℂ) 1} := by
  apply (generatingTransform_uniform a ha μ hμ).continuousOn
  apply Eventually.frequently
  apply Eventually.of_forall
  intro s
  exact (continuous_finsetSum s (fun y _ => continuous_const.mul (continuous_basis a y))).continuousOn

/-- Cauchy–Binet in (122), with the scalar Newton eigenfunction identity.
This equality includes coincident variables before cancellation. -/
theorem packed_alternant_factorization {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ u ∈ U, ∀ z ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖z - (a.atSite k : ℂ)‖) {n : ℕ}
    (μ : W n → ℝ) (hμ : ∀ y, (μ y : ℂ) = rowHKernel a C f (packedRow n) y)
    (w : Fin n → ℂ) (hw : ∀ i, w i ∈ U) :
    alternantTransform a μ w = vandermondeFactor w * (∏ i, f (w i)) := by
  let A : Matrix (Fin n) ℕ ℂ := fun i k => toeplitz a C f ((packedRow n).val i) k
  let B : Matrix ℕ (Fin n) ℂ := fun k j => p a k (w j)
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => f (w j) * p a ((packedRow n).val i) (w j)
  have hentry (i j : Fin n) :=
    (lemma37_on_compact hC hf hUc hU hr hr1 hRatio ((packedRow n).val i)).2 (w j) (hw j)
  have hs := ComplexCauchyBinet.determinant_comp A B M
    (fun i j => (hentry i j).2) (fun i j => (hentry i j).1)
  have hmul (y : W n) :
      alternantTerm a μ y w =
        (rowH a n (packedRow n) : ℂ)⁻¹ * ComplexCauchyBinet.minorProduct A B y := by
    unfold alternantTerm
    push_cast
    rw [hμ, rowHKernel]
    have hb : (Matrix.of (fun i j : Fin n => B (y.val i) j)).det = evaluationDet a y w := by
      rw [← Matrix.det_transpose]
      rfl
    simp only [ComplexCauchyBinet.minorProduct, hb]
    change _ = _ * (rowMinor a C f (packedRow n) y * evaluationDet a y w)
    field_simp [rowH_cast_ne_zero a y]
  have he : M.det = (∏ i, f (w i)) * evaluationDet a (packedRow n) w := by
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => p a ((packedRow n).val j) (w i)
    change (Matrix.of fun i j => f (w j) * P.transpose i j).det = _
    rw [Matrix.det_mul_row, Matrix.det_transpose]
    rfl
  unfold alternantTransform
  simp_rw [hmul, tsum_mul_left]
  rw [hs.tsum_eq, he, evaluationDet, ← basis_det, basis_packed, one_mul]
  field_simp [rowH_cast_ne_zero a (packedRow n)]
  unfold vandermondeFactor
  ring

end InhomogeneousModels.GraphDuality
