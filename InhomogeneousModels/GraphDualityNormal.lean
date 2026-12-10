module

public import InhomogeneousModels.RowHarmonic
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Normal convergence for the recovery step after (122). Newton estimates
control a coefficient together with its evaluation polynomial. The two
determinant expansions pair those factors at the same spatial site. -/
@[expose] public section

open Set Filter
open scoped BigOperators Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

/-- The unnormalised evaluation determinant in (117). -/
def evaluationDet (a : Rates) {n : ℕ} (y : W n) (w : Fin n → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin n => p a (y.val j) (w i)).det

/-- The transform multiplied by its common Vandermonde. The positive
harmonic denominator belongs to each individual chamber row. -/
def alternantTerm (a : Rates) {n : ℕ} (μ : W n → ℝ) (y : W n) (w : Fin n → ℂ) : ℂ :=
  ((μ y / rowH a n y : ℝ) : ℂ) * evaluationDet a y w

def alternantTransform (a : Rates) {n : ℕ} (μ : W n → ℝ) (w : Fin n → ℂ) : ℂ :=
  ∑' y : W n, alternantTerm a μ y w

/-- Individual terms of the scalar Newton expansion have a geometric
majorant on the full nested evaluation compact. -/
theorem scalar_term_majorant {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r)
    (hRatio : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (x : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y u, u ∈ U →
      ‖toeplitz a C f x y * p a y u‖ ≤ K * r ^ y := by
  let g (w : ℂ) := p a x w * f w
  have hg : DifferentiableOn ℂ g (halfPlane R) :=
    (differentiable_p a x).differentiableOn.mul hf
  obtain ⟨K,hK,hbound⟩ := newton_remainder_bound hC hg hUc hU hr hRatio
  refine ⟨K * (r+1), by positivity, fun y u hu => ?_⟩
  have hterm : toeplitz a C f x y * p a y u =
      (g u - newtonPartial a C g y u) - (g u - newtonPartial a C g (y+1) u) := by
    simp only [newtonPartial, Finset.sum_range_succ]
    rw [show toeplitz a C g 0 y = toeplitz a C f x y from toeplitz_mul_p_left a C f x y]
    ring
  rw [hterm]
  exact (norm_sub_le _ _).trans ((add_le_add (hbound y u hu) (hbound (y+1) u hu)).trans_eq (by
    rw [pow_succ]
    ring))

/-- A fixed geometric bound for the product of the two source minors.
Both permutations run over the starting/evaluation rows, so each term
pairs its two factors at the same chamber coordinate. -/
theorem minor_evaluation_majorant {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) {n : ℕ} (x : W n) :
    ∃ G : W n → ℝ, Summable G ∧ (∀ y, 0 ≤ G y) ∧
      ∀ y w, (∀ i, w i ∈ U) →
        ‖rowMinor a C f x y * evaluationDet a y w‖ ≤ G y := by
  choose K hK hscalar using fun i : Fin n =>
    scalar_term_majorant hC hf hUc hU hr hRatio (x.val i)
  let G (y : W n) :=
    ∑ σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin n), ∏ i : Fin n, K (σ i) * r ^ y.val i
  have hGpos (y : W n) : 0 ≤ G y :=
    Finset.sum_nonneg (fun σ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.prod_nonneg (fun i _ => mul_nonneg (hK (σ i)) (pow_nonneg hr _))))
  have hGsum : Summable G := by
    unfold G
    apply summable_sum
    intro σ _
    apply summable_sum
    intro τ _
    exact ComplexCauchyBinet.summable_ordered_products
      (fun i k => K (σ i) * r ^ k)
      (fun i k => mul_nonneg (hK (σ i)) (pow_nonneg hr k))
      (fun i => (summable_geometric_of_lt_one hr hr1).mul_left (K (σ i)))
  refine ⟨G,hGsum,hGpos,fun y w hw => ?_⟩
  let L : Matrix (Fin n) (Fin n) ℂ := fun i j => toeplitz a C f (x.val i) (y.val j)
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => p a (y.val j) (w i)
  change ‖L.det * P.det‖ ≤ G y
  rw [norm_mul]
  calc
    _ ≤ (∑ σ : Equiv.Perm (Fin n), ∏ i, ‖L (σ i) i‖) *
        (∑ τ : Equiv.Perm (Fin n), ∏ i, ‖P (τ i) i‖) :=
      mul_le_mul (ComplexCauchyBinet.norm_det_le_leibniz L)
        (ComplexCauchyBinet.norm_det_le_leibniz P) (norm_nonneg _) (by positivity)
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∏ i, ‖L (σ i) i * P (τ i) i‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      simp only [norm_mul, Finset.prod_mul_distrib]
    _ ≤ G y := by
      unfold G
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro τ _
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact hscalar (σ i) (y.val i) (w (τ i)) (hw (τ i))

/-- The positive harmonic normalization cancels in the domination estimate:
the analytic majorant sees the *two* unnormalised determinants. -/
theorem alternantTerm_le_of_domination (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (x : W n) (μ : W n → ℝ) {c : ℝ}
    (hμ : ∀ y, ‖μ y‖ ≤ c * ‖rowHKernel a C f x y‖) (y : W n) (w : Fin n → ℂ) :
    ‖alternantTerm a μ y w‖ ≤
      (c / rowH a n x) * ‖rowMinor a C f x y * evaluationDet a y w‖ := by
  have hy := rowH_pos a y
  have hx := rowH_pos a x
  rw [alternantTerm, norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg hy.le]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hμ y) hy.le) (norm_nonneg _)).trans_eq
  rw [rowHKernel, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hx.le, norm_mul]
  field_simp

/-- Uniform absolute convergence on the nested compact for any signed
mass table whose absolute value is controlled by the specified row law. -/
theorem dominated_alternant_majorant {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hRatio : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    {n : ℕ} (x : W n) (μ : W n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ y, ‖μ y‖ ≤ c * ‖rowHKernel a C f x y‖) :
    ∃ G : W n → ℝ, Summable G ∧
      ∀ y w, (∀ i, w i ∈ U) → ‖alternantTerm a μ y w‖ ≤ G y := by
  obtain ⟨G,hG,_,hbound⟩ := minor_evaluation_majorant hC hf hUc hU hr hr1 hRatio x
  refine ⟨fun y => (c / rowH a n x) * G y, hG.mul_left _, fun y w hw => ?_⟩
  exact (alternantTerm_le_of_domination a C f x μ hμ y w).trans
    (mul_le_mul_of_nonneg_left (hbound y w hw) (div_nonneg hc (rowH_pos a x).le))

/-- Explicitly identify the uniform limit with the actual countable
transform, keeping the absolute convergence input visible. -/
theorem alternantTransform_uniform {a : Rates} {n : ℕ} {μ : W n → ℝ} {U : Set ℂ}
    {G : W n → ℝ} (hG : Summable G)
    (hbound : ∀ y (w : Fin n → ℂ), (∀ i, w i ∈ U) → ‖alternantTerm a μ y w‖ ≤ G y) :
    TendstoUniformlyOn (fun s : Finset (W n) => fun w => ∑ y ∈ s, alternantTerm a μ y w)
      (alternantTransform a μ) atTop {w | ∀ i, w i ∈ U} :=
  tendstoUniformlyOn_tsum hG hbound

end InhomogeneousModels.GraphDuality
