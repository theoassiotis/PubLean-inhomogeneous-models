module

public import InhomogeneousModels.BridgeRHPTransformSections
public import InhomogeneousModels.BridgeRHPAnalyticBoundsEstimates
public import InhomogeneousModels.BridgeRHPCauchyUniform

/-! The two scalar jumps of Proposition 13.16 after conjugation by the
model. The rate-product estimates apply to these conjugated jumps. -/
@[expose] public section

noncomputable section
open Set Filter Bornology Metric
open scoped Topology NNReal BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

/-- Coefficient of the upper triangular deviation on the inner circle. -/
def innerJumpCoefficient (a : Rates) (M N : ℕ) (F Sp : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((rateProduct a (M+N) : ℂ)*Sp z)^2 * (p a (M+N) (1-z)/F z)

/-- Coefficient of the lower triangular deviation on the outer circle. -/
def outerJumpCoefficient (a : Rates) (M N : ℕ) (F Sm : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Sm z/((rateProduct a (M+N) : ℂ)*p a M (1-z)))^2 *
    (p a M (1-z)^2/(p a (M+N) (1-z)*F z))

theorem Factorization.annulus_nonzero {F Sp Sm : ℂ → ℂ} {η : ℝ} {M : ℕ}
    (hFac : Factorization F Sp Sm η M) {z : ℂ} (hz : η < ‖z‖) (hz' : ‖z‖ < η⁻¹) : F z ≠ 0 := by
  rw [hFac.product]
  exact mul_ne_zero (hFac.plus_nonzero z hz') (hFac.minus_nonzero z hz)

theorem Factorization.annulus_differentiable {F Sp Sm : ℂ → ℂ} {η : ℝ} {M : ℕ}
    (hFac : Factorization F Sp Sm η M) {z : ℂ} (hz : η < ‖z‖) (hz' : ‖z‖ < η⁻¹) :
    DifferentiableAt ℂ F z := by
  rw [show F = fun w => Sp w*Sm w from funext hFac.product]
  exact (hFac.plus_holomorphic z hz').mul (hFac.minus_holomorphic z hz)

theorem shifted_p_differentiableAt (a : Rates) (N : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (fun w => p a N (1-w)) z := by
  have hsub : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  exact (differentiable_p a N).differentiableAt.comp z hsub

theorem rateProduct_complex_ne_zero (a : Rates) (N : ℕ) : (rateProduct a N : ℂ) ≠ 0 := by
  exact_mod_cast (rateProduct_pos a N).ne'

theorem innerJumpCoefficient_differentiable {a : Rates} {η : ℝ} {F Sp Sm : ℂ → ℂ} {M : ℕ}
    (N : ℕ) (hFac : Factorization F Sp Sm η M) {z : ℂ}
    (hz : η < ‖z‖) (hz' : ‖z‖ < η⁻¹) :
    DifferentiableAt ℂ (innerJumpCoefficient a M N F Sp) z := by
  unfold innerJumpCoefficient
  refine (((hFac.plus_holomorphic z hz').const_mul _).pow 2).neg.mul ?_
  exact (shifted_p_differentiableAt a (M+N) z).div
    (hFac.annulus_differentiable hz hz') (hFac.annulus_nonzero hz hz')

theorem outerJumpCoefficient_differentiable {a : Rates} {c η : ℝ} {F Sp Sm : ℂ → ℂ} {M : ℕ}
    (N : ℕ) (hc : 0 ≤ c) (hcη : c < η) (ha : CoreBounds a c)
    (hFac : Factorization F Sp Sm η M) {z : ℂ} (hz : η < ‖z‖) (hz' : ‖z‖ < η⁻¹) :
    DifferentiableAt ℂ (outerJumpCoefficient a M N F Sm) z := by
  have hp := p_ne_zero hc ha M z (hcη.trans hz)
  have hq := p_ne_zero hc ha (M+N) z (hcη.trans hz)
  have hF := hFac.annulus_nonzero hz hz'
  have hdp := shifted_p_differentiableAt a M z
  have hdq := shifted_p_differentiableAt a (M+N) z
  unfold outerJumpCoefficient
  refine (((hFac.minus_holomorphic z hz).div (hdp.const_mul _)
    (mul_ne_zero (rateProduct_complex_ne_zero a (M+N)) hp)).pow 2).mul ?_
  exact (hdp.pow 2).div (hdq.mul (hFac.annulus_differentiable hz hz')) (mul_ne_zero hq hF)

/-- The analytic error sections carry the two triangular jumps of the source. -/
def scalarJumps {a : Rates} {c η r R : ℝ} {M N : ℕ} {F Sp Sm : ℂ → ℂ}
    {Yi Yo : ℂ → ScalarMatrix} (hc : 0 ≤ c) (hcη : c < η) (hηr : η < r)
    (hrR : r < R) (hRη : R < η⁻¹) (hFac : Factorization F Sp Sm η M)
    (hY : ShiftedSolution a c η M N F Yi Yo) (ha : CoreBounds a c) :
    Cauchy.AlternatingJumps (sections hc hcη hηr hrR hRη hFac hY ha) := by
  let wi (z : ℂ) := upperDeviation (innerJumpCoefficient a M N F Sp z)
  let wo (z : ℂ) := lowerDeviation (outerJumpCoefficient a M N F Sm z)
  have hwi : ContinuousOn wi (Cauchy.Circle r) := by
    intro z hz
    have he : ‖z‖ = r := by simpa using hz
    have hd := innerJumpCoefficient_differentiable (a := a) N hFac (he ▸ hηr) (he ▸ hrR.trans hRη)
    exact (differentiableAt_mat2 (differentiableAt_const 0) hd
      (differentiableAt_const 0) (differentiableAt_const 0)).continuousAt.continuousWithinAt
  have hwo : ContinuousOn wo (Cauchy.Circle R) := by
    intro z hz
    have he : ‖z‖ = R := by simpa using hz
    have hd := outerJumpCoefficient_differentiable N hc hcη ha hFac (he ▸ hηr.trans hrR) (he ▸ hRη)
    exact (differentiableAt_mat2 (differentiableAt_const 0) (differentiableAt_const 0)
      hd (differentiableAt_const 0)).continuousAt.continuousWithinAt
  refine {
    eInner := firstColumn
    eOuter := secondColumn
    wInner := Cauchy.toTrace wi hwi
    wOuter := Cauchy.toTrace wo hwo
    inner_jump := ?_
    outer_jump := ?_
    inner_left := ?_
    inner_right_same := ?_
    inner_right_other := ?_
    outer_left := ?_
    outer_right_same := ?_
    outer_right_other := ?_ }
  · intro z
    have hz : ‖(z : ℂ)‖ = r := by simpa using z.property
    have hzη : ‖(z : ℂ)‖ < η⁻¹ := by rw [hz]; exact hrR.trans hRη
    have hSp := hFac.plus_nonzero z hzη
    simpa only [sections, errorInside, errorMiddle, wi, Cauchy.toTrace_apply,
      innerJumpCoefficient, upper_eq_one_add] using
        errorInside_jump (rateProduct_complex_ne_zero a (M+N)) hSp (Yi z)
          (Q := p a (M+N) (1-z)) (F := F z)
  · intro z
    have hz : ‖(z : ℂ)‖ = R := by simpa using z.property
    have hcZ : c < ‖(z : ℂ)‖ := by rw [hz]; exact hcη.trans (hηr.trans hrR)
    have hηZ : η < ‖(z : ℂ)‖ := by rw [hz]; exact hηr.trans hrR
    have hzη : ‖(z : ℂ)‖ < η⁻¹ := by rw [hz]; exact hRη
    have hp := p_ne_zero hc ha M z hcZ
    have hq := p_ne_zero hc ha (M+N) z hcZ
    have he := hY.extension_jump z hηZ hzη
    rw [hFac.product z] at he
    simpa only [sections, errorMiddle, errorOutside, wo, Cauchy.toTrace_apply,
      outerJumpCoefficient, hFac.product z, lower_eq_one_add] using
        errorMiddle_jump (rateProduct_complex_ne_zero a (M+N)) hp hq
          (hFac.plus_nonzero z hzη) (hFac.minus_nonzero z hηZ) (Yi z) (Yo z) he
  · intro z; simp [wi]
  · intro z; simp [wi]
  · intro z; simp [wi]
  · intro z; simp [wo]
  · intro z; simp [wo]
  · intro z; simp [wo]

private theorem mat2_norm_le (a b c d : ℂ) (L : ℝ)
    (h1 : ‖a‖ + ‖b‖ ≤ L) (h2 : ‖c‖ + ‖d‖ ≤ L) : ‖mat2 a b c d‖ ≤ L := by
  let K : ℝ≥0 := ⟨L, (add_nonneg (norm_nonneg a) (norm_nonneg b)).trans h1⟩
  rw [Matrix.linfty_opNorm_def]
  have hK : Finset.univ.sup (fun i => ∑ j, ‖mat2 a b c d i j‖₊) ≤ K := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum, Fin.sum_univ_two]
    fin_cases i
    · exact h1
    · exact h2
  exact NNReal.coe_le_coe.mpr hK

theorem norm_upperDeviation_le (u : ℂ) : ‖upperDeviation u‖ ≤ ‖u‖ :=
  mat2_norm_le _ _ _ _ _ (by simp) (by simp)

theorem norm_lowerDeviation_le (u : ℂ) : ‖lowerDeviation u‖ ≤ ‖u‖ :=
  mat2_norm_le _ _ _ _ _ (by simp) (by simp)

theorem norm_firstColumn_le : ‖firstColumn‖ ≤ 1 :=
  mat2_norm_le _ _ _ _ _ (by simp) (by simp)

theorem norm_secondColumn_le : ‖secondColumn‖ ≤ 1 :=
  mat2_norm_le _ _ _ _ _ (by simp) (by simp)

end InhomogeneousModels.BridgeRHP
