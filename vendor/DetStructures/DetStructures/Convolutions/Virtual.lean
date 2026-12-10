module
public import DetStructures.Convolutions.Core

/-! Actual virtual convolution powers, Lemma 3.6, and their inner contours.
The degree-zero convention here is source phi^(1)(virt,x)=1. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.CV

theorem virtualConvolution_hasSum (E : Environment) (k x : ℕ) :
    HasSum (fun z => virtualConvolution E k z * phi E z x) (virtualConvolution E (k + 1) x) := by
  have hz (z : ℕ) (hz : z ∉ Finset.range x) : virtualConvolution E k z * phi E z x = 0 := by
    simp only [Finset.mem_range] at hz
    simp [phi, hz]
  have hs : Summable (fun z => virtualConvolution E k z * phi E z x) := summable_of_ne_finset_zero hz
  apply hs.hasSum_iff.mpr
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [phi, Finset.mem_range.mp hz, ite_true]

theorem inner_integrable (E : Environment) (r : ℝ) (hr : 0 < r) (x k : ℕ) :
    CircleIntegrable (fun w => p E x w / w ^ k) 0 r := by
  exact ((BO.p_continuous E x).continuousOn.div (continuous_id.pow k).continuousOn
    (fun w hw => pow_ne_zero k (BO.sphere_ne_zero hr hw))).circleIntegrable hr.le

/-- Lemma 3.6 in degree indexing: k corresponds to source power k+1. -/
theorem virtualConvolution_contour (E : Environment) (r : ℝ) (hr : 0 < r) (k x : ℕ) :
    (virtualConvolution E k x : ℂ) = contour r (fun w => p E x w / w ^ (k + 1)) := by
  induction k generalizing x with
  | zero =>
    have hh := contour_div_self r hr (p E x) (p_differentiable E x)
    simpa only [virtualConvolution, zero_add, pow_one, p_at_zero, Complex.ofReal_one] using hh.symm
  | succ k ih =>
    let f (z : ℕ) (w : ℂ) := -(E.rate z : ℂ)⁻¹ * (p E z w / w ^ (k + 1))
    have hf (z : ℕ) : CircleIntegrable (f z) 0 r := by
      simpa only [smul_eq_mul] using (inner_integrable E r hr z (k + 1)).const_fun_smul (a := -(E.rate z : ℂ)⁻¹)
    have hsum : (virtualConvolution E (k + 1) x : ℂ) =
        contour r (fun w => ∑ z ∈ Finset.range x, f z w) := by
      simp only [virtualConvolution, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
      rw [contour_sum r (Finset.range x) f (fun z _ => hf z)]
      apply Finset.sum_congr rfl
      intro z _
      rw [ih, contour_const_mul]
      ring
    have hpoint : Set.EqOn (fun w => ∑ z ∈ Finset.range x, f z w)
        (fun w => p E x w / w ^ (k + 2) - 1 / w ^ (k + 2)) (sphere (0 : ℂ) r) := by
      intro w hw
      have hn := BO.sphere_ne_zero hr hw
      change (∑ z ∈ Finset.range x, -(E.rate z : ℂ)⁻¹ * (p E z w / w ^ (k + 1))) = _
      calc
        _ = (∑ z ∈ Finset.range x, -(E.rate z : ℂ)⁻¹ * p E z w) / w ^ (k + 1) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by
          rw [p_prefix_sum E x w hn]
          change ((p E x w - 1) / w) / w ^ (k + 1) = p E x w / w ^ (k + 2) - 1 / w ^ (k + 2)
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
          field_simp
          ring
    have hz : contour r (fun w : ℂ => 1 / w ^ (k + 2)) = 0 := by
      simpa using BO.contour_monomial_quotient r hr 0 (k + 1)
    have hi0 : CircleIntegrable (fun w : ℂ => 1 / w ^ (k + 2)) 0 r := by
      simpa only [p_zero] using inner_integrable E r hr 0 (k + 2)
    rw [hsum, contour_congr hr.le hpoint, contour_sub r _ _ (inner_integrable E r hr x (k + 2)) hi0, hz, sub_zero]

theorem virtualConvolution_eq_iteratedSum (E : Environment) (k x : ℕ) :
    virtualConvolution E k x = (-1 : ℝ) ^ k * iteratedSum E k x := by
  induction k generalizing x with
  | zero => simp only [virtualConvolution, iteratedSum, pow_zero, one_mul]
  | succ k ih =>
    simp only [virtualConvolution, ih, iteratedSum, pow_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring

end DetStructures.CV
