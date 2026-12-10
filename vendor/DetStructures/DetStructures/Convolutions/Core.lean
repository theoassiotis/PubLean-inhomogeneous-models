module

public import DetStructures.Biorthogonal

/-! Finite convolution and normalized-circle tools for Section 3.2,
arXiv:1910.09500v3. No contour deformation or infinite geometric expansion
is used in the finite spatial convolution formulas. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.CV

def phi (E : Environment) (y x : ℕ) : ℝ := if y < x then -(E.rate y)⁻¹ else 0

def spatialConvolution (E : Environment) : ℕ → ℕ → ℕ → ℝ
  | 0 => delta
  | k + 1 => fun y x => ∑ z ∈ Finset.range x, spatialConvolution E k y z * -(E.rate z)⁻¹

/-- Degree k is the source virtual power phi^(k+1)(virt,x). -/
def virtualConvolution (E : Environment) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => ∑ z ∈ Finset.range x, virtualConvolution E k z * -(E.rate z)⁻¹

theorem spatialConvolution_hasSum (E : Environment) (k y x : ℕ) :
    HasSum (fun z => spatialConvolution E k y z * phi E z x) (spatialConvolution E (k + 1) y x) := by
  have hz (z : ℕ) (hz : z ∉ Finset.range x) : spatialConvolution E k y z * phi E z x = 0 := by
    simp only [Finset.mem_range] at hz
    simp [phi, hz]
  have hs : Summable (fun z => spatialConvolution E k y z * phi E z x) := summable_of_ne_finset_zero hz
  apply hs.hasSum_iff.mpr
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [phi, Finset.mem_range.mp hz, ite_true]

theorem contour_const_mul (r : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    contour r (fun w => a * f w) = a * contour r f := by
  unfold contour
  rw [circleIntegral.integral_const_mul]
  ring

theorem contour_sum {α : Type*} (r : ℝ) (s : Finset α) (f : α → ℂ → ℂ)
    (hf : ∀ a ∈ s, CircleIntegrable (f a) 0 r) :
    contour r (fun w => ∑ a ∈ s, f a w) = ∑ a ∈ s, contour r (f a) := by
  unfold contour
  rw [circleIntegral.integral_fun_sum hf, Finset.mul_sum]

theorem contour_sub (r : ℝ) (f g : ℂ → ℂ) (hf : CircleIntegrable f 0 r) (hg : CircleIntegrable g 0 r) :
    contour r (fun w => f w - g w) = contour r f - contour r g := by
  unfold contour
  rw [circleIntegral.integral_sub hf hg]
  ring

theorem contour_congr {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (hfg : Set.EqOn f g (sphere (0 : ℂ) r)) :
    contour r f = contour r g := by
  unfold contour
  rw [circleIntegral.integral_congr hr hfg]

theorem p_differentiable (E : Environment) (x : ℕ) : Differentiable ℂ (p E x) := by
  have he : p E x = Contour.rho E.rate x := funext (p_eq_contour_rho E x)
  rw [he]
  exact Contour.rho_differentiable E.rate x

/-- The normalized Cauchy formula for an entire scalar function. -/
theorem contour_div_self (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    contour r (fun w => f w / w) = f 0 := by
  have hh := hf.differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (c := 0) (w := 0) (R := r) (mem_ball_self hr)
  simpa only [contour, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

theorem Phi_zero (E : Environment) (t r : ℝ) (hr : 0 < r) (x : ℕ) : BO.Phi E t r 0 x = 1 := by
  have hd : Differentiable ℂ (fun w => p E x w * Complex.exp ((t : ℂ) * w)) :=
    (p_differentiable E x).mul (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  have hh := contour_div_self r hr _ hd
  simpa only [BO.Phi, zero_add, pow_one, p_at_zero, mul_zero, Complex.exp_zero, mul_one] using hh

/-- The finite p-prefix identity is enough for all convolution inductions. -/
theorem p_prefix_sum (E : Environment) (x : ℕ) (w : ℂ) (hw : w ≠ 0) :
    (∑ z ∈ Finset.range x, -(E.rate z : ℂ)⁻¹ * p E z w) = (p E x w - 1) / w := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ih, p_succ]
    field_simp
    ring

end DetStructures.CV
