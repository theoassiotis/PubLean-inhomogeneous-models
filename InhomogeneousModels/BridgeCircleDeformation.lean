module

public import InhomogeneousModels.BesselKernelLimitContours
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The literal circular substitutions and deformations in the proof of
Theorem 13.7. The first variable in the iterated integral is the outer
variable, as in the source's `dz dw` convention. -/
@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology
open Set MeasureTheory Complex Metric Filter

namespace InhomogeneousModels.BridgeCircle

open BesselKernelLimit (doubleContourIntegral doubleCircle_swap circleContour_integral_eq_annulus)

/-- The substitution `w = c - z` rotates the circle by a half-period
and contributes the complex differential `dw = -dz`. -/
theorem circleIntegral_reflect (c : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    (∮ w in C(c, r), f w) = -(∮ z in C(0, r), f (c-z)) := by
  let g (θ : ℝ) : ℂ := circleMap 0 r θ * Complex.I * f (c-circleMap 0 r θ)
  have hg : Function.Periodic g (2*Real.pi) :=
    (periodic_circleMap 0 r).comp (fun w => w * Complex.I * f (c-w))
  have hphase (θ : ℝ) : circleMap 0 r (θ+Real.pi) = -circleMap 0 r θ := by
    rw [← circleMap_neg_radius]
    simp [circleMap]
  have hparam (θ : ℝ) : circleMap c r θ = c + circleMap 0 r θ := by
    simp [circleMap]
  have h (θ : ℝ) : deriv (circleMap c r) θ * f (circleMap c r θ) = -g (θ+Real.pi) := by
    simp only [g, deriv_circleMap, hphase, hparam, sub_neg_eq_add, neg_mul, neg_neg]
  unfold circleIntegral
  simp only [smul_eq_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right, zero_add,
    add_comm (2*Real.pi) Real.pi]
  simpa only [g, zero_add, deriv_circleMap] using
    congrArg Neg.neg (hg.intervalIntegral_add_eq Real.pi 0)

/-- Exact normalized version, in particular at the source circle `c=r=1`. -/
theorem circleContour_integral_reflect (c : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) :
    (circleContour c r hr).integral f = -(circleContour 0 r hr).integral (fun z => f (c-z)) := by
  rw [circleContour_integral, circleContour_integral, circleIntegral_reflect, neg_div]

private theorem contour_integral_neg (C : Contour) (f : ℂ → ℂ) :
    C.integral (fun z => -f z) = -C.integral f := by
  simpa only [neg_one_mul] using C.integral_const_mul (-1) f

/-- Apply `w = c - w'` and `z = c - z'` to both contour variables.
Their differential signs cancel. -/
theorem doubleContourIntegral_reflect (c : ℂ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (F : ℂ × ℂ → ℂ) :
    doubleContourIntegral (circleContour c R hR) (circleContour c r hr) F =
      doubleContourIntegral (circleContour 0 R hR) (circleContour 0 r hr)
        (fun wz => F (c-wz.1, c-wz.2)) := by
  unfold doubleContourIntegral
  rw [circleContour_integral_reflect c R hR]
  simp_rw [circleContour_integral_reflect c r hr]
  rw [contour_integral_neg, neg_neg]

/-- Moving the inner circle through a closed annulus. The outer circle
remains fixed, and no exchange of the order of integration is required. -/
theorem doubleContourIntegral_inner_deform {R r s : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hsr : s ≤ r) {F : ℂ × ℂ → ℂ}
    (hz : ∀ w ∈ sphere (0 : ℂ) R, ∀ z : ℂ, s ≤ ‖z‖ → ‖z‖ ≤ r →
      DifferentiableAt ℂ (fun x => F (w,x)) z) :
    doubleContourIntegral (circleContour 0 R hR) (circleContour 0 r (hs.trans_le hsr)) F =
      doubleContourIntegral (circleContour 0 R hR) (circleContour 0 s hs) F := by
  unfold doubleContourIntegral
  apply Contour.integral_congr
  intro w hw
  rw [circleContour_trace] at hw
  exact circleContour_integral_eq_annulus hs hsr (hz w hw)

/-- Moving the outer circle through a closed annulus. Fubini is justified
on the two compact product traces. The final integral has the original
orientation and order. -/
theorem doubleContourIntegral_outer_deform {R S r : ℝ}
    (hR : 0 < R) (hRS : R ≤ S) (hr : 0 < r) {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F (sphere (0 : ℂ) R ×ˢ sphere (0 : ℂ) r))
    (hF' : ContinuousOn F (sphere (0 : ℂ) S ×ˢ sphere (0 : ℂ) r))
    (hw : ∀ z ∈ sphere (0 : ℂ) r, ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ S →
      DifferentiableAt ℂ (fun x => F (x,z)) w) :
    doubleContourIntegral (circleContour 0 R hR) (circleContour 0 r hr) F =
      doubleContourIntegral (circleContour 0 S (hR.trans_le hRS)) (circleContour 0 r hr) F := by
  rw [doubleCircle_swap R r hR hr hF, doubleCircle_swap S r (hR.trans_le hRS) hr hF']
  exact (doubleContourIntegral_inner_deform hr hR hRS hw).symm

/-- The source move from two unit circles to an inner `r` and outer `R`.
The original polynomial reproducing kernel is used during this deformation,
so the initial two circles are allowed to coincide. -/
theorem doubleContourIntegral_deform_unit {r R : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 ≤ R)
    {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) r))
    (hF' : ContinuousOn F (sphere (0 : ℂ) R ×ˢ sphere (0 : ℂ) r))
    (hz : ∀ w ∈ sphere (0 : ℂ) 1, ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 →
      DifferentiableAt ℂ (fun x => F (w,x)) z)
    (hw : ∀ z ∈ sphere (0 : ℂ) r, ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ R →
      DifferentiableAt ℂ (fun x => F (x,z)) w) :
    doubleContourIntegral (circleContour 0 1 (by norm_num)) (circleContour 0 1 (by norm_num)) F =
      doubleContourIntegral (circleContour 0 R (zero_lt_one.trans_le hR)) (circleContour 0 r hr) F :=
  (doubleContourIntegral_inner_deform zero_lt_one hr hr1 hz).trans
    (doubleContourIntegral_outer_deform zero_lt_one hR hr hF hF' hw)

/-- The (2\pi i) normalization removes the angular lengths and leaves
one radius in the integral norm bound. -/
theorem norm_circleContour_integral_le (c : ℂ) {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) :
    ‖(circleContour c r hr).integral f‖ ≤ r*M := by
  rw [circleContour_integral, div_eq_inv_mul]
  simpa [twoPiI, smul_eq_mul] using
    (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le h)

/-- A pointwise density error on the two fixed circles passes through both
normalized integrals, with exactly the two radii as the bound. -/
theorem norm_doubleContourIntegral_le {c d : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr : 0 < r) {F : ℂ × ℂ → ℂ}
    (h : ∀ w ∈ sphere c R, ∀ z ∈ sphere d r, ‖F (w,z)‖ ≤ M) :
    ‖doubleContourIntegral (circleContour c R hR) (circleContour d r hr) F‖ ≤ R*r*M := by
  rw [mul_assoc]
  exact norm_circleContour_integral_le c hR (fun w hw =>
    norm_circleContour_integral_le d hr (h w hw))

end InhomogeneousModels.BridgeCircle
