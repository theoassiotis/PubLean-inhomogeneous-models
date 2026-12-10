module

public import InhomogeneousModels.BesselKernelLimitIntegral
public import InhomogeneousModels.ContinuousRowCorrelations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The exact circular Möbius change of variables in Section 14. The map
`w=c-q/z` reverses the circle orientation; the minus sign below is retained
explicitly and cancels only after both contour integrals are transformed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology Interval
open Filter Set MeasureTheory Complex
namespace InhomogeneousModels
namespace BesselKernelLimit

private theorem deriv_circleMap_eq (c : ℂ) (r θ : ℝ) :
    deriv (circleMap c r) θ = (circleMap c r θ - c) * Complex.I := by
  simp only [deriv_circleMap, circleMap]
  ring

/-- The inversion reverses the circular angle, including its phase π. -/
theorem mobius_circleMap (c : ℂ) (q r θ : ℝ) :
    c - (q : ℂ) / circleMap 0 r θ = circleMap c (q / r) (Real.pi - θ) := by
  simp only [circleMap, zero_add, Complex.ofReal_div, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- Exact circle-integral substitution for `w=c-q/z`. No analyticity or
integrability hypothesis is hidden in this parametrized identity. -/
theorem circleIntegral_mobius (c : ℂ) (q r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) :
    (∮ z in C(0, r), (q : ℂ) / z ^ 2 * f (c - (q : ℂ) / z)) =
      -(∮ w in C(c, q / r), f w) := by
  let g (θ : ℝ) : ℂ := (circleMap c (q / r) θ - c) * Complex.I * f (circleMap c (q / r) θ)
  have hp : Function.Periodic g (2 * Real.pi) :=
    (periodic_circleMap c (q / r)).comp (fun w => (w - c) * Complex.I * f w)
  have he (θ : ℝ) : deriv (circleMap 0 r) θ *
      ((q : ℂ) / circleMap 0 r θ ^ 2 * f (c - (q : ℂ) / circleMap 0 r θ)) = -g (Real.pi - θ) := by
    have hz : circleMap 0 r θ ≠ 0 := by
      have hn := norm_circleMap_zero r θ
      intro hh
      rw [hh, norm_zero, abs_of_pos hr] at hn
      linarith
    dsimp only [g]
    rw [← mobius_circleMap c q r θ]
    simp only [deriv_circleMap_eq, sub_zero]
    field_simp
    ring
  unfold circleIntegral
  simp only [smul_eq_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  have hh := hp.intervalIntegral_add_eq (Real.pi - 2 * Real.pi) 0
  simp only [sub_add_cancel, zero_add] at hh
  simp only [sub_zero]
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (congrArg (fun z : ℂ => z * f (circleMap c (q / r) θ)) (deriv_circleMap_eq c (q / r) θ)).symm

/-- Normalized version of the exact Möbius substitution. -/
theorem contourIntegral_mobius (c : ℂ) (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (f : ℂ → ℂ) :
    (circleContour c (q / r) (div_pos hq hr)).integral f =
      -(circleContour 0 r hr).integral (fun z => (q : ℂ) / z ^ 2 * f (c - (q : ℂ) / z)) := by
  rw [circleContour_integral, circleContour_integral, circleIntegral_mobius c q r hr]
  simp only [neg_div, neg_neg]

private theorem contour_integral_neg (C : Contour) (f : ℂ → ℂ) :
    C.integral (fun z => -f z) = -C.integral f := by
  simpa only [neg_one_mul] using C.integral_const_mul (-1) f

/-- Both exact orientation reversals cancel in the double integral. This
is the complete `w=1-q/z`, `u=1-q/v` substitution of Section 14. -/
theorem doubleContourIntegral_mobius (q : ℝ) (hq : 0 < q) (F : ℂ × ℂ → ℂ) :
    doubleContourIntegral (circleContour 1 q hq) (circleContour 1 (q / 2) (by positivity)) F =
      doubleContourIntegral zContour vContour (fun zv =>
        ((q : ℂ) / zv.1 ^ 2) * ((q : ℂ) / zv.2 ^ 2) *
          F (1 - (q : ℂ) / zv.1, 1 - (q : ℂ) / zv.2)) := by
  have ho (f : ℂ → ℂ) : (circleContour 1 q hq).integral f =
      -zContour.integral (fun z => (q : ℂ) / z ^ 2 * f (1 - (q : ℂ) / z)) := by
    simpa only [div_one, zContour] using contourIntegral_mobius 1 q 1 hq (by norm_num) f
  have hi (f : ℂ → ℂ) : (circleContour 1 (q / 2) (by positivity)).integral f =
      -vContour.integral (fun v => (q : ℂ) / v ^ 2 * f (1 - (q : ℂ) / v)) :=
    contourIntegral_mobius 1 q 2 hq (by norm_num) f
  unfold doubleContourIntegral
  rw [ho]
  have he (z : ℂ) : (q : ℂ) / z ^ 2 *
      (circleContour 1 (q / 2) (by positivity)).integral (fun u => F (1 - (q : ℂ) / z, u)) =
      -vContour.integral (fun v => ((q : ℂ) / z ^ 2) * ((q : ℂ) / v ^ 2) *
        F (1 - (q : ℂ) / z, 1 - (q : ℂ) / v)) := by
    rw [hi]
    have hf : (fun v => ((q : ℂ) / z ^ 2) * ((q : ℂ) / v ^ 2) *
        F (1 - (q : ℂ) / z, 1 - (q : ℂ) / v)) =
        (fun v => ((q : ℂ) / z ^ 2) * (((q : ℂ) / v ^ 2) *
          F (1 - (q : ℂ) / z, 1 - (q : ℂ) / v))) := by funext v; ring
    rw [hf, vContour.integral_const_mul]
    ring
  simp_rw [he]
  rw [contour_integral_neg, neg_neg]

end BesselKernelLimit
end InhomogeneousModels
