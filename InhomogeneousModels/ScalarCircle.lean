module

public import InhomogeneousModels.Scalar
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric Complex
open scoped Topology Interval
namespace InhomogeneousModels

/-- The unit-time, positively oriented parametrization of a circle. -/
def circleCurve (c : ℂ) (r : ℝ) (t : ℝ) : ℂ := circleMap c r (2 * Real.pi * t)

theorem circleCurve_contDiff (c : ℂ) (r : ℝ) : ContDiff ℝ 1 (circleCurve c r) :=
  (contDiff_circleMap c r).comp (contDiff_const.mul contDiff_id)

theorem circleCurve_deriv (c : ℂ) (r t : ℝ) :
    deriv (circleCurve c r) t = deriv (circleMap c r) (2 * Real.pi * t) * (2 * Real.pi : ℝ) := by
  have h := (hasDerivAt_circleMap c r (2 * Real.pi * t)).scomp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  convert h.deriv using 1
  · rfl
  · simp only [mul_one, deriv_circleMap, Complex.real_smul]
    ring

theorem circleCurve_image (c : ℂ) (r : ℝ) (hr : 0 < r) :
    circleCurve c r '' Icc 0 1 = sphere c r := by
  apply Subset.antisymm
  · rintro z ⟨t, ht, rfl⟩
    exact circleMap_mem_sphere c hr.le _
  · intro z hz
    have hz' : z ∈ circleMap c r '' Ioc 0 (2 * Real.pi) := by
      simpa only [image_circleMap_Ioc, abs_of_pos hr] using hz
    obtain ⟨θ, hθ, hθz⟩ := hz'
    refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ.1.le Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr hθ.2⟩, ?_⟩
    simpa only [circleCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne'] using hθz

                                                                                
theorem circleCurve_lineIntegral (c : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    lineIntegral (circleCurve c r) f = ∮ z in C(c, r), f z := by
  unfold lineIntegral circleIntegral
  simp_rw [circleCurve_deriv]
  have heq : (fun t => f (circleCurve c r t) *
      (deriv (circleMap c r) (2 * Real.pi * t) * (2 * Real.pi : ℝ))) =
      (fun t => (2 * Real.pi : ℝ) •
        (deriv (circleMap c r) (2 * Real.pi * t) • f (circleMap c r (2 * Real.pi * t)))) := by
    funext t
    simp only [circleCurve, smul_eq_mul, Complex.real_smul]
    ring
  rw [heq, intervalIntegral.integral_smul]
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left
      (fun θ => deriv (circleMap c r) θ • f (circleMap c r θ))
      (a := 0) (b := 1) (2 * Real.pi))

private theorem circleCurve_winding_inside (c : ℂ) (r : ℝ) {z : ℂ} (hz : z ∈ ball c r) :
    winding (circleCurve c r) z = 1 := by
  unfold winding
  rw [circleCurve_lineIntegral, circleIntegral.integral_sub_inv_of_mem_ball hz]
  exact div_self (by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

private theorem circleCurve_winding_outside (c : ℂ) (r : ℝ) (hr : 0 < r) {z : ℂ}
    (hz : z ∉ closedBall c r) : winding (circleCurve c r) z = 0 := by
  unfold winding
  rw [circleCurve_lineIntegral]
  have hn (w : ℂ) (hw : w ∈ closedBall c r) : w - z ≠ 0 :=
    sub_ne_zero.mpr (fun he => hz (he ▸ hw))
  have hc : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (closedBall c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hn
  have hd (w : ℂ) (hw : w ∈ ball c r \ (∅ : Set ℂ)) :
      DifferentiableAt ℂ (fun w => (w - z)⁻¹) w :=
    (differentiableAt_id.sub_const z).inv (hn w (ball_subset_closedBall hw.1))
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    Set.countable_empty hc hd, zero_div]

/-- A circle is an actual positively oriented piecewise smooth contour. -/
def circleContour (c : ℂ) (r : ℝ) (hr : 0 < r) : Contour where
  curve := circleCurve c r
  closed := by
    change circleMap c r (2 * Real.pi * 0) = circleMap c r (2 * Real.pi * 1)
    simpa only [mul_zero, mul_one, zero_add] using (periodic_circleMap c r 0).symm
  simple := by
    intro s hs t ht hst
    have h := injOn_circleMap_of_abs_sub_le' hr.ne'
      (c := c) (a := 0) (b := 2 * Real.pi) (by linarith)
      (show 2 * Real.pi * s ∈ Ico 0 (2 * Real.pi) by
        exact ⟨mul_nonneg Real.two_pi_pos.le hs.1,
          by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 Real.two_pi_pos⟩)
      (show 2 * Real.pi * t ∈ Ico 0 (2 * Real.pi) by
        exact ⟨mul_nonneg Real.two_pi_pos.le ht.1,
          by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos⟩) hst
    exact (mul_left_cancel₀ Real.two_pi_pos.ne' h)
  continuousOn := (circleCurve_contDiff c r).continuous.continuousOn
  segments := 1
  cuts := fun i => i.val
  cutsStrict := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact Nat.cast_lt.mpr hij
  firstCut := by norm_num
  lastCut := by norm_num
  smooth := by
    intro i
    exact (circleCurve_contDiff c r).contDiffOn
  positive := by
    intro z hz
    rw [circleCurve_image c r hr] at hz
    by_cases hin : z ∈ ball c r
    · exact Or.inr (circleCurve_winding_inside c r hin)
    · apply Or.inl
      apply circleCurve_winding_outside c r hr
      simp only [mem_closedBall, mem_ball, mem_sphere] at hz hin ⊢
      exact not_le.mpr (lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hz))
  enclosesPoint := by
    refine ⟨c, ?_, circleCurve_winding_inside c r (mem_ball_self hr)⟩
    rw [circleCurve_image c r hr]
    simpa only [mem_sphere, dist_self] using hr.ne

@[simp] theorem circleContour_trace (c : ℂ) (r : ℝ) (hr : 0 < r) :
    (circleContour c r hr).trace = sphere c r := circleCurve_image c r hr

theorem circleContour_integral (c : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) :
    (circleContour c r hr).integral f = (∮ z in C(c, r), f z) / twoPiI := by
  exact congrArg (· / twoPiI) (circleCurve_lineIntegral c r f)

@[simp] theorem circleContour_inside (c : ℂ) (r : ℝ) (hr : 0 < r) :
    (circleContour c r hr).inside = ball c r := by
  ext z
  change (z ∉ (circleContour c r hr).trace ∧ winding (circleCurve c r) z = 1) ↔ _
  rw [circleContour_trace]
  constructor
  · rintro ⟨hs, hw⟩
    by_contra hb
    have hz : z ∉ closedBall c r := by
      simp only [mem_sphere] at hs
      simp only [mem_ball] at hb
      exact not_le.mpr (lt_of_le_of_ne (not_lt.mp hb) (Ne.symm hs))
    rw [circleCurve_winding_outside c r hr hz] at hw
    norm_num at hw
  · intro hb
    exact ⟨fun hs => (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hs),
      circleCurve_winding_inside c r hb⟩

@[simp] theorem circleContour_outside (c : ℂ) (r : ℝ) (hr : 0 < r) :
    (circleContour c r hr).outside = (closedBall c r)ᶜ := by
  ext z
  change (z ∉ (circleContour c r hr).trace ∧ winding (circleCurve c r) z = 0) ↔
    z ∉ closedBall c r
  rw [circleContour_trace]
  constructor
  · rintro ⟨hs, hw⟩ hb
    have hz : z ∈ ball c r :=
      lt_of_le_of_ne (mem_closedBall.mp hb) (by simpa only [mem_sphere] using hs)
    rw [circleCurve_winding_inside c r hz] at hw
    norm_num at hw
  · intro hb
    exact ⟨fun hs => hb (sphere_subset_closedBall hs), circleCurve_winding_outside c r hr hb⟩

end InhomogeneousModels
