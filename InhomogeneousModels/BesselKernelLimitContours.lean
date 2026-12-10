module

public import InhomogeneousModels.BesselKernelLimitBridge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! The nested-circle invariance in source Remark 2.21. The essential
singularity at zero is retained: Cauchy--Goursat is applied only on annuli. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology Interval
open Filter Set MeasureTheory Complex
namespace InhomogeneousModels
namespace BesselKernelLimit

/-- Parametrized form of the normalized double-circle integral. -/
theorem doubleCircle_param (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (F : ℂ × ℂ → ℂ) :
    doubleContourIntegral (circleContour 0 r hr) (circleContour 0 R hR) F =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 r) θ * deriv (circleMap 0 R) φ *
          F (circleMap 0 r θ, circleMap 0 R φ)) / twoPiI ^ 2 := by
  unfold doubleContourIntegral
  rw [circleContour_integral]
  simp_rw [circleContour_integral]
  unfold circleIntegral
  simp only [smul_eq_mul]
  have he (θ : ℝ) : deriv (circleMap 0 r) θ *
      ((∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 R) φ *
        F (circleMap 0 r θ, circleMap 0 R φ)) / twoPiI) =
      (∫ φ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r) θ * deriv (circleMap 0 R) φ *
        F (circleMap 0 r θ, circleMap 0 R φ)) / twoPiI := by
    rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro φ _
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, div_div, pow_two]

/-- Fubini for the actual normalized circle contours. Continuity on their
compact product trace supplies the required absolute integrability. -/
theorem doubleCircle_swap (r R : ℝ) (hr : 0 < r) (hR : 0 < R) {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) R)) :
    doubleContourIntegral (circleContour 0 r hr) (circleContour 0 R hR) F =
      doubleContourIntegral (circleContour 0 R hR) (circleContour 0 r hr) (F ∘ Prod.swap) := by
  rw [doubleCircle_param, doubleCircle_param]
  congr 1
  let G (θ φ : ℝ) : ℂ := deriv (circleMap 0 r) θ * deriv (circleMap 0 R) φ *
    F (circleMap 0 r θ, circleMap 0 R φ)
  have hcomp : Continuous (fun p : ℝ × ℝ => F (circleMap 0 r p.1, circleMap 0 R p.2)) := by
    exact hF.comp_continuous (by fun_prop) (fun _ =>
      ⟨circleMap_mem_sphere 0 hr.le _, circleMap_mem_sphere 0 hR.le _⟩)
  have hG : Continuous (Function.uncurry G) := by
    dsimp only [Function.uncurry, G]
    have hdz : Continuous (fun p : ℝ × ℝ => deriv (circleMap 0 r) p.1) := by
      simp only [deriv_circleMap]
      fun_prop
    have hdv : Continuous (fun p : ℝ × ℝ => deriv (circleMap 0 R) p.2) := by
      simp only [deriv_circleMap]
      fun_prop
    exact (hdz.mul hdv).mul hcomp
  have hint : IntegrableOn (Function.uncurry G)
      (Set.uIoc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIoc (0 : ℝ) (2 * Real.pi)) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hh := MeasureTheory.intervalIntegral_intervalIntegral_swap hint
  change (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, G θ φ) = _
  rw [hh]
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp [G, Function.comp_def, Prod.swap]
  ring

/-- Normalized Cauchy--Goursat on an annulus, with differentiability on its
whole closed annulus supplied explicitly. -/
theorem circleContour_integral_eq_annulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {f : ℂ → ℂ} (hf : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ f z) :
    (circleContour 0 R (hr.trans_le hrR)).integral f = (circleContour 0 r hr).integral f := by
  rw [circleContour_integral, circleContour_integral]
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR Set.countable_empty
  · intro z hz
    apply (hf z ?_ ?_).continuousAt.continuousWithinAt
    · have hh : ¬ ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
      linarith
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  · intro z hz
    apply hf z
    · have hh : ¬ ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1.2
      linarith
    · have hh : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.1
      exact hh.le

/-- The two possible poles are the origin and the other contour variable. -/
theorem differentiableAt_limitingDensity_left (ζ ā : ℝ) (x y : ℤ) {z v : ℂ}
    (hz : z ≠ 0) (hvz : v - z ≠ 0) :
    DifferentiableAt ℂ (fun w => limitingDensity ζ ā x y (w, v)) z := by
  unfold limitingDensity
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ x) z :=
    differentiableAt_id.zpow (Or.inl hz)
  exact ((hp.div_const (v ^ (y + 1))).mul
    (((differentiableAt_id.inv hz).sub_const v⁻¹).add
      (((differentiableAt_const v).sub differentiableAt_id).mul_const ((ζ * ā : ℝ) : ℂ))).cexp).div
        ((differentiableAt_const v).sub differentiableAt_id) hvz

theorem differentiableAt_limitingDensity_right (ζ ā : ℝ) (x y : ℤ) {z v : ℂ}
    (hv : v ≠ 0) (hvz : v - z ≠ 0) :
    DifferentiableAt ℂ (fun w => limitingDensity ζ ā x y (z, w)) v := by
  unfold limitingDensity
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ (y + 1)) v :=
    differentiableAt_id.zpow (Or.inl hv)
  exact (((differentiableAt_const (z ^ x)).div hp (zpow_ne_zero _ hv)).mul
    ((((differentiableAt_const z⁻¹).sub (differentiableAt_id.inv hv)).add
      ((differentiableAt_id.sub_const z).mul_const ((ζ * ā : ℝ) : ℂ))).cexp)).div
        (differentiableAt_id.sub_const z) hvz

theorem continuousOn_limitingDensity_circles (ζ ā : ℝ) (x y : ℤ)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContinuousOn (limitingDensity ζ ā x y) (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) R) := by
  let S := Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) R
  have hz : ∀ zv ∈ S, zv.1 ≠ 0 := by
    intro zv h he
    have hn : ‖zv.1‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using h.1
    simp [he] at hn
    linarith
  have hv : ∀ zv ∈ S, zv.2 ≠ 0 := by
    intro zv h he
    have hn : ‖zv.2‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using h.2
    simp [he] at hn
    linarith
  have hd : ∀ zv ∈ S, zv.2 - zv.1 ≠ 0 := by
    intro zv h he
    have hn : ‖zv.1‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using h.1
    have hm : ‖zv.2‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using h.2
    have := congrArg norm (sub_eq_zero.mp he)
    linarith
  unfold limitingDensity
  exact (((continuous_fst.continuousOn.zpow₀ x (fun _ h => Or.inl (hz _ h))).div
    (continuous_snd.continuousOn.zpow₀ (y + 1) (fun _ h => Or.inl (hv _ h)))
      (fun _ h => zpow_ne_zero _ (hv _ h))).mul
      (Complex.continuous_exp.comp_continuousOn
        (((continuous_fst.continuousOn.inv₀ hz).sub (continuous_snd.continuousOn.inv₀ hv)).add
          ((continuous_snd.continuousOn.sub continuous_fst.continuousOn).mul_const _)))).div
      (continuous_snd.continuousOn.sub continuous_fst.continuousOn) hd

/-- Moving the outer variable through a pole-free annulus leaves its integral unchanged. -/
theorem limitingDensity_right_circle_eq (ζ ā : ℝ) (x y : ℤ) (z : ℂ)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (hzR : ‖z‖ < R) (hzS : ‖z‖ < S) :
    (circleContour 0 R hR).integral (fun v => limitingDensity ζ ā x y (z, v)) =
      (circleContour 0 S hS).integral (fun v => limitingDensity ζ ā x y (z, v)) := by
  have aux {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (hrT : r ≤ T) (hzr : ‖z‖ < r) :
      (circleContour 0 T hT).integral (fun v => limitingDensity ζ ā x y (z, v)) =
        (circleContour 0 r hr).integral (fun v => limitingDensity ζ ā x y (z, v)) := by
    apply circleContour_integral_eq_annulus hr hrT
    intro v hrv _
    apply differentiableAt_limitingDensity_right
    · exact norm_pos_iff.mp (hr.trans_le hrv)
    · intro he
      have hn := congrArg norm (sub_eq_zero.mp he)
      linarith
  rcases le_total R S with h | h
  · exact (aux hR hS h hzR).symm
  · exact aux hS hR h hzS

/-- Moving the inner variable through a pole-free annulus leaves its integral unchanged. -/
theorem limitingDensity_left_circle_eq (ζ ā : ℝ) (x y : ℤ) (v : ℂ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrv : r < ‖v‖) (hsv : s < ‖v‖) :
    (circleContour 0 r hr).integral (fun z => limitingDensity ζ ā x y (z, v)) =
      (circleContour 0 s hs).integral (fun z => limitingDensity ζ ā x y (z, v)) := by
  have aux {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (hrT : r ≤ T) (hTv : T < ‖v‖) :
      (circleContour 0 T hT).integral (fun z => limitingDensity ζ ā x y (z, v)) =
        (circleContour 0 r hr).integral (fun z => limitingDensity ζ ā x y (z, v)) := by
    apply circleContour_integral_eq_annulus hr hrT
    intro z hrz hzT
    apply differentiableAt_limitingDensity_left
    · exact norm_pos_iff.mp (hr.trans_le hrz)
    · intro he
      have hn := congrArg norm (sub_eq_zero.mp he)
      linarith
  rcases le_total r s with h | h
  · exact (aux hr hs h hsv).symm
  · exact aux hs hr h hrv

/-- Outer-circle deformation with the inner circle fixed. -/
theorem limitingDoubleIntegral_right_eq (ζ ā : ℝ) (x y : ℤ) {r R S : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hS : 0 < S) (hrR : r < R) (hrS : r < S) :
    doubleContourIntegral (circleContour 0 r hr) (circleContour 0 R hR) (limitingDensity ζ ā x y) =
      doubleContourIntegral (circleContour 0 r hr) (circleContour 0 S hS) (limitingDensity ζ ā x y) := by
  apply Contour.integral_congr
  intro z hz
  have hn : ‖z‖ = r := by simpa only [circleContour_trace, Metric.mem_sphere, dist_zero_right] using hz
  exact limitingDensity_right_circle_eq ζ ā x y z hR hS (by rwa [hn]) (by rwa [hn])

/-- Inner-circle deformation, after justified Fubini, with the outer circle fixed. -/
theorem limitingDoubleIntegral_left_eq (ζ ā : ℝ) (x y : ℤ) {r s R : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hrR : r < R) (hsR : s < R) :
    doubleContourIntegral (circleContour 0 r hr) (circleContour 0 R hR) (limitingDensity ζ ā x y) =
      doubleContourIntegral (circleContour 0 s hs) (circleContour 0 R hR) (limitingDensity ζ ā x y) := by
  rw [doubleCircle_swap r R hr hR (continuousOn_limitingDensity_circles ζ ā x y hr hrR),
    doubleCircle_swap s R hs hR (continuousOn_limitingDensity_circles ζ ā x y hs hsR)]
  apply Contour.integral_congr
  intro v hv
  have hn : ‖v‖ = R := by simpa only [circleContour_trace, Metric.mem_sphere, dist_zero_right] using hv
  exact limitingDensity_left_circle_eq ζ ā x y v hr hs (by rwa [hn]) (by rwa [hn])

/-- Remark 2.21: all strictly nested positive circles give exactly the same
literal kernel. The comparison uses a common larger outer circle. -/
theorem limitingDoubleIntegral_nestedCircle_eq (ζ ā : ℝ) (x y : ℤ) {r R s S : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hs : 0 < s) (hS : 0 < S) (hrR : r < R) (hsS : s < S) :
    doubleContourIntegral (circleContour 0 r hr) (circleContour 0 R hR) (limitingDensity ζ ā x y) =
      doubleContourIntegral (circleContour 0 s hs) (circleContour 0 S hS) (limitingDensity ζ ā x y) := by
  let T := max R S + 1
  have hRT : R < T := by dsimp [T]; linarith [le_max_left R S]
  have hST : S < T := by dsimp [T]; linarith [le_max_right R S]
  have hT : 0 < T := hR.trans hRT
  calc
    _ = doubleContourIntegral (circleContour 0 r hr) (circleContour 0 T hT) (limitingDensity ζ ā x y) :=
      limitingDoubleIntegral_right_eq ζ ā x y hr hR hT hrR (hrR.trans hRT)
    _ = doubleContourIntegral (circleContour 0 s hs) (circleContour 0 T hT) (limitingDensity ζ ā x y) :=
      limitingDoubleIntegral_left_eq ζ ā x y hr hs hT (hrR.trans hRT) (hsS.trans hST)
    _ = _ := limitingDoubleIntegral_right_eq ζ ā x y hs hT hS (hsS.trans hST) hsS

/-- The kernel defining the Bessel law may use any `0 < inner < outer`. -/
theorem limitingIntegral_nestedCircle (ζ ā : ℝ) (x y : ℤ) {inner outer : ℝ}
    (hi : 0 < inner) (hio : inner < outer) :
    limitingIntegral ζ ā x y = doubleContourIntegral
      (circleContour 0 inner hi) (circleContour 0 outer (hi.trans hio)) (limitingDensity ζ ā x y) := by
  exact limitingDoubleIntegral_nestedCircle_eq ζ ā x y (by norm_num) (by norm_num) hi
    (hi.trans hio) (by norm_num) hio

end BesselKernelLimit
end InhomogeneousModels
