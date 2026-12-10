module

public import InhomogeneousModels.BlockToeplitzRHPCauchy

/-! Constructive inside/outside formulas on an actual circle. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace InhomogeneousModels.BlockToeplitzRHP

theorem cauchy_circle_inside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (hU : Convex ℝ U) (ho : IsOpen U) (hball : closedBall c r⊆U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) {z : ℂ} (hz : z∈ball c r) :
    cauchy (circleContour c r hr) F z=F z := by
  exact (circleContour c r hr).integral_mul_inv_sub hU ho
    (by simpa using sphere_subset_closedBall.trans hball)
    (by simpa using hz) (hball (ball_subset_closedBall hz)) hF

theorem cauchy_circle_outside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (hball : closedBall c r⊆U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {z : ℂ} (hz : z∉closedBall c r) : cauchy (circleContour c r hr) F z=0 := by
  have hD : DifferentiableOn ℂ (fun s => F s*(s-z)⁻¹) (closedBall c r) :=
    (hF.mono hball).mul ((differentiableOn_id.sub_const z).inv (fun s hs =>
      sub_ne_zero.mpr (fun he => hz (he ▸ hs))))
  have he := (hD.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  rw [cauchy,circleContour_integral,he,zero_div]

theorem cauchy_division (C : Contour) (nodes : List ℂ) (F : ℂ → ℂ)
    (hn : ∀ b∈nodes,b∉C.trace) (z : ℂ) :
    cauchy C (fun s => F s*inverseProduct nodes s) z=
      cauchy C (fun s => quotient nodes F s+principalPart nodes F s) z := by
  apply C.integral_congr
  intro s hs
  change (F s*inverseProduct nodes s)*(s-z)⁻¹=(quotient nodes F s+principalPart nodes F s)*(s-z)⁻¹
  rw [division_identity nodes F (fun b hb he => hn b hb (he ▸ hs))]

/-- The actual meromorphic Cauchy integral is the holomorphic divided
quotient everywhere inside the circle, including at repeated rate poles. -/
theorem cauchy_meromorphic_circle_inside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (hU : Convex ℝ U) (ho : IsOpen U) (hball : closedBall c r⊆U)
    (nodes : List ℂ) (hn : ∀ b∈nodes,b∈ball c r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {z : ℂ} (hz : z∈ball c r) :
    cauchy (circleContour c r hr) (fun s => F s*inverseProduct nodes s) z=quotient nodes F z := by
  let C := circleContour c r hr
  have hni : ∀ b∈nodes,b∈C.inside := by simpa only [C,circleContour_inside] using hn
  have hq := quotient_differentiableOn ho nodes (fun b hb => hball (ball_subset_closedBall (hn b hb))) hF
  have hct : C.trace⊆U := by simpa only [C,circleContour_trace] using sphere_subset_closedBall.trans hball
  rw [cauchy_division C nodes F (fun b hb => (hni b hb).1),
    cauchy_add C _ _ (hq.continuousOn.mono hct)
      (principalPart_continuousOn C nodes F (fun b hb => (hni b hb).1))
      (show z∉C.trace from (by simpa only [C,circleContour_inside] using hz : z∈C.inside).1),
    cauchy_circle_inside hr hU ho hball hq hz,principalPart_cauchy_inside C nodes hni F (by simpa only [C,circleContour_inside] using hz),add_zero]

/-- The actual outside Cauchy integral is a proper rational function of z;
its formula is global on the exterior, beyond the numerator's domain. -/
theorem cauchy_meromorphic_circle_outside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (ho : IsOpen U) (hball : closedBall c r⊆U) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈ball c r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {z : ℂ} (hz : z∉closedBall c r) :
    cauchy (circleContour c r hr) (fun s => F s*inverseProduct nodes s) z=-principalPart nodes F z := by
  let C := circleContour c r hr
  have hni : ∀ b∈nodes,b∈C.inside := by simpa only [C,circleContour_inside] using hn
  have hq := quotient_differentiableOn ho nodes (fun b hb => hball (ball_subset_closedBall (hn b hb))) hF
  have hct : C.trace⊆U := by simpa only [C,circleContour_trace] using sphere_subset_closedBall.trans hball
  have hzo : z∈C.outside := by
    change z∈(circleContour c r hr).outside
    rw [circleContour_outside]
    exact hz
  rw [cauchy_division C nodes F (fun b hb => (hni b hb).1),
    cauchy_add C _ _ (hq.continuousOn.mono hct)
      (principalPart_continuousOn C nodes F (fun b hb => (hni b hb).1)) hzo.1,
    cauchy_circle_outside hr hball hq hz,principalPart_cauchy_outside C nodes hni F hzo,zero_add]

end InhomogeneousModels.BlockToeplitzRHP
