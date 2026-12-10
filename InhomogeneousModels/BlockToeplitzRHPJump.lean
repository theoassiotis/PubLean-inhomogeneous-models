module

public import InhomogeneousModels.BlockToeplitzRHPCircle

/-! Actual one-sided Cauchy boundary limits and jump on a circle, proved by
finite division even when the numerator has repeated interior poles. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BlockToeplitzRHP

theorem inverseProduct_differentiableAt (nodes : List ℂ) {z : ℂ}
    (hz : ∀ b∈nodes,z≠b) : DifferentiableAt ℂ (inverseProduct nodes) z := by
  induction nodes with
  | nil => exact differentiableAt_const _
  | cons b bs ih =>
    exact ((differentiableAt_id.sub_const b).inv (sub_ne_zero.mpr (hz b List.mem_cons_self))).mul
      (ih (fun c hc => hz c (List.mem_cons_of_mem _ hc)))

theorem principalPart_differentiableAt (nodes : List ℂ) (F : ℂ → ℂ) {z : ℂ}
    (hz : ∀ b∈nodes,z≠b) : DifferentiableAt ℂ (principalPart nodes F) z := by
  induction nodes generalizing F with
  | nil => exact differentiableAt_const _
  | cons b bs ih =>
    exact (ih (dslope F b) (fun c hc => hz c (List.mem_cons_of_mem _ hc))).add
      ((inverseProduct_differentiableAt (b::bs) hz).const_mul (F b))

/-- The inside boundary value is the actual holomorphic quotient. -/
theorem cauchy_meromorphic_boundary_inside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (hU : Convex ℝ U) (ho : IsOpen U) (hball : closedBall c r⊆U)
    (nodes : List ℂ) (hn : ∀ b∈nodes,b∈ball c r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {z₀ : ℂ} (hz₀ : z₀∈sphere c r) :
    Tendsto (cauchy (circleContour c r hr) (fun s => F s*inverseProduct nodes s))
      (𝓝[ball c r] z₀) (𝓝 (quotient nodes F z₀)) := by
  have hq := quotient_differentiableOn ho nodes (fun b hb => hball (ball_subset_closedBall (hn b hb))) hF
  have hc : ContinuousAt (quotient nodes F) z₀ :=
    (hq.differentiableAt (ho.mem_nhds (hball (sphere_subset_closedBall hz₀)))).continuousAt
  apply Tendsto.congr' ?_ (hc.tendsto.mono_left inf_le_left)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (cauchy_meromorphic_circle_inside hr hU ho hball nodes hn hF hz).symm

/-- The outside boundary value is the negative proper rational part. -/
theorem cauchy_meromorphic_boundary_outside {c : ℂ} {r : ℝ} (hr : 0<r) {U : Set ℂ}
    (ho : IsOpen U) (hball : closedBall c r⊆U) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈ball c r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {z₀ : ℂ} (hz₀ : z₀∈sphere c r) :
    Tendsto (cauchy (circleContour c r hr) (fun s => F s*inverseProduct nodes s))
      (𝓝[(closedBall c r)ᶜ] z₀) (𝓝 (-principalPart nodes F z₀)) := by
  have hzoff : ∀ b∈nodes,z₀≠b := by
    intro b hb he
    subst b
    have hs := mem_sphere.mp hz₀
    have hi := mem_ball.mp (hn z₀ hb)
    linarith
  have hc : ContinuousAt (fun z => -principalPart nodes F z) z₀ :=
    (principalPart_differentiableAt nodes F hzoff).continuousAt.neg
  apply Tendsto.congr' ?_ (hc.tendsto.mono_left inf_le_left)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (cauchy_meromorphic_circle_outside hr ho hball nodes hn hF hz).symm

/-- Exact scalar jump of the two constructed boundary values. Together with
the preceding actual limits this is a checked Plemelj formula for all finite
rate-pole inputs, with multiplicities. -/
theorem cauchy_meromorphic_boundary_jump {c : ℂ} {r : ℝ} (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈ball c r) (F : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀∈sphere c r) :
    quotient nodes F z₀-(-principalPart nodes F z₀)=F z₀*inverseProduct nodes z₀ := by
  have hzoff : ∀ b∈nodes,z₀≠b := by
    intro b hb he
    subst b
    have hs := mem_sphere.mp hz₀
    have hi := mem_ball.mp (hn z₀ hb)
    linarith
  rw [division_identity nodes F hzoff]
  ring

end InhomogeneousModels.BlockToeplitzRHP
