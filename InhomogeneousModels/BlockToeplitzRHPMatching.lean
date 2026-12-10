module

public import InhomogeneousModels.BridgeRHPCauchyAnnulus
public import Mathlib.Topology.ExtendFrom

/-! Matching one-sided circle traces determine a holomorphic function
vanishing at infinity. The proof uses the checked interior and exterior
Cauchy formulas at the same circle. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Filter Bornology Metric Complex
open scoped Topology
namespace InhomogeneousModels.BlockToeplitzRHP

theorem closure_exterior {c : ℂ} {r : ℝ} (hr : 0<r) :
    closure (closedBall c r)ᶜ=(ball c r)ᶜ := by
  rw [closure_compl,interior_closedBall c hr.ne']

private theorem centered_closedBall {c w : ℂ} {r : ℝ} :
    c+w∈closedBall c r ↔ w∈closedBall 0 r := by
  simp [mem_closedBall,dist_eq_norm]

private theorem centered_ball {c w : ℂ} {r : ℝ} :
    c+w∈ball c r ↔ w∈ball 0 r := by
  simp [mem_ball,dist_eq_norm]

private theorem centered_sphere {c w : ℂ} {r : ℝ} :
    c+w∈sphere c r ↔ w∈sphere 0 r := by
  simp

/-- If the two analytic pieces of a circular problem have the same
boundary values and the exterior tends to (b), both pieces equal (b).
This also provides the closed-circle equality by continuity. -/
theorem circle_eq_const_of_matching {c : ℂ} {r : ℝ} (hr : 0<r)
    {F G : ℂ → ℂ} (hF : ContinuousOn F (closedBall c r)) (hG : ContinuousOn G (ball c r)ᶜ)
    (hDF : DifferentiableOn ℂ F (ball c r)) (hDG : DifferentiableOn ℂ G (closedBall c r)ᶜ)
    (hFG : EqOn F G (sphere c r)) {b : ℂ}
    (hInf : Tendsto G (cobounded ℂ) (𝓝 b)) :
    EqOn F (fun _ => b) (closedBall c r) ∧ EqOn G (fun _ => b) (ball c r)ᶜ := by
  let inner : ℂ → ℂ := fun w => F (c+w)-b
  let outer : ℂ → ℂ := fun w => G (c+w)-b
  have hFic : ContinuousOn inner (closedBall 0 r) :=
    (hF.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hw => centered_closedBall.mpr hw)).sub continuousOn_const
  have hFoc : ContinuousOn outer (ball 0 r)ᶜ :=
    (hG.comp (continuous_const.add continuous_id).continuousOn
      (show MapsTo (fun w : ℂ => c+w) (ball 0 r)ᶜ (ball c r)ᶜ from
        fun _ hw hcw => hw (centered_ball.mp hcw))).sub continuousOn_const
  have hFid : ∀ w∈ball (0 : ℂ) r,DifferentiableAt ℂ inner w := by
    intro w hw
    exact ((hDF.differentiableAt (isOpen_ball.mem_nhds (centered_ball.mpr hw))).comp w
      ((differentiableAt_const c).add differentiableAt_id)).sub_const b
  have hFod : ∀ w∈(closedBall (0 : ℂ) r)ᶜ,DifferentiableAt ℂ outer w := by
    intro w hw
    have hcw : c+w∈(closedBall c r)ᶜ := fun h => hw (centered_closedBall.mp h)
    exact ((hDG.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hcw)).comp w
      ((differentiableAt_const c).add differentiableAt_id)).sub_const b
  have hFoInf : Tendsto outer (cobounded ℂ) (𝓝 0) := by
    have hc : Tendsto (fun _ : ℂ => b) (cobounded ℂ) (𝓝 b) := tendsto_const_nhds
    simpa only [outer,sub_self,Function.comp_def] using
      (hInf.comp (tendsto_const_add_cobounded c)).sub hc
  have hmatch (w : ℂ) :
      BridgeRHP.Cauchy.transform r inner w = BridgeRHP.Cauchy.transform r outer w := by
    unfold BridgeRHP.Cauchy.transform
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro v hv
    change (v-w)⁻¹ • (F (c+v)-b)=(v-w)⁻¹ • (G (c+v)-b)
    rw [hFG (centered_sphere.mpr hv)]
  have heq (w : ℂ) (hw : ‖w‖≠r) :
      (if ‖w‖<r then inner w else 0)= -(if r<‖w‖ then outer w else 0) := by
    rw [← BridgeRHP.Cauchy.transform_disk hr hFic hFid hw,
      ← BridgeRHP.Cauchy.transform_exterior hr hFoc hFod hFoInf hw,neg_neg,hmatch]
  have hi : EqOn F (fun _ => b) (ball c r) := by
    intro z hz
    let w := z-c
    have hw : ‖w‖<r := by simpa only [w,mem_ball,dist_eq_norm] using hz
    have he := heq w hw.ne
    rw [ite_eq_left hw,ite_eq_right (not_lt_of_ge hw.le),neg_zero] at he
    exact sub_eq_zero.mp (by simpa [inner,w] using he)
  have ho : EqOn G (fun _ => b) (closedBall c r)ᶜ := by
    intro z hz
    let w := z-c
    have hw : r<‖w‖ := by simpa only [w,mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] using hz
    have he := heq w hw.ne.symm
    rw [ite_eq_right (not_lt_of_ge hw.le),ite_eq_left hw,zero_eq_neg] at he
    exact sub_eq_zero.mp (by simpa [outer,w] using he)
  exact ⟨hi.of_subset_closure hF continuousOn_const ball_subset_closedBall
      (by rw [closure_ball c hr.ne']),
    ho.of_subset_closure hG continuousOn_const
      (compl_subset_compl.mpr ball_subset_closedBall) (by rw [closure_exterior hr])⟩

/-- The boundary values of a piecewise holomorphic function are determined
by the honest one-sided limits and extend continuously from the interior. -/
theorem continuousOn_extendFrom_ball {c : ℂ} {r : ℝ} (hr : 0<r)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball c r))
    (hG : ∀ z∈sphere c r,Tendsto F (𝓝[ball c r] z) (𝓝 (G z))) :
    ContinuousOn (extendFrom (ball c r) F) (closedBall c r) := by
  apply continuousOn_extendFrom (by rw [closure_ball c hr.ne'])
  intro z hz
  by_cases hi : z∈ball c r
  · exact ⟨F z,hF.continuousOn z hi⟩
  · exact ⟨G z,hG z ((closedBall_sdiff_ball (x := c) (ε := r)) ▸ ⟨hz,hi⟩)⟩

theorem continuousOn_extendFrom_exterior {c : ℂ} {r : ℝ} (hr : 0<r)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (closedBall c r)ᶜ)
    (hG : ∀ z∈sphere c r,Tendsto F (𝓝[(closedBall c r)ᶜ] z) (𝓝 (G z))) :
    ContinuousOn (extendFrom (closedBall c r)ᶜ F) (ball c r)ᶜ := by
  apply continuousOn_extendFrom (by rw [closure_exterior hr])
  intro z hz
  by_cases ho : z∈(closedBall c r)ᶜ
  · exact ⟨F z,hF.continuousOn z ho⟩
  · exact ⟨G z,hG z ((closedBall_sdiff_ball (x := c) (ε := r)) ▸
        ⟨of_not_not ho,hz⟩)⟩

end InhomogeneousModels.BlockToeplitzRHP
