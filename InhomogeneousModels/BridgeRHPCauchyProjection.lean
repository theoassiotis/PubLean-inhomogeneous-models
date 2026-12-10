module

public import InhomogeneousModels.BridgeRHPCauchySections

/-! Projection of the Cauchy representation onto a column block.  When the
projected jump vanishes at one circle, the boundary equation uses only
the separated other contour. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {r R : ℝ}

def Sections.map {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (F : Sections E r R) (L : E →L[ℂ] D) : Sections D r R where
  inner z := L (F.inner z)
  middle z := L (F.middle z)
  outer z := L (F.outer z)
  atInfinity := L F.atInfinity
  continuous_inner := L.continuous.comp_continuousOn F.continuous_inner
  continuous_middle := L.continuous.comp_continuousOn F.continuous_middle
  continuous_outer := L.continuous.comp_continuousOn F.continuous_outer
  differentiable_inner z hz := L.differentiableAt.comp z (F.differentiable_inner z hz)
  differentiable_middle z hz := L.differentiableAt.comp z (F.differentiable_middle z hz)
  differentiable_outer z hz := L.differentiableAt.comp z (F.differentiable_outer z hz)
  tendsto_outer := L.continuous.continuousAt.tendsto.comp F.tendsto_outer

omit [CompleteSpace E] in
@[simp] theorem transform_zero (r : ℝ) (z : ℂ) :
    transform r (fun _ => 0 : ℂ → E) z = 0 := by simp [transform, circleIntegral]

/-- No same-circle singular operator is needed for the section whose inner
jump vanishes. This boundary equation follows by continuity from the disk. -/
theorem Sections.inner_cross_equation (F : Sections E r R) (hr : 0 < r) (h : r < R)
    (hj : F.jumpInner h.le = 0) (z : Circle r) :
    F.inner z = F.atInfinity + transform R (traceExtension (F.jumpOuter h.le)) z := by
  let G (w : ℂ) := F.atInfinity + transform R (traceExtension (F.jumpOuter h.le)) w
  have hR := hr.trans h
  have hG : ContinuousOn G (closedBall 0 r) := by
    refine continuousOn_const.add (fun w hw => ?_)
    have hnorm : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
    exact (transform_differentiableAt hR.le (traceExtension_continuousOn _)
      (not_mem_circle_iff.mpr (hnorm.trans_lt h).ne)).continuousAt.continuousWithinAt
  have hEq : EqOn F.inner G (ball 0 r) := by
    intro w hw
    have hn : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw
    have eq := F.eval_sub_eq_cauchy hr h hn.ne (hn.trans h).ne
    rw [Sections.eval, ite_eq_left hn, hj] at eq
    have hzero : transform r (traceExtension (0 : Trace E r)) w = 0 := by
      rw [transform_congr hr.le (g := fun _ => 0) (fun s hs =>
        traceExtension_apply (0 : Trace E r) (⟨s, hs⟩ : Circle r)) w, transform_zero]
    rw [hzero, zero_add] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have hclose : closedBall (0 : ℂ) r ⊆ closure (ball 0 r) := by
    rw [closure_ball 0 hr.ne']
  exact hEq.of_subset_closure F.continuous_inner hG ball_subset_closedBall hclose
    (sphere_subset_closedBall z.property)

/-- The analogous outer trace equation follows from the exterior of the
larger circle, with its outer jump zero after projection. -/
theorem Sections.outer_cross_equation (F : Sections E r R) (hr : 0 < r) (h : r < R)
    (hj : F.jumpOuter h.le = 0) (z : Circle R) :
    F.outer z = F.atInfinity + transform r (traceExtension (F.jumpInner h.le)) z := by
  let G (w : ℂ) := F.atInfinity + transform r (traceExtension (F.jumpInner h.le)) w
  have hR := hr.trans h
  have hG : ContinuousOn G (ball 0 R)ᶜ := by
    refine continuousOn_const.add (fun w hw => ?_)
    have hnorm : R ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hw
    exact (transform_differentiableAt hr.le (traceExtension_continuousOn _)
      (not_mem_circle_iff.mpr (h.trans_le hnorm).ne')).continuousAt.continuousWithinAt
  have hEq : EqOn F.outer G (closedBall 0 R)ᶜ := by
    intro w hw
    have hn : R < ‖w‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hw
    have eq := F.eval_sub_eq_cauchy hr h (h.trans hn).ne' hn.ne'
    rw [Sections.eval, ite_eq_right (not_lt_of_ge (h.trans hn).le),
      ite_eq_right (not_lt_of_ge hn.le), hj] at eq
    have hzero : transform R (traceExtension (0 : Trace E R)) w = 0 := by
      rw [transform_congr hR.le (g := fun _ => 0) (fun s hs =>
        traceExtension_apply (0 : Trace E R) (⟨s, hs⟩ : Circle R)) w, transform_zero]
    rw [hzero, add_zero] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have hclose : (ball (0 : ℂ) R)ᶜ ⊆ closure (closedBall 0 R)ᶜ := by
    rw [closure_compl, interior_closedBall 0 hR.ne']
  exact hEq.of_subset_closure F.continuous_outer hG
    (compl_subset_compl.mpr ball_subset_closedBall) hclose
    (outerCircle_subset_closedExterior z.property)

end InhomogeneousModels.BridgeRHP.Cauchy
