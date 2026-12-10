module

public import InhomogeneousModels.BridgeRHPCauchyAnnulus

/-! Normalized section data and an exact two-circle Cauchy representation. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Three analytic pieces, with distinct continuous boundary extensions and a
specified constant at infinity. The jump equations are imposed separately. -/
structure Sections (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r R : ℝ) where
  inner : ℂ → E
  middle : ℂ → E
  outer : ℂ → E
  atInfinity : E
  continuous_inner : ContinuousOn inner (closedBall 0 r)
  continuous_middle : ContinuousOn middle (closedBall 0 R \ ball 0 r)
  continuous_outer : ContinuousOn outer (ball 0 R)ᶜ
  differentiable_inner : ∀ z ∈ ball 0 r, DifferentiableAt ℂ inner z
  differentiable_middle : ∀ z ∈ ball 0 R \ closedBall 0 r, DifferentiableAt ℂ middle z
  differentiable_outer : ∀ z ∈ (closedBall 0 R)ᶜ, DifferentiableAt ℂ outer z
  tendsto_outer : Tendsto outer (Bornology.cobounded ℂ) (𝓝 atInfinity)

variable {r R : ℝ}

/-- Evaluation off the two circles. -/
def Sections.eval (F : Sections E r R) (z : ℂ) : E :=
  if ‖z‖ < r then F.inner z else if ‖z‖ < R then F.middle z else F.outer z

theorem outerCircle_subset_closedExterior : Circle R ⊆ (ball 0 R)ᶜ := by
  intro z hz
  have he : ‖z‖ = R := by simpa using hz
  simp [mem_ball, dist_zero_right, he]

def toTrace {ρ : ℝ} (f : ℂ → E) (hf : ContinuousOn f (Circle ρ)) : Trace E ρ :=
  ⟨(Circle ρ).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
@[simp] theorem toTrace_apply {ρ : ℝ} (f : ℂ → E) (hf : ContinuousOn f (Circle ρ))
    (z : Circle ρ) : toTrace f hf z = f z := rfl

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem traceExtension_toTrace {ρ : ℝ} (f : ℂ → E) (hf : ContinuousOn f (Circle ρ)) :
    EqOn (traceExtension (toTrace f hf)) f (Circle ρ) :=
  fun z hz => traceExtension_apply (toTrace f hf) ⟨z, hz⟩

/-- The inner-minus-outer jumps of the normalized function, both computed
with positively oriented circles. -/
def Sections.jumpInner (F : Sections E r R) (h : r ≤ R) : Trace E r :=
  toTrace (fun z => F.inner z - F.middle z)
    ((F.continuous_inner.mono sphere_subset_closedBall).sub
      (F.continuous_middle.mono (innerCircle_subset_closedAnnulus h)))

def Sections.jumpOuter (F : Sections E r R) (h : r ≤ R) : Trace E R :=
  toTrace (fun z => F.middle z - F.outer z)
    ((F.continuous_middle.mono (outerCircle_subset_closedAnnulus h)).sub
      (F.continuous_outer.mono outerCircle_subset_closedExterior))

theorem Sections.eval_sub_eq_cauchy (F : Sections E r R) (hr : 0 < r) (h : r < R)
    {z : ℂ} (hzr : ‖z‖ ≠ r) (hzR : ‖z‖ ≠ R) :
    F.eval z - F.atInfinity =
      transform r (traceExtension (F.jumpInner h.le)) z +
        transform R (traceExtension (F.jumpOuter h.le)) z := by
  have hR := hr.trans h
  have hnz := not_mem_circle_iff.mpr hzr
  have hNz := not_mem_circle_iff.mpr hzR
  have hinner := F.continuous_inner.mono sphere_subset_closedBall
  have hmidInner := F.continuous_middle.mono (innerCircle_subset_closedAnnulus h.le)
  have hmidOuter := F.continuous_middle.mono (outerCircle_subset_closedAnnulus h.le)
  have houter := F.continuous_outer.mono outerCircle_subset_closedExterior
  unfold Sections.jumpInner Sections.jumpOuter
  rw [transform_congr hr.le (traceExtension_toTrace _ _) z,
    transform_congr hR.le (traceExtension_toTrace _ _) z,
    transform_sub hr.le hinner hmidInner hnz, transform_sub hR.le hmidOuter houter hNz,
    transform_disk hr F.continuous_inner F.differentiable_inner hzr]
  have hm := transform_annulus hr h F.continuous_middle F.differentiable_middle hzr hzR
  have hlim :
      Tendsto (fun w => F.outer w - F.atInfinity) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [sub_self] using F.tendsto_outer.sub (tendsto_const_nhds (x := F.atInfinity))
  have ho := transform_exterior hR
    (f := fun w => F.outer w - F.atInfinity) (F.continuous_outer.sub continuousOn_const)
    (fun w hw => (F.differentiable_outer w hw).sub_const _) hlim hzR
  rw [transform_sub hR.le houter continuousOn_const hNz,
    transform_const hR _ hzR] at ho
  unfold Sections.eval
  have harith :
      (if ‖z‖ < r then F.inner z else 0) +
        (if r < ‖z‖ ∧ ‖z‖ < R then F.middle z else 0) +
        (if R < ‖z‖ then F.outer z - F.atInfinity else 0) -
        (if ‖z‖ < R then F.atInfinity else 0) =
      (if ‖z‖ < r then F.inner z else if ‖z‖ < R then F.middle z else F.outer z) -
        F.atInfinity := by
    by_cases hzr' : ‖z‖ < r
    · simp [hzr', hzr'.le.not_gt, hzr'.trans h, (hzr'.trans h).le.not_gt]
    · have hl := lt_of_le_of_ne (le_of_not_gt hzr') hzr.symm
      by_cases hzR' : ‖z‖ < R
      · simp [hzr', hl, hzR', hzR'.le.not_gt]
      · have hj := lt_of_le_of_ne (le_of_not_gt hzR') hzR.symm
        simp [hzr', hl, hzR', hj]
  rw [← harith, ← hm, ← ho]
  abel

end InhomogeneousModels.BridgeRHP.Cauchy
