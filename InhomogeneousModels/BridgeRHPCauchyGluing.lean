module

public import InhomogeneousModels.BridgeRHPCauchyCircle
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Remove the artificial unit-circle interface after cancellation of the
jump. The extensions agree on the circle, so the local identity theorem
identifies their analytic germs. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

/-- Every point of a positive circle is approached by other points of that
same circle. -/
theorem frequently_sphere_nhdsNE {R : ℝ} (hR : 0 < R) {c z : ℂ} (hz : z ∈ sphere c R) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ sphere c R := by
  have hmem : z ∈ circleMap c R '' Ioc 0 (2*Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hR]
    exact hz
  obtain ⟨θ, hθ, rfl⟩ := hmem
  have hlim : Tendsto (circleMap c R) (𝓝[Iio θ] θ) (𝓝[≠] circleMap c R θ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_circleMap c R).continuousAt.tendsto.mono_left inf_le_left, ?_⟩
    filter_upwards [(eventually_gt_nhds hθ.1).filter_mono
        (show 𝓝[Iio θ] θ ≤ 𝓝 θ from inf_le_left), self_mem_nhdsWithin] with τ hτ0 hτθ
    show circleMap c R τ ≠ circleMap c R θ
    intro h
    have ht : τ < θ := hτθ
    exact ht.ne (eq_of_circleMap_eq hR.ne' (by
      rw [abs_of_neg (sub_neg.mpr ht)]
      linarith [hθ.2]) h)
  exact hlim.frequently ((Eventually.of_forall fun θ' =>
    circleMap_mem_sphere c hR.le θ').frequently)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two analytic extensions agreeing on the circle coincide in a genuine
neighborhood of each point of the circle. -/
theorem analyticAt_eventuallyEq_of_eqOn_sphere {R : ℝ} (hR : 0 < R)
    {c : ℂ} {f g : ℂ → E} (he : EqOn f g (sphere c R)) {z : ℂ} (hz : z ∈ sphere c R)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    f =ᶠ[𝓝 z] g :=
  (hf.frequently_eq_iff_eventually_eq hg).mp
    ((frequently_sphere_nhdsNE hR hz).mono (fun _ hw => he hw))

/-- A piecewise choice of matching analytic extensions has no analytic jump
at any point of the positive circle. -/
theorem analyticAt_piecewise_of_eqOn_sphere {R : ℝ} (hR : 0 < R)
    {c : ℂ} {f g : ℂ → E} (he : EqOn f g (sphere c R)) {z : ℂ} (hz : z ∈ sphere c R)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (s : Set ℂ) [DecidablePred (· ∈ s)] :
    AnalyticAt ℂ (s.piecewise f g) z := by
  apply hf.congr
  filter_upwards [analyticAt_eventuallyEq_of_eqOn_sphere hR he hz hf hg] with w hw
  by_cases hs : w ∈ s
  · simp [Set.piecewise, hs]
  · simpa [Set.piecewise, hs] using hw

end InhomogeneousModels.BridgeRHP.Cauchy
