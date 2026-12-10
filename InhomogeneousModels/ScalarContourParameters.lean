module

public import InhomogeneousModels.ScalarContour
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.CompactOpen
public import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory
open scoped Topology

noncomputable section
namespace InhomogeneousModels
namespace Contour

instance compactSpace_trace (C : Contour) : CompactSpace C.trace :=
  isCompact_iff_compactSpace.mp C.isCompact_trace

/-- An arbitrary extension off the contour of a continuous trace function. -/
def extendTrace (C : Contour) (f : C(C.trace, ℂ)) (z : ℂ) : ℂ :=
  by
    classical
    exact if hz : z ∈ C.trace then f ⟨z, hz⟩ else 0

@[simp] theorem extendTrace_apply (C : Contour) (f : C(C.trace, ℂ)) {z : ℂ}
    (hz : z ∈ C.trace) : C.extendTrace f z = f ⟨z, hz⟩ := by
  classical
  simp [extendTrace, hz]

theorem continuousOn_extendTrace (C : Contour) (f : C(C.trace, ℂ)) :
    ContinuousOn (C.extendTrace f) C.trace := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  exact C.extendTrace_apply f z.2

/-- Contour integration is a continuous linear functional on the compact trace. -/
def integralCLM (C : Contour) : C(C.trace, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => C.integral (C.extendTrace f)
      map_add' := by
        intro f g
        rw [C.integral_congr (g := fun z => C.extendTrace f z + C.extendTrace g z)
          (fun z hz => by simp [hz])]
        exact C.integral_add (C.continuousOn_extendTrace f) (C.continuousOn_extendTrace g)
      map_smul' := by
        intro c f
        change C.integral (C.extendTrace (c • f)) = c * C.integral (C.extendTrace f)
        rw [C.integral_congr (g := fun z => c * C.extendTrace f z)
          (fun z hz => by simp [hz])]
        exact C.integral_const_mul c _ }
    ((∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖)
    (fun f => C.norm_integral_le (fun z hz => by
      rw [C.extendTrace_apply f hz]
      exact f.norm_coe_le_norm ⟨z, hz⟩))

/-- Continuous parameter dependence of contour integrals, uniformly on the compact trace. -/
theorem continuousOn_integral {T : Type*} [TopologicalSpace T] (C : Contour)
    (F : T → ℂ → ℂ) {s : Set T}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ C.trace)) :
    ContinuousOn (fun u => C.integral (F u)) s := by
  have hmap := ContinuousMap.continuousOn_mkD_restrict_of_uncurry F
    (0 : C(C.trace, ℂ)) hF
  have hc := C.integralCLM.continuous.comp_continuousOn hmap
  apply hc.congr
  intro u hu
  have hFu : ContinuousOn (F u) C.trace :=
    hF.comp (Continuous.prodMk_right u).continuousOn (fun _ hz => ⟨hu, hz⟩)
  symm
  change C.integral (C.extendTrace (ContinuousMap.mkD (C.trace.domRestrict (F u)) 0)) =
    C.integral (F u)
  apply C.integral_congr
  intro z hz
  rw [C.extendTrace_apply _ hz, ContinuousMap.mkD_of_continuousOn hFu]
  rfl

theorem continuousOn_winding (C : Contour) :
    ContinuousOn (winding C.curve) C.traceᶜ := by
  change ContinuousOn (fun u => C.integral (fun z => (z-u)⁻¹)) C.traceᶜ
  apply C.continuousOn_integral
  apply ContinuousOn.inv₀
  · exact continuous_snd.continuousOn.sub continuous_fst.continuousOn
  · intro p hp
    exact sub_ne_zero.mpr (fun he => hp.1 (he ▸ hp.2))

theorem isOpen_inside (C : Contour) : IsOpen C.inside := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hcomp : C.traceᶜ ∈ 𝓝 z := C.isCompact_trace.isClosed.isOpen_compl.mem_nhds hz.1
  have hcont := C.continuousOn_winding.continuousAt hcomp
  have hev : ∀ᶠ w in 𝓝 z, winding C.curve w ∈ Metric.ball 1 (1 / 2 : ℝ) :=
    hcont.preimage_mem_nhds (by rw [hz.2]; exact Metric.ball_mem_nhds 1 (by norm_num))
  filter_upwards [hcomp, hev] with w hw hww
  refine ⟨hw, ?_⟩
  rcases C.positive w hw with hzero | hone
  · exfalso
    norm_num [hzero, Metric.mem_ball, dist_eq_norm] at hww
  · exact hone

/-- The only prohibited parameter values are poles on the compact trace. -/
theorem isOpen_avoiding_trace (C : Contour) {ι : Type*} [Fintype ι] :
    IsOpen {u : ι → ℂ | ∀ i, u i ∉ C.trace} := by
  simpa only [Set.ofPred_forall, Set.preimage, Set.compl_def, Set.mem_ofPred_eq] using isOpen_iInter_of_finite
    (fun i : ι => C.isCompact_trace.isClosed.isOpen_compl.preimage (continuous_apply i))

theorem continuousOn_integral_prod_inv_sub (C : Contour) {ι : Type*} [Fintype ι]
    (f : ℂ → ℂ) (hf : ContinuousOn f C.trace) :
    ContinuousOn (fun u : ι → ℂ => C.integral (fun z => f z * ∏ i, (z-u i)⁻¹))
      {u | ∀ i, u i ∉ C.trace} := by
  apply C.continuousOn_integral
  apply ContinuousOn.mul
  · exact hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  · apply continuousOn_finsetProd
    intro i hi
    apply ContinuousOn.inv₀
    · exact continuous_snd.continuousOn.sub ((continuous_apply i).comp continuous_fst).continuousOn
    · intro p hp
      exact sub_ne_zero.mpr (fun he => hp.1 i (he ▸ hp.2))

end Contour
end InhomogeneousModels
