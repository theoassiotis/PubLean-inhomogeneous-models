module

public import InhomogeneousModels.BesselPointProcessLimit
public import Mathlib.Topology.Bases

/-! Weak convergence of the actual centered point-process laws. Finite Boolean
cylinders form a clopen π-system and a neighborhood basis, so the checked
cylinder limits imply convergence of the whole configuration laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselPointProcess
open BesselKernelLimit BesselRateLimit

def patternSets : Set (Set Config) := {E | ∃ S F : Finset ℤ, E = pattern S F}

theorem pattern_inter (S F T G : Finset ℤ) :
    pattern S F ∩ pattern T G = pattern (S ∪ T) (F ∪ G) := by
  ext η
  simp only [pattern, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

theorem patternSets_piSystem : IsPiSystem patternSets := by
  rintro A ⟨S, F, rfl⟩ B ⟨T, G, rfl⟩ _
  exact ⟨S ∪ T, F ∪ G, pattern_inter S F T G⟩

                                                                          
theorem patternSets_nhds : ∀ (U : Set Config), IsOpen U → ∀ η ∈ U,
    ∃ E ∈ patternSets, E ∈ 𝓝 η ∧ E ⊆ U := by
  intro U hU η hη
  obtain ⟨J, V, hJV, hsub⟩ := isOpen_pi_iff.mp hU η hη
  let S := J.filter (fun x => η x = true)
  let F := J.filter (fun x => η x = false)
  have hηpat : η ∈ pattern S F := by
    constructor
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  refine ⟨pattern S F, ⟨S, F, rfl⟩, (pattern_isClopen S F).isOpen.mem_nhds hηpat, ?_⟩
  intro ξ hξ
  apply hsub
  intro x hx
  have hxJ : x ∈ J := hx
  have hh := (hJV x hxJ).2
  cases he : η x with
  | false =>
    have hxx : ξ x = false := hξ.2 x (Finset.mem_filter.mpr ⟨hxJ, he⟩)
    simpa only [he, hxx] using hh
  | true =>
    have hxx : ξ x = true := hξ.1 x (Finset.mem_filter.mpr ⟨hxJ, he⟩)
    simpa only [he, hxx] using hh

/-- The actual centered point-process laws converge weakly to the constructed
probability law with the Section 14 determinant correlations. -/
theorem prelimitProbability_tendsto {a : Rates} {C I : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) :
    Tendsto (prelimitProbability a ζ hζ.le) atTop (𝓝 (limitProbability a ζ hζ.le)) := by
  apply patternSets_piSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro E ⟨S, F, rfl⟩
    exact pattern_measurable S F
  · exact patternSets_nhds
  · rintro E ⟨S, F, rfl⟩
    apply NNReal.tendsto_coe.mp
    have h := pattern_tendsto hCI ζ hζ ā hmean S F
    convert h using 1 <;> rfl

end BesselPointProcess
end InhomogeneousModels
