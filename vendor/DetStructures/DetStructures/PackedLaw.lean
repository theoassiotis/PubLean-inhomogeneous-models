module

public import DetStructures.PackedLaw.Uniqueness
public import DetStructures.PackedLaw.Decode
public import DetStructures.PackedLaw.Trajectory

/-! Existence and uniqueness of the actual fixed-time densely packed law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace DetStructures

def packedMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) : Measure InfiniteState :=
  (packedDepthMeasure E t ht).map decodeDepth

instance packedMeasure_isProbabilityMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (packedMeasure E t ht) := by
  unfold packedMeasure
  infer_instance

theorem packedMeasure_map_restrict (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (packedMeasure E t ht).map (restrict N) = finitePackedMeasure E t ht N := by
  rw [packedMeasure, Measure.map_map (measurable_restrict N) measurable_decodeDepth]
  have h : (restrict N ∘ decodeDepth) =ᵐ[packedDepthMeasure E t ht] (fun x => x N) :=
    (packedDepthMeasure_coherent E t ht).mono (fun x hx => restrict_decodeDepth x hx N)
  rw [Measure.map_congr h, packedDepthMeasure_marginal]

theorem packedMeasure_packedLaw (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    PackedLaw E t (packedMeasure E t ht) := by
  refine ⟨inferInstance, ?_⟩
  intro N a
  have h := congrArg (fun μ : Measure (State N) => μ {a})
    (packedMeasure_map_restrict E t ht N)
  rw [Measure.map_apply (measurable_restrict N) (measurableSet_singleton a),
    finitePackedMeasure_singleton] at h
  exact h

theorem packedLaw_exists_unique (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    ∃! μ : Measure InfiniteState, PackedLaw E t μ :=
  ⟨packedMeasure E t ht, packedMeasure_packedLaw E t ht,
    fun _ hν => packedLaw_unique hν (packedMeasure_packedLaw E t ht)⟩

end DetStructures
