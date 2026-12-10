module

public import DetStructures.PackedLaw.Finite

                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
namespace DetStructures

def squareCylinders : Set (Set InfiniteState) :=
  {s | ∃ N : ℕ, ∃ T : Set (State N), MeasurableSet T ∧ s = restrict N ⁻¹' T}

theorem squareCylinders_measurable {s : Set InfiniteState} (hs : s ∈ squareCylinders) :
    MeasurableSet s := by
  obtain ⟨N, T, hT, rfl⟩ := hs
  exact (measurable_restrict N) hT

theorem squareCylinders_generate : (inferInstance : MeasurableSpace InfiniteState) =
    MeasurableSpace.generateFrom squareCylinders := by
  apply le_antisymm
  · change (⨆ n : ℕ, (inferInstance : MeasurableSpace (ℕ → ℕ)).comap
      (fun ω : InfiniteState => ω n)) ≤ _
    apply iSup_le
    intro n
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    intro s hs
    apply MeasurableSpace.measurableSet_generateFrom
    let N := max n i + 1
    have hn : n < N := by dsimp [N]; omega
    have hi : i < N := by dsimp [N]; omega
    refine ⟨N, {a : State N | a ⟨n, hn⟩ ⟨i, hi⟩ ∈ s}, ?_, rfl⟩
    exact ((measurable_pi_apply (⟨i, hi⟩ : Fin N)).comp
      (measurable_pi_apply (⟨n, hn⟩ : Fin N))) hs
  · exact MeasurableSpace.generateFrom_le (fun _ hs => squareCylinders_measurable hs)

theorem squareCylinders_isPiSystem : IsPiSystem squareCylinders := by
  intro s hs t ht _
  obtain ⟨M, S, hS, rfl⟩ := hs
  obtain ⟨N, T, hT, rfl⟩ := ht
  refine ⟨max M N, project M ⁻¹' S ∩ project N ⁻¹' T,
    ((measurable_project M) hS).inter ((measurable_project N) hT), ?_⟩
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, project_restrict (le_max_left M N),
    project_restrict (le_max_right M N)]

theorem packedLaw_map_restrict {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (hμ : PackedLaw E t μ) (N : ℕ) (a : State N) :
    μ.map (restrict N) {a} = ENNReal.ofReal (pushBlock E N t (packed N) a) := by
  rw [Measure.map_apply (measurable_restrict N) (measurableSet_singleton a)]
  exact hμ.2 N a

theorem packedLaw_unique {E : Environment} {t : ℝ} {μ ν : Measure InfiniteState}
    (hμ : PackedLaw E t μ) (hν : PackedLaw E t ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  apply ext_of_generate_finite squareCylinders squareCylinders_generate
    squareCylinders_isPiSystem
  · intro s hs
    obtain ⟨N, T, hT, rfl⟩ := hs
    have hm : μ.map (restrict N) = ν.map (restrict N) := by
      apply Measure.ext_of_singleton
      intro a
      rw [packedLaw_map_restrict hμ, packedLaw_map_restrict hν]
    rw [← Measure.map_apply (measurable_restrict N) hT,
      ← Measure.map_apply (measurable_restrict N) hT, hm]
  · simp

end DetStructures
