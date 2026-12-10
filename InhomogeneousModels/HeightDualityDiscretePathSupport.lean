module

public import InhomogeneousModels.HeightDualityDiscretePath
public import InhomogeneousModels.HeightDualityInvolution
public import DetStructures.Path.BirthGeometry

/-! Exact initial state and supported steps of the actual arbitrary-start
infinite discrete trajectory. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace InhomogeneousModels.HeightDualityDiscretePath

theorem measurableTruncate (N : ℕ) : Measurable (fun x : InfiniteArray => x.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun x : InfiniteArray => x.truncate M) ⊤) N)

def OneStepSupport (b : ℕ → Rates) (step : DiscreteStep) (x y : InfiniteArray) : Prop :=
  ∀ N, LevelDiscreteArray.mass b step (x.truncate N) (y.truncate N) ≠ 0

theorem pathMeasure_ae_supported_steps (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    ∀ᵐ ω ∂pathMeasure b step hs x, ∀ t, OneStepSupport b step (ω t) (ω (t+1)) := by
  have hm : MeasurableSet {ω : ℕ → InfiniteArray | ∀ t, OneStepSupport b step (ω t) (ω (t+1))} := by
    simp only [OneStepSupport,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    apply MeasurableSet.iInter
    intro N
    have ht : Measurable (fun ω : ℕ → InfiniteArray => (ω t).truncate N) :=
      (measurableTruncate N).comp (measurable_pi_apply t)
    have ht1 : Measurable (fun ω : ℕ → InfiniteArray => (ω (t+1)).truncate N) :=
      (measurableTruncate N).comp (measurable_pi_apply (t+1))
    have hpair := ht.prodMk ht1
    exact hpair (Set.to_countable {z : Array N × Array N | LevelDiscreteArray.mass b step z.1 z.2 ≠ 0}).measurableSet
  have hall : ∀ᵐ z ∂depthMeasure b step hs x, ∀ N t,
      LevelDiscreteArray.mass b step (z N t) (z N (t+1)) ≠ 0 := by
    rw [ae_all_iff]
    intro N
    have h : ∀ᵐ z ∂(depthMeasure b step hs x).map (fun z => z N),
        ∀ t, LevelDiscreteArray.mass b step (z t) (z (t+1)) ≠ 0 := by
      rw [depthMeasure_marginal]
      exact DetStructures.Path.trajectoryMeasure_ae_transitions _
        (LevelDiscreteArray.countingProbability b step hs) _
    exact ae_of_ae_map (measurable_pi_apply N).aemeasurable h
  rw [pathMeasure]
  apply (ae_map_iff DiscreteArrayProcess.measurable_depthPathToArray.aemeasurable hm).2
  filter_upwards [hall,depthMeasure_coherent b step hs x] with z hz hc t N
  simpa only [DiscreteArrayProcess.truncate_depthPathToArray hc] using hz N t

theorem pathMeasure_ae_initial (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    ∀ᵐ ω ∂pathMeasure b step hs x, ω 0 = x := by
  have hinit : ∀ᵐ z ∂depthMeasure b step hs x, ∀ N, z N 0 = x.truncate N := by
    rw [ae_all_iff]
    intro N
    have h : ∀ᵐ a ∂(finiteMeasure b step hs x N).map (fun z => z 0), a = x.truncate N := by
      rw [finiteMeasure,DetStructures.Path.trajectoryMeasure_initial]
      simp
    have h' := ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
    have h'' : ∀ᵐ z ∂(depthMeasure b step hs x).map (fun z => z N), z 0 = x.truncate N := by
      rw [depthMeasure_marginal]
      exact h'
    exact ae_of_ae_map (measurable_pi_apply N).aemeasurable h''
  have hm : MeasurableSet {ω : ℕ → InfiniteArray | ω 0 = x} := by
    have he : {ω : ℕ → InfiniteArray | ω 0 = x} =
        ⋂ N : ℕ, {ω | (ω 0).truncate N = x.truncate N} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro h; rw [h]; exact fun _ => rfl
      · intro h
        apply HeightDuality.infiniteArray_ext
        funext n i
        exact congrArg (fun q : Array (n+1) => q.val (Fin.last n) i) (h (n+1))
    rw [he]
    exact MeasurableSet.iInter (fun N => measurableSet_eq_fun
      ((measurableTruncate N).comp (measurable_pi_apply 0)) measurable_const)

  rw [pathMeasure]
  apply (ae_map_iff DiscreteArrayProcess.measurable_depthPathToArray.aemeasurable hm).2
  filter_upwards [hinit,depthMeasure_coherent b step hs x] with z hz hc
  apply HeightDuality.infiniteArray_ext
  funext n i
  have he := congrArg (fun q : Array (n+1) => q.val (Fin.last n) i) (hz (n+1))
  rw [←DiscreteArrayProcess.truncate_depthPathToArray hc 0 (n+1)] at he
  exact he

end InhomogeneousModels.HeightDualityDiscretePath
