module

public import InhomogeneousModels.LevelDiscreteArrayPathTower
public import InhomogeneousModels.LevelDiscreteArrayNormalization

/-! The actual infinite-depth packed discrete array process for the
level-dependent update of Definition2.23. Finite trajectories come from
normalized literal bottom-to-top updates, then whole-path depth consistency
constructs one legal infinite-array trajectory. No row-Gibbs input is used. -/
@[expose] public section
open MeasureTheory Set
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace LevelDiscreteArrayPath

/-- Literal homogeneous iterates of one common discrete update. -/
def transition {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep) (s t : ℕ) : Array N → Array N → ℝ :=
  DetStructures.matrixPower (LevelDiscreteArray.mass b step) (t-s)

def finiteMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step)
    (N : ℕ) : Measure (ℕ → Array N) :=
  DetStructures.Path.trajectoryMeasure (LevelDiscreteArray.mass b step)
    (LevelDiscreteArray.countingProbability b step hs) (packed N)

instance finiteMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (N : ℕ) :
    IsProbabilityMeasure (finiteMeasure b step hs N) := by
  unfold finiteMeasure
  infer_instance

/-- The exact finite-depth path FDD, including repeated-time consistency. -/
theorem finiteMeasure_cylinder (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (N m : ℕ)
    (times : Fin (m+1) → ℕ) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((finiteMeasure b step hs N) {ω | ∀ i, ω (times i)=states i}).toReal =
      finiteHistoryWeight (transition b step) (packed N) times states := by
  simpa only [finiteMeasure,measureReal_def,DetStructures.Path.FDDEvent,finiteHistoryWeight,
    transition,Nat.sub_zero] using
    DetStructures.Path.trajectoryMeasure_fdd_real (LevelDiscreteArray.mass b step)
      (LevelDiscreteArray.countingProbability b step hs) (packed N) times htimes states

/-- Project the entire finite-depth path law, rather than merely its
one-time marginals, using the checked one-step prefix lumping. -/
theorem finiteMeasure_prefix (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (N : ℕ) :
    (finiteMeasure b step hs (N+1)).map DiscreteArrayProcess.pathPrefix = finiteMeasure b step hs N := by
  have h := DiscreteArrayProcess.trajectoryMeasure_lumping
    (LevelDiscreteArray.mass b step) (LevelDiscreteArray.mass b step)
    (LevelDiscreteArray.countingProbability b step hs) (LevelDiscreteArray.countingProbability b step hs)
    arrayPrefix (LevelDiscreteArray.prefix_lumping b step hs) (packed (N+1))
  have hp : arrayPrefix (packed (N+1)) = packed N := rfl
  have he : (@DiscreteArrayProcess.pathPrefix N) =
      (fun ω : ℕ → Array (N+1) => fun t => arrayPrefix (ω t)) := by
    funext ω t
    rfl
  rw [he]
  simpa only [hp,finiteMeasure] using h

def depthMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step) :
    Measure DiscreteArrayProcess.TraceDepthTrajectory :=
  ProjectiveTower.measure (finiteMeasure b step hs) (fun N => @DiscreteArrayProcess.pathPrefix N)

instance depthMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) : IsProbabilityMeasure (depthMeasure b step hs) := by
  unfold depthMeasure
  infer_instance

theorem depthMeasure_marginal (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (N : ℕ) :
    (depthMeasure b step hs).map (fun x => x N) = finiteMeasure b step hs N :=
  ProjectiveTower.measure_marginal DiscreteArrayProcess.measurable_pathPrefix
    (finiteMeasure_prefix b step hs) N

theorem depthMeasure_coherent (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) :
    ∀ᵐ x ∂depthMeasure b step hs, DiscreteArrayProcess.Coherent x :=
  ProjectiveTower.measure_coherent DiscreteArrayProcess.measurable_pathPrefix
    (finiteMeasure_prefix b step hs)

/-- The actual probability law on infinite legal arrays at every discrete time. -/
def packedMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step) :
    Measure (ℕ → InfiniteArray) := (depthMeasure b step hs).map DiscreteArrayProcess.depthPathToArray

instance packedMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) : IsProbabilityMeasure (packedMeasure b step hs) := by
  unfold packedMeasure
  infer_instance

private theorem measurable_truncate (N : ℕ) : Measurable (fun x : InfiniteArray => x.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun x : InfiniteArray => x.truncate M) ⊤) N)

/-- Every full finite-depth history cylinder has the literal matrix-power
mass of the common level-dependent update, in its original time order. -/
theorem packedMeasure_cylinder (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (N m : ℕ)
    (times : Fin (m+1) → ℕ) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((packedMeasure b step hs) {ω | ∀ i, (ω (times i)).truncate N=states i}).toReal =
      finiteHistoryWeight (transition b step) (packed N) times states := by
  have hmeas : MeasurableSet {ω : ℕ → InfiniteArray | ∀ i, (ω (times i)).truncate N=states i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_truncate N).comp (measurable_pi_apply _)) measurable_const
  rw [packedMeasure,Measure.map_apply DiscreteArrayProcess.measurable_depthPathToArray hmeas]
  have he : DiscreteArrayProcess.depthPathToArray ⁻¹'
      {ω : ℕ → InfiniteArray | ∀ i, (ω (times i)).truncate N=states i} =ᵐ[depthMeasure b step hs]
      (fun x : DiscreteArrayProcess.TraceDepthTrajectory => x N) ⁻¹'
        {ω | ∀ i, ω (times i)=states i} := by
    filter_upwards [depthMeasure_coherent b step hs] with x hx
    simp only [mem_preimage,mem_ofPred_eq,DiscreteArrayProcess.truncate_depthPathToArray hx]
  rw [measure_congr he,← Measure.map_apply (measurable_pi_apply N) (by measurability),depthMeasure_marginal]
  exact finiteMeasure_cylinder b step hs N m times states htimes

theorem packedMeasure_law (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) :
    PackedArrayPathLaw (fun _ => transition b step) (packedMeasure b step hs) := by
  refine ⟨inferInstance,?_⟩
  intro N m times states htimes _
  exact packedMeasure_cylinder b step hs N m times states htimes.monotone

/-- An actual infinite-depth packed path law for arbitrary level rates and
one admissible common step. No γ-dependent Gibbs hypothesis is required. -/
theorem exists_packedMeasure (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) :
    ∃ μ : Measure (ℕ → InfiniteArray),
      PackedArrayPathLaw (fun (N : ℕ) (s t : ℕ) =>
        DetStructures.matrixPower (@LevelDiscreteArray.mass b step N) (t-s)) μ :=
  ⟨packedMeasure b step hs,packedMeasure_law b step hs⟩

end LevelDiscreteArrayPath
end InhomogeneousModels
