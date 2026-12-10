module

public import InhomogeneousModels.LevelDiscreteArrayPath
public import InhomogeneousModels.LevelDiscreteArrayNormalization

/-! The actual arbitrary-start infinite-depth discrete array law. Every finite
trajectory uses the literal level-dependent step and the prescribed x.truncate N. -/
@[expose] public section
open MeasureTheory Set
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace HeightDualityDiscretePath

/-- Literal homogeneous iterates of one common discrete update. -/
def transition {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep) (s t : ℕ) : Array N → Array N → ℝ :=
  DetStructures.matrixPower (LevelDiscreteArray.mass b step) (t-s)

def finiteMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step)
    (x : InfiniteArray) (N : ℕ) : Measure (ℕ → Array N) :=
  DetStructures.Path.trajectoryMeasure (LevelDiscreteArray.mass b step)
    (LevelDiscreteArray.countingProbability b step hs) (x.truncate N)

instance finiteMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N : ℕ) :
    IsProbabilityMeasure (finiteMeasure b step hs x N) := by
  unfold finiteMeasure
  infer_instance

/-- The exact finite-depth path FDD, including repeated-time consistency. -/
theorem finiteMeasure_cylinder (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N m : ℕ)
    (times : Fin (m+1) → ℕ) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((finiteMeasure b step hs x N) {ω | ∀ i, ω (times i)=states i}).toReal =
      finiteHistoryWeight (transition b step) (x.truncate N) times states := by
  simpa only [finiteMeasure,measureReal_def,DetStructures.Path.FDDEvent,finiteHistoryWeight,
    transition,Nat.sub_zero] using
    DetStructures.Path.trajectoryMeasure_fdd_real (LevelDiscreteArray.mass b step)
      (LevelDiscreteArray.countingProbability b step hs) (x.truncate N) times htimes states

/-- Project the entire finite-depth path law, rather than merely its
one-time marginals, using the checked one-step prefix lumping. -/
theorem finiteMeasure_prefix (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N : ℕ) :
    (finiteMeasure b step hs x (N+1)).map DiscreteArrayProcess.pathPrefix = finiteMeasure b step hs x N := by
  have h := DiscreteArrayProcess.trajectoryMeasure_lumping
    (LevelDiscreteArray.mass b step) (LevelDiscreteArray.mass b step)
    (LevelDiscreteArray.countingProbability b step hs) (LevelDiscreteArray.countingProbability b step hs)
    arrayPrefix (LevelDiscreteArray.prefix_lumping b step hs) (x.truncate (N+1))
  have hp : arrayPrefix (x.truncate (N+1)) = x.truncate N := rfl
  have he : (@DiscreteArrayProcess.pathPrefix N) =
      (fun ω : ℕ → Array (N+1) => fun t => arrayPrefix (ω t)) := by
    funext ω t
    rfl
  rw [he]
  simpa only [hp,finiteMeasure] using h

def depthMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    Measure DiscreteArrayProcess.TraceDepthTrajectory :=
  LevelDiscreteArrayPath.ProjectiveTower.measure (finiteMeasure b step hs x) (fun N => @DiscreteArrayProcess.pathPrefix N)

instance depthMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) : IsProbabilityMeasure (depthMeasure b step hs x) := by
  unfold depthMeasure
  infer_instance

theorem depthMeasure_marginal (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N : ℕ) :
    (depthMeasure b step hs x).map (fun x => x N) = finiteMeasure b step hs x N :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_marginal DiscreteArrayProcess.measurable_pathPrefix
    (finiteMeasure_prefix b step hs x) N

theorem depthMeasure_coherent (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    ∀ᵐ x ∂depthMeasure b step hs x, DiscreteArrayProcess.Coherent x :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_coherent DiscreteArrayProcess.measurable_pathPrefix
    (finiteMeasure_prefix b step hs x)

/-- The actual probability law on infinite legal arrays at every discrete time. -/
def pathMeasure (b : ℕ → Rates) (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    Measure (ℕ → InfiniteArray) := (depthMeasure b step hs x).map DiscreteArrayProcess.depthPathToArray

instance pathMeasure_probability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) : IsProbabilityMeasure (pathMeasure b step hs x) := by
  unfold pathMeasure
  infer_instance

private theorem measurable_truncate (N : ℕ) : Measurable (fun x : InfiniteArray => x.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun x : InfiniteArray => x.truncate M) ⊤) N)

/-- Every full finite-depth history cylinder has the literal matrix-power
mass of the common level-dependent update, in its original time order. -/
theorem pathMeasure_cylinder (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N m : ℕ)
    (times : Fin (m+1) → ℕ) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((pathMeasure b step hs x) {ω | ∀ i, (ω (times i)).truncate N=states i}).toReal =
      finiteHistoryWeight (transition b step) (x.truncate N) times states := by
  have hmeas : MeasurableSet {ω : ℕ → InfiniteArray | ∀ i, (ω (times i)).truncate N=states i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_truncate N).comp (measurable_pi_apply _)) measurable_const
  rw [pathMeasure,Measure.map_apply DiscreteArrayProcess.measurable_depthPathToArray hmeas]
  have he : DiscreteArrayProcess.depthPathToArray ⁻¹'
      {ω : ℕ → InfiniteArray | ∀ i, (ω (times i)).truncate N=states i} =ᵐ[depthMeasure b step hs x]
      (fun x : DiscreteArrayProcess.TraceDepthTrajectory => x N) ⁻¹'
        {ω | ∀ i, ω (times i)=states i} := by
    filter_upwards [depthMeasure_coherent b step hs x] with x hx
    simp only [mem_preimage,mem_ofPred_eq,DiscreteArrayProcess.truncate_depthPathToArray hx]
  rw [measure_congr he,← Measure.map_apply (measurable_pi_apply N) (by measurability),depthMeasure_marginal]
  exact finiteMeasure_cylinder b step hs x N m times states htimes

/-- Exact arbitrary-start law, with all finite-depth and time cylinders. -/
def PathLaw (b : ℕ → Rates) (step : DiscreteStep) (x : InfiniteArray)
    (μ : Measure (ℕ → InfiniteArray)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ N m (times : Fin (m+1) → ℕ) (states : Fin (m+1) → Array N),
    Monotone times → (μ {ω | ∀ i, (ω (times i)).truncate N=states i}).toReal =
      finiteHistoryWeight (transition b step) (x.truncate N) times states

theorem pathMeasure_law (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    PathLaw b step x (pathMeasure b step hs x) :=
  ⟨inferInstance,pathMeasure_cylinder b step hs x⟩

theorem exists_pathMeasure (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) :
    ∃ μ : Measure (ℕ → InfiniteArray), PathLaw b step x μ :=
  ⟨pathMeasure b step hs x,pathMeasure_law b step hs x⟩

end HeightDualityDiscretePath
end InhomogeneousModels
