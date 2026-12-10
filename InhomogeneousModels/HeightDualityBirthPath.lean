module

public import InhomogeneousModels.HeightDualityBirthPathConsistency
public import InhomogeneousModels.LevelBirthArrayPath

/-! Actual arbitrary-start infinite-depth level-dependent birth paths. Consistency is
at the level of whole rational trajectories; the checked decoder produces
legal càdlàg arrays at every real time. No uniform bound over levels is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace InhomogeneousModels.HeightDualityBirthPath
open LevelBirthArray DetStructures.ArrayPath

def depthMeasure (b : ℕ → Rates) (x : InfiniteArray) : Measure TraceDepthTrajectory :=
  LevelDiscreteArrayPath.ProjectiveTower.measure (traceMeasure b x) (fun N => @traceProject N (N+1))

instance depthMeasure_probability (b : ℕ → Rates) (x : InfiniteArray) : IsProbabilityMeasure (depthMeasure b x) := by
  unfold depthMeasure
  infer_instance

theorem depthMeasure_marginal (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    (depthMeasure b x).map (fun ω => ω N)=traceMeasure b x N :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_marginal (fun N => measurable_traceProject N)
    (fun N => traceMeasure_project b x (Nat.le_succ N)) N

theorem depthMeasure_coherent (b : ℕ → Rates) (x : InfiniteArray) : ∀ᵐ ω ∂depthMeasure b x, CoherentTrace ω :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_coherent (fun N => measurable_traceProject N)
    (fun N => traceMeasure_project b x (Nat.le_succ N))

theorem depthMeasure_good (b : ℕ → Rates) (x : InfiniteArray) : ∀ᵐ ω ∂depthMeasure b x, GoodTower ω := by
  have hg : ∀ᵐ ω ∂depthMeasure b x, ∀ N, GoodTrace (ω N) := by
    rw [ae_all_iff]
    intro N
    have h : ∀ᵐ v ∂(depthMeasure b x).map (fun ω => ω N), GoodTrace v := by
      rw [depthMeasure_marginal]
      exact traceMeasure_ae_goodTrace b x N
    exact ae_of_ae_map (measurable_pi_apply N).aemeasurable h
  filter_upwards [depthMeasure_coherent b x,hg] with ω hc hg
  exact ⟨hc,hg⟩

                                                                                  
def processMeasure (b : ℕ → Rates) (x : InfiniteArray) : Measure Space := (depthMeasure b x).map toPath

instance processMeasure_probability (b : ℕ → Rates) (x : InfiniteArray) : IsProbabilityMeasure (processMeasure b x) := by
  unfold processMeasure
  infer_instance

theorem processMeasure_fdd (b : ℕ → Rates) (x : InfiniteArray) (N m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (htimes : Monotone times) (states : Fin (m+1) → DetStructures.State N) :
    processMeasure b x {ω | (fun j => DetStructures.restrict N (eval (times j) ω))=states} =
      ENNReal.ofReal (DetStructures.fdd (squareBirth b N) (DetStructures.delta (initial x N))
        (fun j => (times j : ℝ)) states) := by
  rw [processMeasure,Measure.map_apply measurable_toPath
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_finite_eval N (times j)) measurable_const)]
  have he : toPath ⁻¹' {ω : Space | (fun j => DetStructures.restrict N (eval (times j) ω))=states} =ᵐ[depthMeasure b x]
      {ω : TraceDepthTrajectory | (fun j => decodeFinite (ω N) (times j))=states} := by
    filter_upwards [depthMeasure_good b x] with ω hω
    simp only [mem_preimage,mem_ofPred_eq,restrict_toPath_of_good ω hω]
  rw [measure_congr he]
  change depthMeasure b x ((fun ω : TraceDepthTrajectory => ω N) ⁻¹'
    {v : Trace N | (fun j => decodeFinite v (times j))=states}) = _
  rw [← Measure.map_apply (measurable_pi_apply N)
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_decodeFinite (times j)) measurable_const),
    depthMeasure_marginal]
  exact traceMeasure_decode_fdd b x N times htimes states

                                                                 
def pathMeasure (b : ℕ → Rates) (x : InfiniteArray) : Measure (ℝ≥0 → InfiniteArray) :=
  (processMeasure b x).map continuousPathToArray

instance pathMeasure_probability (b : ℕ → Rates) (x : InfiniteArray) : IsProbabilityMeasure (pathMeasure b x) := by
  unfold pathMeasure
  infer_instance

/-- Full finite-depth real-time cylinders, with exact prescribed initial state
and all repeated-time consistency inherited from the actual clock paths. -/
theorem pathMeasure_cylinder (b : ℕ → Rates) (x : InfiniteArray) (N m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((pathMeasure b x) {ω | ∀ j, (ω (times j)).truncate N=states j}).toReal =
      finiteHistoryWeight (LevelBirthArrayPath.transition b) (x.truncate N) times states := by
  let S : Fin (m+1) → DetStructures.State N := fun j => toDetState (states j).val
  have hpos : 0≤DetStructures.fdd (squareBirth b N) (DetStructures.delta (initial x N))
      (fun j => (times j : ℝ)) S :=
    (DetStructures.MarkovFunctions.fdd_countingProbability (squareBirth b N)
      (squareBirth_countingProbability b N) (DetStructures.delta_countingProbability (initial x N))
      m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij)).1 S
  rw [pathMeasure,Measure.map_apply continuousPathToArray_measurable
    (measurable_array_cylinder N m times states),continuousPath_cylinder_equiv,
    processMeasure_fdd b x N m times htimes,ENNReal.toReal_ofReal hpos,DetStructures.Path.fdd_delta]
  simp only [finiteHistoryWeight,LevelBirthArrayPath.transition,tsub_zero,birth_eq_squareBirth,initial,S]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [NNReal.coe_sub (htimes j.castSucc_le_succ)]

/-- Arbitrary-start finite-dimensional law, with repeated times permitted. -/
def PathLaw (b : ℕ → Rates) (x : InfiniteArray) (μ : Measure (ℝ≥0 → InfiniteArray)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (N m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → Array N), Monotone times →
    (μ {ω | ∀ j, (ω (times j)).truncate N = states j}).toReal =
      finiteHistoryWeight (LevelBirthArrayPath.transition b) (x.truncate N) times states

theorem pathMeasure_law (b : ℕ → Rates) (x : InfiniteArray) :
    PathLaw b x (pathMeasure b x) :=
  ⟨inferInstance, pathMeasure_cylinder b x⟩

theorem exists_pathMeasure (b : ℕ → Rates) (x : InfiniteArray) :
    ∃ μ : Measure (ℝ≥0 → InfiniteArray), PathLaw b x μ :=
  ⟨pathMeasure b x, pathMeasure_law b x⟩

end InhomogeneousModels.HeightDualityBirthPath
