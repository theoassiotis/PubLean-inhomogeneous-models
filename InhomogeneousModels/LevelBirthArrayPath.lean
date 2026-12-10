module

public import InhomogeneousModels.LevelBirthArrayPathConsistency

/-! Actual packed infinite-depth level-dependent birth paths. Consistency is
at the level of whole rational trajectories; the checked decoder produces
legal càdlàg arrays at every real time. No uniform bound over levels is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace InhomogeneousModels.LevelBirthArrayPath
open LevelBirthArray DetStructures.ArrayPath

def depthMeasure (b : ℕ → Rates) : Measure TraceDepthTrajectory :=
  LevelDiscreteArrayPath.ProjectiveTower.measure (traceMeasure b) (fun N => @traceProject N (N+1))

instance depthMeasure_probability (b : ℕ → Rates) : IsProbabilityMeasure (depthMeasure b) := by
  unfold depthMeasure
  infer_instance

theorem depthMeasure_marginal (b : ℕ → Rates) (N : ℕ) :
    (depthMeasure b).map (fun ω => ω N)=traceMeasure b N :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_marginal (fun N => measurable_traceProject N)
    (fun N => traceMeasure_project b (Nat.le_succ N)) N

theorem depthMeasure_coherent (b : ℕ → Rates) : ∀ᵐ ω ∂depthMeasure b, CoherentTrace ω :=
  LevelDiscreteArrayPath.ProjectiveTower.measure_coherent (fun N => measurable_traceProject N)
    (fun N => traceMeasure_project b (Nat.le_succ N))

theorem depthMeasure_good (b : ℕ → Rates) : ∀ᵐ ω ∂depthMeasure b, GoodTower ω := by
  have hg : ∀ᵐ ω ∂depthMeasure b, ∀ N, GoodTrace (ω N) := by
    rw [ae_all_iff]
    intro N
    have h : ∀ᵐ v ∂(depthMeasure b).map (fun ω => ω N), GoodTrace v := by
      rw [depthMeasure_marginal]
      exact traceMeasure_ae_goodTrace b N
    exact ae_of_ae_map (measurable_pi_apply N).aemeasurable h
  filter_upwards [depthMeasure_coherent b,hg] with ω hc hg
  exact ⟨hc,hg⟩

                                                                                  
def processMeasure (b : ℕ → Rates) : Measure Space := (depthMeasure b).map toPath

instance processMeasure_probability (b : ℕ → Rates) : IsProbabilityMeasure (processMeasure b) := by
  unfold processMeasure
  infer_instance

theorem processMeasure_fdd (b : ℕ → Rates) (N m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (htimes : Monotone times) (states : Fin (m+1) → DetStructures.State N) :
    processMeasure b {ω | (fun j => DetStructures.restrict N (eval (times j) ω))=states} =
      ENNReal.ofReal (DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
        (fun j => (times j : ℝ)) states) := by
  rw [processMeasure,Measure.map_apply measurable_toPath
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_finite_eval N (times j)) measurable_const)]
  have he : toPath ⁻¹' {ω : Space | (fun j => DetStructures.restrict N (eval (times j) ω))=states} =ᵐ[depthMeasure b]
      {ω : TraceDepthTrajectory | (fun j => decodeFinite (ω N) (times j))=states} := by
    filter_upwards [depthMeasure_good b] with ω hω
    simp only [mem_preimage,mem_ofPred_eq,restrict_toPath_of_good ω hω]
  rw [measure_congr he]
  change depthMeasure b ((fun ω : TraceDepthTrajectory => ω N) ⁻¹'
    {v : Trace N | (fun j => decodeFinite v (times j))=states}) = _
  rw [← Measure.map_apply (measurable_pi_apply N)
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_decodeFinite (times j)) measurable_const),
    depthMeasure_marginal]
  exact traceMeasure_decode_fdd b N times htimes states

                                                                 
def packedMeasure (b : ℕ → Rates) : Measure (ℝ≥0 → InfiniteArray) :=
  (processMeasure b).map continuousPathToArray

instance packedMeasure_probability (b : ℕ → Rates) : IsProbabilityMeasure (packedMeasure b) := by
  unfold packedMeasure
  infer_instance

def transition {N : ℕ} (b : ℕ → Rates) (s t : ℝ≥0) : Array N → Array N → ℝ :=
  birth b ((t-s : ℝ≥0) : ℝ)

/-- Full finite-depth real-time cylinders, with exact packed initial state
and all repeated-time consistency inherited from the actual clock paths. -/
theorem packedMeasure_cylinder (b : ℕ → Rates) (N m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((packedMeasure b) {ω | ∀ j, (ω (times j)).truncate N=states j}).toReal =
      finiteHistoryWeight (transition b) (packed N) times states := by
  let S : Fin (m+1) → DetStructures.State N := fun j => toDetState (states j).val
  have hpos : 0≤DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
      (fun j => (times j : ℝ)) S :=
    (DetStructures.MarkovFunctions.fdd_countingProbability (squareBirth b N)
      (squareBirth_countingProbability b N) (DetStructures.delta_countingProbability (DetStructures.packed N))
      m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij)).1 S
  rw [packedMeasure,Measure.map_apply continuousPathToArray_measurable
    (measurable_array_cylinder N m times states),continuousPath_cylinder_equiv,
    processMeasure_fdd b N m times htimes,ENNReal.toReal_ofReal hpos,DetStructures.Path.fdd_delta]
  simp only [finiteHistoryWeight,transition,tsub_zero,birth_eq_squareBirth,toDetState_packed,S]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [NNReal.coe_sub (htimes j.castSucc_le_succ)]

theorem packedMeasure_law (b : ℕ → Rates) :
    PackedArrayPathLaw (fun _ => transition b) (packedMeasure b) := by
  refine ⟨inferInstance,?_⟩
  intro N m times states htimes _
  exact packedMeasure_cylinder b N m times states htimes.monotone

/-- Exact unconditional existence for arbitrary level environments. -/
theorem exists_packedMeasure (b : ℕ → Rates) :
    ∃ μ : Measure (ℝ≥0 → InfiniteArray),
      PackedArrayPathLaw (fun (N : ℕ) (s t : ℝ≥0) =>
        @LevelBirthArray.birth N b ((t-s : ℝ≥0) : ℝ)) μ :=
  ⟨packedMeasure b,packedMeasure_law b⟩

end InhomogeneousModels.LevelBirthArrayPath
