module

public import InhomogeneousModels.LevelBirthArrayPathFinite
public import InhomogeneousModels.LevelDiscreteArrayPathTower
public import InhomogeneousModels.ContinuousArrayProcess
public import DetStructures.ArrayPath.Construction

/-! Actual finite-depth exponential-clock paths from an arbitrary initial array.
The literal birth update and current-site level rates are those of Definition 2.23. Every clock bound is local to its depth. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthPath
open LevelBirthArray
open DetStructures.ArrayPath

open LevelBirthArrayPath (step step_probability)

/-- The square-storage encoding of an arbitrary legal infinite initial array. -/
def initial (x : InfiniteArray) (N : ℕ) : DetStructures.State N :=
  toDetState (x.truncate N).val

theorem initial_admissible (x : InfiniteArray) (N : ℕ) :
    DetStructures.Admissible (initial x N) :=
  toDetState_admissible (x.truncate N).property

/-- Initial conditions commute exactly with restriction in depth. -/
theorem initial_project (x : InfiniteArray) {M N : ℕ} (hMN : M ≤ N) :
    DetStructures.project M (initial x N) = initial x M := by
  funext n i
  have hn : n.val < N := n.isLt.trans_le hMN
  have hi : i.val < N := i.isLt.trans_le hMN
  simp [DetStructures.project, DetStructures.entry, initial, toDetState,
    InfiniteArray.truncate, truncateRaw, hn, hi]

def sampleMeasure (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) : Measure (DetStructures.Path.Sample (DetStructures.State N)) :=
  DetStructures.Path.pathMeasure (clock b N) (step b N) (step_probability b N) (initial x N)

instance sampleMeasure_probability (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) : IsProbabilityMeasure (sampleMeasure b x N) :=
  DetStructures.Path.pathMeasure_probability (clock_pos b N) _ _ _

def traceMeasure (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) : Measure (Trace N) :=
  (sampleMeasure b x N).map traceOfSample

instance traceMeasure_probability (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) : IsProbabilityMeasure (traceMeasure b x N) := by
  unfold traceMeasure
  infer_instance

theorem sampleMeasure_fdd (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (htimes : Monotone times)
    (states : Fin (m+1) → DetStructures.State N) :
    sampleMeasure b x N {ω | (fun j => DetStructures.Path.timeState (times j) ω)=states} =
      ENNReal.ofReal (DetStructures.fdd (squareBirth b N) (DetStructures.delta (initial x N))
        (fun j => (times j : ℝ)) states) :=
  DetStructures.Path.pathMeasure_fdd (clock_pos b N) _ _ _ times htimes states

theorem sampleMeasure_ae_skeleton (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ)
    (P : (ℕ → DetStructures.State N) → Prop)
    (hP : ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N)
      (initial x N), P Z) : ∀ᵐ ω ∂sampleMeasure b x N, P ω.2 := by
  have hmap : (sampleMeasure b x N).map Prod.snd =
      DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N) (initial x N) := by
    let := DetStructures.Path.Clock.clockMeasure_probability (clock_pos b N)
    rw [sampleMeasure,DetStructures.Path.pathMeasure,Measure.map_snd_prod,measure_univ,one_smul]
  apply ae_of_ae_map measurable_snd.aemeasurable
  rw [hmap]
  exact hP

theorem sampleMeasure_ae_monotone (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    ∀ᵐ ω ∂sampleMeasure b x N, Monotone (fun t : ℝ => DetStructures.Path.timeState t ω) := by
  have hs : ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N)
      (initial x N), Monotone Z := by
    filter_upwards [DetStructures.Path.trajectoryMeasure_ae_transitions (step b N)
      (step_probability b N) (initial x N)] with Z hZ
    apply monotone_nat_of_le_succ
    intro k
    by_contra hle
    exact hZ k (LevelBirthArray.squareStep_zero_of_not_le b N _ _ _ hle)
  filter_upwards [sampleMeasure_ae_skeleton b x N _ hs] with ω hω
  intro s t hst
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [DetStructures.Path.timeState,ite_eq_left hG]
    apply hω
    by_cases hs : 0≤s
    · exact DetStructures.Path.Clock.count_mono hG hs hst
    · rw [DetStructures.Path.Clock.count_nonpositive hG (le_of_not_ge hs)]
      exact Nat.zero_le _
  · simp [DetStructures.Path.timeState,hG]

theorem sampleMeasure_ae_admissible (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    ∀ᵐ ω ∂sampleMeasure b x N, ∀ t : ℝ, DetStructures.Admissible (DetStructures.Path.timeState t ω) := by
  have hi : ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N)
      (initial x N), Z 0=initial x N := by
    have h : ∀ᵐ y ∂(DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N)
        (initial x N)).map (fun Z => Z 0), y=initial x N := by
      rw [DetStructures.Path.trajectoryMeasure_initial]
      simp
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  have hs : ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (step b N) (step_probability b N)
      (initial x N), ∀ k, DetStructures.Admissible (Z k) := by
    filter_upwards [hi,DetStructures.Path.trajectoryMeasure_ae_transitions (step b N)
      (step_probability b N) (initial x N)] with Z hzero hstep k
    induction k with
    | zero => rw [hzero]; exact initial_admissible x N
    | succ k ih =>
      by_contra hbad
      exact hstep k (squareStep_admissible_support b N _ _ _ ih hbad)
  filter_upwards [sampleMeasure_ae_skeleton b x N _ hs] with ω hω t
  unfold DetStructures.Path.timeState
  split_ifs <;> apply hω

theorem traceMeasure_ae_goodTrace (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    ∀ᵐ v ∂traceMeasure b x N, GoodTrace v := by
  apply (ae_map_iff (measurable_traceOfSample N).aemeasurable (measurableSet_goodTrace N)).mpr
  filter_upwards [sampleMeasure_ae_monotone b x N,sampleMeasure_ae_admissible b x N] with ω hm ha
  refine ⟨?_,fun q => ha q,?_,traceOfSample_right_plateau ω⟩
  · intro q r hqr
    exact hm (by exact_mod_cast hqr)
  · intro q hq
    change DetStructures.Path.timeState (q : ℝ) ω=DetStructures.Path.timeState ((0 : ℚ) : ℝ) ω
    rw [timeState_nonpositive ω (by exact_mod_cast hq)]
    simpa only [Rat.cast_zero] using (DetStructures.Path.timeState_zero ω).symm

theorem sampleMeasure_ae_decode (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    ∀ᵐ ω ∂sampleMeasure b x N, ∀ t : ℝ,
      decodeFinite (traceOfSample ω) t=DetStructures.Path.timeState t ω := by
  filter_upwards [sampleMeasure_ae_monotone b x N] with ω hm t
  exact decodeFinite_ratTrace hm (sample_cadlag ω).isRightContinuous t

theorem traceMeasure_decode_fdd (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (htimes : Monotone times)
    (states : Fin (m+1) → DetStructures.State N) :
    traceMeasure b x N {v | (fun j => decodeFinite v (times j))=states} =
      ENNReal.ofReal (DetStructures.fdd (squareBirth b N) (DetStructures.delta (initial x N))
        (fun j => (times j : ℝ)) states) := by
  rw [traceMeasure,Measure.map_apply (measurable_traceOfSample N)
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_decodeFinite (times j)) measurable_const)]
  have he : traceOfSample ⁻¹' {v : Trace N | (fun j => decodeFinite v (times j))=states} =ᵐ[sampleMeasure b x N]
      {ω | (fun j => DetStructures.Path.timeState (times j) ω)=states} := by
    filter_upwards [sampleMeasure_ae_decode b x N] with ω hω
    simp only [mem_preimage,mem_ofPred_eq,hω]
  rw [measure_congr he]
  exact sampleMeasure_fdd b x N times htimes states

end InhomogeneousModels.HeightDualityBirthPath
