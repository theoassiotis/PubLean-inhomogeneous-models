module

public import DetStructures.ArrayPath.Construction
public import DetStructures.ArrayPath.Consequences

/-! Final scope boundary: existence and uniqueness of the genuine infinite
interlacing-array process, its actual finite-depth path laws, and packed
determinantal marginals. No further mathematical expansion is required. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace DetStructures.ArrayPath

/-- The author-requested infinite-array process, for arbitrary consistent
admissible finite-depth initial laws, on the actual càdlàg path space. -/
theorem infiniteArrayProcess (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : ∀ N : ℕ, (ρ (N + 1)).map (project N) = ρ N)
    (ha : ∀ (N : ℕ) (a : State N), ρ N a ≠ 0 → Admissible a) :
    ∃! μ : Measure Space, ProcessLaw E ρ μ := construction E ρ hρ ha

/-- The entire finite-depth real-time path, not only one-time marginals,
has precisely the already constructed finite push-block path law. -/
theorem processMeasure_finitePathLaw (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (ha : ∀ N, SupportedAdmissible (ρ N)) (N : ℕ) :
    (processMeasure E ρ).map (fun (ω : Space) (t : ℝ) => restrict N (eval t ω)) =
      (finiteSampleMeasure E N (ρ N)).map
        (fun (ω : Path.Sample (State N)) (t : ℝ) => Path.timeState t ω) :=
  processLaw_finitePathLaw (processMeasure_processLaw E ρ hρ ha) N

theorem processMeasure_initial (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (ha : ∀ N, SupportedAdmissible (ρ N)) (N : ℕ) :
    (processMeasure E ρ).map (fun ω => restrict N (eval 0 ω)) = (ρ N).toMeasure :=
  processLaw_initial (processMeasure_processLaw E ρ hρ ha) N

/-- Finite restrictions agree pathwise, simultaneously at every real time. -/
theorem pathwise_projection (ω : Space) {M N : ℕ} (hMN : M ≤ N) (t : ℝ) :
    project M (restrict N (eval t ω)) = restrict M (eval t ω) :=
  project_restrict hMN (eval t ω)

def packedProcessMeasure (E : Environment) : Measure Space := processMeasure E packedFamily

instance packedProcessMeasure_probability (E : Environment) :
    IsProbabilityMeasure (packedProcessMeasure E) := by
  unfold packedProcessMeasure
  infer_instance

theorem packedProcess_processLaw (E : Environment) :
    ProcessLaw E packedFamily (packedProcessMeasure E) :=
  processMeasure_processLaw E packedFamily packedFamily_consistent packedFamily_supported

/-- Existing fixed-time packed laws are the marginals of one actual infinite
array path, rather than separately chosen measures at different times. -/
theorem packedProcess_packedLaw (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    PackedLaw E t ((packedProcessMeasure E).map (eval t)) :=
  processLaw_packedLaw (packedProcess_processLaw E) t ht

/-- The literal contour determinant describes the point process obtained
from the constructed infinite-array path at every nonnegative time. -/
theorem packedProcess_correlations (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hcontours : GoodContours E R r) :
    Correlations ((packedProcessMeasure E).map (eval t)) (kernel E t R r) :=
  processLaw_packed_correlations (packedProcess_processLaw E) t ht R r hcontours

def deterministicProcessMeasure (E : Environment) (a : InfiniteState) : Measure Space :=
  processMeasure E (deterministicFamily a)

instance deterministicProcessMeasure_probability (E : Environment) (a : InfiniteState) :
    IsProbabilityMeasure (deterministicProcessMeasure E a) := by
  unfold deterministicProcessMeasure
  infer_instance

theorem deterministicProcess_processLaw (E : Environment) (a : InfiniteState)
    (ha : InfiniteAdmissible a) :
    ProcessLaw E (deterministicFamily a) (deterministicProcessMeasure E a) :=
  processMeasure_processLaw E (deterministicFamily a) (deterministicFamily_consistent a)
    (deterministicFamily_supported a ha)

/-- For a deterministic initial infinite array, the actual random path
starts at that array, simultaneously in all cells, almost surely. -/
theorem deterministicProcess_initial (E : Environment) (a : InfiniteState)
    (ha : InfiniteAdmissible a) :
    ∀ᵐ ω ∂deterministicProcessMeasure E a, eval 0 ω = a := by
  have hp (N : ℕ) : ∀ᵐ ω ∂deterministicProcessMeasure E a,
      restrict N (eval 0 ω) = restrict N a := by
    have hmap := processLaw_initial (deterministicProcess_processLaw E a ha) N
    have hdirac : ∀ᵐ b ∂(deterministicProcessMeasure E a).map
        (fun ω => restrict N (eval 0 ω)), b = restrict N a := by
      rw [hmap]
      simp only [deterministicFamily, PMF.toMeasure_pure]
      exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    exact ae_of_ae_map (measurable_finite_eval N 0).aemeasurable hdirac
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  funext n i
  let N := max n i + 1
  have hn : n < N := by dsimp [N]; omega
  have hi : i < N := by dsimp [N]; omega
  exact congrFun (congrFun (hω N) ⟨n, hn⟩) ⟨i, hi⟩

end DetStructures.ArrayPath
