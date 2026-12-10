module

public import DetStructures.Path.Survival
public import DetStructures.Path.Hitting
public import DetStructures.Path.Continuous.FDD
public import DetStructures.KarlinMcGregor

/-! Real-time path interpretation of the Karlin--McGregor determinant.
The path law is the actual product of a random exponential clock and an
infinite unrestricted scan trajectory; survival tests every real time.
Its actual full finite-dimensional laws prove coordinate-process independence. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace DetStructures

/-- Canonical real-time sample space for finitely many pure-birth coordinates. -/
abbrev BirthPathSample (N : ℕ) := Path.Sample (Row N)

/-- Actual clock-and-skeleton law with the unrestricted independent generator. -/
def birthPathMeasure (E : Environment) {N : ℕ} (x : Row N) : Measure (BirthPathSample N) :=
  Path.pathMeasure (KM.jointClock E N) (KM.scanStep E)
    (KM.scanStep_countingProbability E) x

instance birthPathMeasure_isProbabilityMeasure (E : Environment) {N : ℕ} (x : Row N) :
    IsProbabilityMeasure (birthPathMeasure E x) :=
  Path.pathMeasure_probability (KM.jointClock_pos E N) _ _ _

/-- Right-continuous interpolation at the actual random exponential epochs. -/
def birthPath {N : ℕ} (t : ℝ) (ω : BirthPathSample N) : Row N :=
  Path.timeState t ω

theorem measurable_birthPath (N : ℕ) (t : ℝ) : Measurable (birthPath (N := N) t) :=
  Path.measurable_timeState t

theorem birthPath_isCadlag {N : ℕ} (ω : BirthPathSample N) :
    IsCadlag (fun t : ℝ => birthPath t ω) := Path.timeState_isCadlag ω

/-- The constructed process supplies its full scan Markov FDDs, including
positive first observation times and repeated observation times. -/
theorem birthPath_hasScanFDD (E : Environment) {N : ℕ} (x : Row N) :
    Path.HasScanFDD E x (birthPathMeasure E x) (fun t ω => birthPath t ω) :=
  Path.pathMeasure_hasScanFDD E x

/-- Entire coordinate functions on nonnegative real time are independent
random elements of the path space, not merely independent endpoints. -/
theorem birthPath_independent (E : Environment) {N : ℕ} (x : Row N) :
    iIndepFun (fun i (ω : BirthPathSample N) (t : ℝ≥0) => birthPath t ω i)
      (birthPathMeasure E x) :=
  Path.independent_coordinate_processes_of_fdd E x (birthPathMeasure E x)
    (fun t ω => birthPath t ω) (fun t => measurable_birthPath N t) (birthPath_hasScanFDD E x)

/-- Every actual coordinate has the pure-birth finite-dimensional laws for
the same `birth` transition kernel appearing in the determinant. -/
theorem birthPath_coordinate_fdd (E : Environment) {N : ℕ} (x : Row N)
    (i : Fin N) {m : ℕ} (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m + 1) → ℕ) :
    birthPathMeasure E x {ω | (fun j => birthPath (times j) ω i) = states} =
      ENNReal.ofReal (fdd (birth E) (delta (x i)) (fun j => (times j : ℝ)) states) :=
  Path.coordinate_fdd_probability E x (birthPathMeasure E x) (fun t ω => birthPath t ω)
    (fun t => measurable_birthPath N t) (birthPath_hasScanFDD E x) i times hmono states

theorem birthPath_initial (E : Environment) {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂birthPathMeasure E x, birthPath 0 ω = x := by
  letI := Path.Clock.clockMeasure_probability (KM.jointClock_pos E N)
  change ∀ᵐ ω ∂(Path.Clock.clockMeasure (KM.jointClock E N)).prod
    (Path.trajectoryMeasure (KM.scanStep E) (KM.scanStep_countingProbability E) x),
      Path.timeState 0 ω = x
  simp only [Path.timeState_zero]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((measurable_pi_apply 0).comp measurable_snd) measurable_const)).mpr
  exact Filter.Eventually.of_forall fun _ =>
    Path.trajectoryMeasure_initial_ae (KM.scanStep E) (KM.scanStep_countingProbability E) x

/-- The actual first chamber exit, with infinity when there is no exit. -/
def birthExitTime {N : ℕ} (ω : BirthPathSample N) : ℝ≥0∞ :=
  Path.exitTime StrictMono ω

theorem measurable_birthExitTime (N : ℕ) : Measurable (birthExitTime (N := N)) :=
  Path.measurable_exitTime StrictMono

theorem birthExitTime_le_iff {N : ℕ} (ω : BirthPathSample N)
    (t : ℝ) (ht : 0 ≤ t) :
    birthExitTime ω ≤ ENNReal.ofReal t ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ ¬ StrictMono (birthPath s ω) :=
  Path.exitTime_le_iff_exists_unsafe StrictMono ω t ht

/-- The determinant is the probability of the genuine path endpoint and
strict order at every real time from zero through the terminal time. -/
theorem karlinMcGregor_path_probability (E : Environment) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : W N) :
    (birthPathMeasure E x.val).real
      {ω | birthPath t ω = y.val ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ t → StrictMono (birthPath s ω)} =
      Matrix.det (fun i j => birth E t (x.val i) (y.val j)) := by
  change (Path.pathMeasure (KM.jointClock E N) (KM.scanStep E)
    (KM.scanStep_countingProbability E) x.val).real
    (Path.JointEvent StrictMono t y.val) = karlinMcGregor E N t x.val y.val
  rw [Path.jointEvent_real_eq_poisson (KM.jointClock_pos E N)]
  · exact KM.killed_eq_karlinMcGregor E t x y
  · exact ht

/-- Karlin--McGregor with the endpoint and genuine first-exit event displayed
literally as a probability under the constructed real-time path law. -/
theorem karlinMcGregor_before_exit_probability (E : Environment) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : W N) :
    (birthPathMeasure E x.val).real
      {ω | birthPath t ω = y.val ∧ ENNReal.ofReal t < birthExitTime ω} =
      Matrix.det (fun i j => birth E t (x.val i) (y.val j)) := by
  change (birthPathMeasure E x.val).real
    {ω | Path.timeState t ω = y.val ∧ ENNReal.ofReal t < Path.exitTime StrictMono ω} = _
  rw [← Path.jointEvent_eq_before_exit StrictMono t ht y.val]
  exact karlinMcGregor_path_probability E N t ht x y

end DetStructures
