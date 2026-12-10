module

public import InhomogeneousModels.MixedPackedLawTower

/-! The actual mixed packed terminal law in Theorem 2.9, arXiv:2310.18055v2.
This construction follows the literal source order α, then β, then the
continuous birth block. It uses normalized depth-consistent transition laws,
independently of the later determinant/Gibbs identification. -/
@[expose] public section
open MeasureTheory Set
open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace MixedPackedLaw

def terminalPMF (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) (N : ℕ) :
    PMF (Array N) :=
  ⟨fun y => ENNReal.ofReal (packedTerminalMass a α β t y), by
    have hw := packedTerminalMass_countingProbability a α β t hα hβ N
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hw.1 hw.2.1, hw.2.2, ENNReal.ofReal_one]⟩

def terminalFiniteMeasure (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) (N : ℕ) :
    Measure (Array N) := (terminalPMF a α β t hα hβ N).toMeasure

instance terminalFiniteMeasure_probability (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) (N : ℕ) :
    IsProbabilityMeasure (terminalFiniteMeasure a α β t hα hβ N) := by
  unfold terminalFiniteMeasure
  infer_instance

@[simp] theorem terminalFiniteMeasure_singleton (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    (N : ℕ) (y : Array N) :
    terminalFiniteMeasure a α β t hα hβ N {y} = ENNReal.ofReal (packedTerminalMass a α β t y) :=
  PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)

/-- The actual finite probability measures project to one another. -/
theorem terminalFiniteMeasure_consistent (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) :
    ArrayTower.Consistent (terminalFiniteMeasure a α β t hα hβ) := by
  intro N
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_countable arrayPrefix) (measurableSet_singleton y)]
  rw [terminalFiniteMeasure, PMF.toMeasure_apply _
    ((measurable_of_countable arrayPrefix) (measurableSet_singleton y))]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  have hw := packedTerminalMass_countingProbability a α β t hα hβ (N+1)
  have hn (z : Array (N+1)) : 0 ≤ if arrayPrefix z = y then packedTerminalMass a α β t z else 0 := by
    split_ifs <;> first | exact hw.1 _ | exact le_rfl
  have hs : Summable (fun z : Array (N+1) => if arrayPrefix z = y then
      packedTerminalMass a α β t z else 0) :=
    Summable.of_nonneg_of_le hn (fun z => by split_ifs <;> first | exact le_rfl | exact hw.1 _) hw.2.1
  calc
    _ = ∑' z : Array (N+1), ENNReal.ofReal
        (if arrayPrefix z = y then packedTerminalMass a α β t z else 0) := by
      apply tsum_congr
      intro z
      by_cases hz : arrayPrefix z = y <;> simp [hz, terminalPMF]
      rfl
    _ = ENNReal.ofReal (∑' z : Array (N+1), if arrayPrefix z = y then
        packedTerminalMass a α β t z else 0) := (ENNReal.ofReal_tsum_of_nonneg hn hs).symm
    _ = ENNReal.ofReal (packedTerminalMass a α β t y) := by
      congr 1
      have h := packedTerminalMass_prefix_tsum a α β t hα hβ N y
      unfold DetStructures.countingPushforward at h
      convert h using 1
      apply tsum_congr
      intro z
      by_cases hz : arrayPrefix z = y <;> simp [hz]
    _ = _ := (terminalFiniteMeasure_singleton a α β t hα hβ N y).symm

/-- The actual infinite-depth mixed packed terminal probability measure. -/
def packedMixedMeasure (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) :
    Measure InfiniteArray := ArrayTower.limitMeasure (terminalFiniteMeasure a α β t hα hβ)

instance packedMixedMeasure_probability (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) :
    IsProbabilityMeasure (packedMixedMeasure a α β t hα hβ) := by
  unfold packedMixedMeasure
  infer_instance

/-- The literal finite-depth cylinder formula required in Theorem 2.9. -/
theorem packedMixedMeasure_cylinder (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    (N : ℕ) (z : Array N) :
    ((packedMixedMeasure a α β t hα hβ) {y | y.truncate N = z}).toReal =
      packedTerminalMass a α β t z := by
  have hm := ArrayTower.limitMeasure_marginal (terminalFiniteMeasure a α β t hα hβ)
    (terminalFiniteMeasure_consistent a α β t hα hβ) N
  change (packedMixedMeasure a α β t hα hβ).map (fun z => z.truncate N) =
    terminalFiniteMeasure a α β t hα hβ N at hm
  have hmass : (packedMixedMeasure a α β t hα hβ) {y | y.truncate N = z} =
      terminalFiniteMeasure a α β t hα hβ N {z} := by
    rw [← hm, Measure.map_apply (ArrayTower.truncate_measurable N) (measurableSet_singleton z)]
    congr 1
  rw [hmass, terminalFiniteMeasure_singleton,
    ENNReal.toReal_ofReal ((packedTerminalMass_countingProbability a α β t hα hβ N).1 z)]

/-- The actual-law part of Theorem 2.9 for every admissible finite pair of
parameter lists and nonnegative birth time, in the source chronology. -/
theorem exists_packedTerminalMeasure (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) :
    ∃ μ : Measure InfiniteArray, IsProbabilityMeasure μ ∧
      ∀ (N : ℕ) (z : Array N), (μ {y | y.truncate N = z}).toReal = packedTerminalMass a α β t z :=
  ⟨packedMixedMeasure a α β t hα hβ, inferInstance, packedMixedMeasure_cylinder a α β t hα hβ⟩

end MixedPackedLaw
end InhomogeneousModels
