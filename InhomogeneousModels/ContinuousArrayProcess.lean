module

public import InhomogeneousModels.ContinuousArrayAdapter
public import InhomogeneousModels.Correlations
public import DetStructures.ArrayPath.Main

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

private def decodeDetState {N : ℕ} (x : DetStructures.State N) : Array N :=
  if hx : DetStructures.Admissible x then ⟨fromDetState x, fromDetState_legal hx⟩
    else packed N

                                                                  
                                                                        
def continuousPathToArray (ω : DetStructures.ArrayPath.Space) (t : ℝ≥0) : InfiniteArray where
  data n i := DetStructures.ArrayPath.eval (t : ℝ) ω n i.val
  legal N := fromDetState_legal (DetStructures.ArrayPath.eval_admissible ω (t : ℝ) N)

private theorem truncate_continuousPathToArray (ω : DetStructures.ArrayPath.Space)
    (t : ℝ≥0) (N : ℕ) :
    (continuousPathToArray ω t).truncate N =
      decodeDetState (DetStructures.restrict N (DetStructures.ArrayPath.eval (t : ℝ) ω)) := by
  unfold decodeDetState
  rw [dite_eq_left (DetStructures.ArrayPath.eval_admissible ω (t : ℝ) N)]
  rfl

theorem continuousPathToArray_measurable : Measurable continuousPathToArray := by
  apply Measurable.of_eval
  intro t
  apply measurable_iff_comap_le.mpr
  change (⨆ N : ℕ, MeasurableSpace.comap (fun z : InfiniteArray => z.truncate N) ⊤).comap
    (fun ω => continuousPathToArray ω t) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro N
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  rw [show (fun z : InfiniteArray => z.truncate N) ∘ (fun ω => continuousPathToArray ω t) =
    fun ω => decodeDetState (DetStructures.restrict N (DetStructures.ArrayPath.eval (t : ℝ) ω)) from
      funext (fun ω => truncate_continuousPathToArray ω t N)]
  exact (measurable_of_countable (@decodeDetState N)).comp
    (DetStructures.ArrayPath.measurable_finite_eval N (t : ℝ))

def packedContinuousPathMeasure (a : Rates) : Measure (ℝ≥0 → InfiniteArray) :=
  (DetStructures.ArrayPath.packedProcessMeasure a.toDetEnvironment).map continuousPathToArray

instance packedContinuousPathMeasure_isProbability (a : Rates) :
    IsProbabilityMeasure (packedContinuousPathMeasure a) := by
  unfold packedContinuousPathMeasure
  constructor
  rw [Measure.map_apply continuousPathToArray_measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem continuousPath_cylinder_equiv (N m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (states : Fin (m + 1) → Array N) :
    continuousPathToArray ⁻¹' {z | ∀ j, (z (times j)).truncate N = states j} =
      {ω | (fun j => DetStructures.restrict N (DetStructures.ArrayPath.eval (times j) ω)) =
        fun j => toDetState (states j).val} := by
  ext ω
  change (∀ j, (continuousPathToArray ω (times j)).truncate N = states j) ↔ _
  change _ ↔ (fun j => DetStructures.restrict N (DetStructures.ArrayPath.eval (times j) ω)) =
    fun j => toDetState (states j).val
  rw [funext_iff]
  apply forall_congr'
  intro j
  let d := DetStructures.restrict N (DetStructures.ArrayPath.eval (times j) ω)
  have hd : DetStructures.Admissible d := DetStructures.ArrayPath.eval_admissible ω (times j) N
  rw [truncate_continuousPathToArray, show decodeDetState d = ⟨fromDetState d, fromDetState_legal hd⟩ by
      simp [decodeDetState, hd]]
  constructor
  · intro h
    have hvals := congrArg (fun z : Array N => toDetState z.val) h
    simpa only [toDetState_fromDetState hd] using hvals
  · intro h
    exact Subtype.ext ((congrArg fromDetState h).trans (fromDetState_toDetState _))

theorem measurable_array_cylinder (N m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (states : Fin (m + 1) → Array N) :
    MeasurableSet {z : ℝ≥0 → InfiniteArray | ∀ j, (z (times j)).truncate N = states j} := by
  rw [show {z : ℝ≥0 → InfiniteArray | ∀ j, (z (times j)).truncate N = states j} =
    ⋂ j : Fin (m + 1), {z : ℝ≥0 → InfiniteArray | (z (times j)).truncate N = states j} from by
      ext z; simp]
  apply MeasurableSet.iInter
  intro j
  have htrunc : Measurable (fun z : InfiniteArray => z.truncate N) :=
    (comap_measurable _).mono (le_iSup
      (fun M : ℕ => MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N) le_rfl
  exact (htrunc.comp (measurable_pi_apply (times j))) (measurableSet_singleton _)

/-- Transfer the exact finite-depth path laws through the legal-state
equivalence, with the clock equality as a separate input. -/
theorem packedArrayBirthPathLaw_of_clock (a : Rates)
    (hclock : ∀ (N : ℕ) (t : ℝ) (x y : Array N),
      arrayBirth a t x y = DetStructures.pushBlock a.toDetEnvironment N t
        (toDetState x.val) (toDetState y.val)) :
    PackedArrayPathLaw (fun N => arrayContinuous N a) (packedContinuousPathMeasure a) := by
  refine ⟨inferInstance, ?_⟩
  intro N m times states htimes htime
  let S : Fin (m + 1) → DetStructures.State N := fun j => toDetState (states j).val
  let E := a.toDetEnvironment
  let P := DetStructures.pushBlock E N
  have hnonneg (t : ℝ) (ht : 0 ≤ t) (d e : DetStructures.State N) : 0 ≤ P t d e :=
    (DetStructures.pushBlock_countingProbability E N t ht d).1 e
  have hFDD : DetStructures.fdd P (fun b => (DetStructures.ArrayPath.packedFamily N b).toReal)
      (fun j => (times j : ℝ)) S =
    P (times 0) (DetStructures.packed N) (S 0) *
      ∏ j : Fin m, P ((times j.succ : ℝ) - times j.castSucc) (S j.castSucc) (S j.succ) := by
    unfold DetStructures.fdd
    congr 1
    rw [tsum_eq_single (DetStructures.packed N)]
    · simp [DetStructures.ArrayPath.packedFamily, PMF.pure_apply]
    · intro b hb
      simp [DetStructures.ArrayPath.packedFamily, PMF.pure_apply, hb]
  have hpos : 0 ≤ DetStructures.fdd P (fun b => (DetStructures.ArrayPath.packedFamily N b).toReal)
      (fun j => (times j : ℝ)) S := by
    rw [hFDD]
    apply mul_nonneg (hnonneg _ (times 0).property _ _)
    refine Finset.prod_nonneg fun j _ => hnonneg _ ?_ _ _
    exact sub_nonneg.mpr (htimes.monotone (Fin.castSucc_lt_succ (i := j)).le)
  unfold packedContinuousPathMeasure
  rw [Measure.map_apply continuousPathToArray_measurable (measurable_array_cylinder N m times states),
    continuousPath_cylinder_equiv N m times states,
    (DetStructures.ArrayPath.packedProcess_processLaw E).2 N m times htimes.monotone S,
    ENNReal.toReal_ofReal hpos, hFDD]
  simp only [finiteHistoryWeight, arrayContinuous, hclock, NNReal.coe_zero, sub_zero, toDetState_packed, P, S, E]

end InhomogeneousModels
