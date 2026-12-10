module

public import KM.Graphical.BlockRawSurvivorFDD
public import KM.Graphical.BlockRawAtoms

/-! The live part of every finite grid of the raw process is the finite
projection of the actual shared-clock law surviving that whole horizon. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockRawSurvivorLaw
open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw BlockDoobPathHistory

variable {α : Type*} [Countable α] [TopologicalSpace (Option α)]
  [DiscreteTopology (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)]

def tupleMeasure (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) : Measure (Fin m → Option α) :=
  (finitePMF P x (Finset.univ.image times)).toMeasure.map
    (fun z i => z ⟨times i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)

theorem tupleMeasure_atom (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times) (z : Fin m → Option α) :
    tupleMeasure P x times {z} = historyPMF P x (durations 0 (List.ofFn times)) (List.ofFn z) := by
  rw [tupleMeasure, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  convert finitePMF_atom_ofFn P x times ht z using 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]

theorem finite_live_restriction (P : ℝ≥0 → Option α → PMF (Option α)) (a : α)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times)
    (μ : Measure (Segment α))
    (hLive : ∀ᵐ f ∂μ, ∀ i, PathSpace.eval (times i) f ≠ none)
    (hAtom : ∀ z : Fin (m+1) → α,
      μ {f | ∀ i, PathSpace.eval (times i) f = some (z i)} =
        P (times 0) (some a) (some (z 0)) *
          ∏ j : Fin m, P (times j.succ-times j.castSucc) (some (z j.castSucc)) (some (z j.succ))) :
    (tupleMeasure P (some a) times).restrict {z | ∀ i, z i ≠ none} =
      μ.map (fun f i => PathSpace.eval (times i) f) := by
  classical
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton _),
    Measure.map_apply (Measurable.of_eval fun i => PathSpace.measurable_eval (times i))
      (measurableSet_singleton _)]
  by_cases hz : ∀ i, z i ≠ none
  · have he : ({z} : Set (Fin (m+1) → Option α)) ∩ {z | ∀ i, z i ≠ none} = {z} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨And.left, fun h => ⟨h, h ▸ hz⟩⟩
    rw [he, tupleMeasure_atom P (some a) times ht z, historyPMF_atom_prod]
    let z' : Fin (m+1) → α := fun i => (z i).getD a
    have hzi (i : Fin (m+1)) : z i = some (z' i) := by
      cases h : z i with
      | none => exact (hz i h).elim
      | some y => simp [z', h]
    have hs : (fun f : Segment α => fun i => PathSpace.eval (times i) f) ⁻¹' {z} =
        {f | ∀ i, PathSpace.eval (times i) f = some (z' i)} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq, hzi]
    rw [hs, hAtom]
    simp only [hzi, tsub_zero]
  · have he : ({z} : Set (Fin (m+1) → Option α)) ∩ {z | ∀ i, z i ≠ none} = ∅ := by
      ext v
      constructor
      · intro hv
        have heq : v = z := hv.1
        exact (hz (heq ▸ hv.2)).elim
      · intro hv
        exact hv.elim
    rw [he, measure_empty]
    symm
    apply measure_mono_null (t := {f : Segment α | ¬ ∀ i, PathSpace.eval (times i) f ≠ none})
    · intro f hf hfl
      apply hz
      intro i
      have heq : (fun j => PathSpace.eval (times j) f) = z := hf
      simpa only [congrFun heq i] using hfl i
    · exact (ae_iff.mp hLive)

/-- Exact finite-grid live restriction for the raw Up process. -/
theorem up_finite_live_restriction (R : Rates) (hA : AdmissibleRates R) {n m : ℕ}
    (a : UpState R n) (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times) :
    (tupleMeasure (upRow R hA) (some a) times).restrict {z | ∀ i, z i ≠ none} =
      (upSurvivalLaw R hA (times (Fin.last m)) a).map
        (fun f i => PathSpace.eval (times i) f) := by
  apply finite_live_restriction _ a times ht
  · filter_upwards [ae_upSurvivalLaw_live R hA (times (Fin.last m)) a] with f hf i
    exact hf (times i) (times i).property (ht.monotone (Fin.le_last i))
  · intro z
    exact BlockRawSurvivorFDD.upSurvivalLaw_fdd R hA a times ht.monotone z

/-- Exact finite-grid live restriction for the raw Same process. -/
theorem same_finite_live_restriction (R : Rates) (hA : AdmissibleRates R) {n m : ℕ}
    (a : SameState R n) (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times) :
    (tupleMeasure (sameRow R hA) (some a) times).restrict {z | ∀ i, z i ≠ none} =
      (sameSurvivalLaw R hA (times (Fin.last m)) a).map
        (fun f i => PathSpace.eval (times i) f) := by
  apply finite_live_restriction _ a times ht
  · filter_upwards [ae_sameSurvivalLaw_live R hA (times (Fin.last m)) a] with f hf i
    exact hf (times i) (times i).property (ht.monotone (Fin.le_last i))
  · intro z
    exact BlockRawSurvivorFDD.sameSurvivalLaw_fdd R hA a times ht.monotone z

end KM.Graphical.BlockRawSurvivorLaw
