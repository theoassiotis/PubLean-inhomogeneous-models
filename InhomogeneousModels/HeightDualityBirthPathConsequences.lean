module

public import InhomogeneousModels.HeightDualityBirthPath

/-! Concrete arbitrary-start realization for the all-time arguments in §11.
The probability space is the countable tower of rational traces. Regularity is
asserted on this space, where the decoder supplies literal paths at every time. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace InhomogeneousModels.HeightDualityBirthPath
open LevelBirthArray DetStructures.ArrayPath
open LevelBirthArrayPath (step step_probability)

/-- An explicit realization on the countable-depth rational-track space. -/
def realization (ω : TraceDepthTrajectory) : ℝ≥0 → InfiniteArray :=
  continuousPathToArray (toPath ω)

theorem measurable_realization : Measurable realization :=
  continuousPathToArray_measurable.comp measurable_toPath

theorem pathMeasure_eq_map_realization (b : ℕ → Rates) (x : InfiniteArray) :
    pathMeasure b x = (depthMeasure b x).map realization := by
  rw [pathMeasure, processMeasure, Measure.map_map continuousPathToArray_measurable measurable_toPath]
  rfl

/-- Every realized coordinate increases in time, including the decoder's null
fallback. This is a statement about literal paths on the actual probability space. -/
theorem realization_monotone (ω : TraceDepthTrajectory) (s t : ℝ≥0) (hst : s ≤ t)
    (n : ℕ) (i : Fin (n+1)) :
    (realization ω s).data n i ≤ (realization ω t).data n i := by
  by_cases hω : GoodTower ω
  · change eval (s : ℝ) (toPath ω) n i.val ≤ eval (t : ℝ) (toPath ω) n i.val
    rw [toPath_eval_of_good ω hω, toPath_eval_of_good ω hω]
    change DetStructures.entry (decodeFinite (ω (max n i.val + 1)) (s : ℝ)) n i.val ≤
      DetStructures.entry (decodeFinite (ω (max n i.val + 1)) (t : ℝ)) n i.val
    have hn : n < max n i.val + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hi : i.val < max n i.val + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    simp only [DetStructures.entry, dite_eq_left hn, dite_eq_left hi]
    exact monotone_decodeFinite _ (show (s : ℝ) ≤ (t : ℝ) from hst) _ _
  · simp [realization, continuousPathToArray, toPath, hω, packedPath, eval]

theorem realization_ae_monotone (b : ℕ → Rates) (x : InfiniteArray) :
    ∀ᵐ ω ∂depthMeasure b x, ∀ s t : ℝ≥0, s ≤ t → ∀ n (i : Fin (n+1)),
      (realization ω s).data n i ≤ (realization ω t).data n i :=
  Filter.Eventually.of_forall realization_monotone

/-- The realized trajectory has a typed, legal càdlàg extension to all real times. -/
theorem realization_cadlag (ω : TraceDepthTrajectory) :
    IsCadlag (fun t : ℝ => eval t (toPath ω)) :=
  eval_isCadlag (toPath ω)

theorem realization_cylinder (b : ℕ → Rates) (x : InfiniteArray) (N m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    ((depthMeasure b x) {ω | ∀ j, (realization ω (times j)).truncate N = states j}).toReal =
      finiteHistoryWeight (LevelBirthArrayPath.transition b) (x.truncate N) times states := by
  have h := pathMeasure_cylinder b x N m times states htimes
  rw [pathMeasure_eq_map_realization, Measure.map_apply measurable_realization
    (measurable_array_cylinder N m times states)] at h
  exact h

/-- The prescribed initial condition, simultaneously at every finite depth. -/
theorem realization_ae_initial_truncate (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    ∀ᵐ ω ∂depthMeasure b x, (realization ω 0).truncate N = x.truncate N := by
  have h := realization_cylinder b x N 0 (fun _ => 0) (fun _ => x.truncate N) monotone_const
  have hr : ((depthMeasure b x) {ω | (realization ω 0).truncate N = x.truncate N}).toReal = 1 := by
    simpa [finiteHistoryWeight, LevelBirthArrayPath.transition, birth_zero, delta] using h

  have hm : MeasurableSet {ω : TraceDepthTrajectory |
      (realization ω 0).truncate N = x.truncate N} := by
    have hc := measurable_array_cylinder N 0 (fun _ => 0) (fun _ => x.truncate N)
    simpa using measurable_realization hc
  apply (mem_ae_iff_prob_eq_one hm).2
  exact (ENNReal.toReal_eq_one_iff _).1 hr

/-- The actual array at zero equals the specified infinite array. -/
theorem realization_ae_initial (b : ℕ → Rates) (x : InfiniteArray) :
    ∀ᵐ ω ∂depthMeasure b x, realization ω 0 = x := by
  have h : ∀ᵐ ω ∂depthMeasure b x, ∀ N, (realization ω 0).truncate N = x.truncate N := by
    rw [ae_all_iff]
    exact realization_ae_initial_truncate b x
  filter_upwards [h] with ω hω
  have hd : (realization ω 0).data = x.data := by
    funext n i
    exact congrArg (fun z : Array (n+1) => z.val ⟨n, Nat.lt_succ_self n⟩ i) (hω (n+1))
  cases he : realization ω 0
  cases x
  rw [he] at hd
  simpa only [InfiniteArray.mk.injEq] using hd


end InhomogeneousModels.HeightDualityBirthPath
