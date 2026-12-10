module

public import DetStructures.Path.Interpolation
public import DetStructures.Path.Discrete
public import DetStructures.Path.PoissonClock.Probability

/-! An actual real-time path on the product of an exponential renewal clock
and an infinite stochastic-matrix trajectory. Bad (null) clocks give a constant
path, making the all-real-times event measurable without completing the measure. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace DetStructures.Path

abbrev Sample (α : Type*) := Clock.Space × (ℕ → α)

def timeState {α : Type*} (t : ℝ) (ω : Sample α) : α :=
  if Clock.GoodClock ω.1 then ω.2 (Clock.count t ω.1) else ω.2 0

theorem timeState_eq_interpolate {α : Type*} (ω : Sample α)
    (hω : Clock.GoodClock ω.1) (t : ℝ) :
    timeState t ω = interpolate (Clock.epoch ω.1) ω.2 t := by
  have hex := Clock.exists_crossing hω t
  simp only [timeState, ite_eq_left hω, interpolate, epochCount, dite_eq_left hex,
    Clock.count_eq_find hex]

theorem timeState_isCadlag {α : Type*} [TopologicalSpace α] (ω : Sample α) :
    IsCadlag (fun t : ℝ => timeState t ω) := by
  by_cases hω : Clock.GoodClock ω.1
  · have he : (fun t : ℝ => timeState t ω) =
        interpolate (Clock.epoch ω.1) ω.2 := by
      funext t
      exact timeState_eq_interpolate ω hω t
    rw [he]
    exact interpolate_isCadlag _ _ (Clock.strictMono_epoch hω.1)
      (Clock.epoch_zero _) (Clock.exists_crossing hω)
  · simp only [timeState, ite_eq_right hω]
    exact IsCadlag.const

theorem timeState_zero {α : Type*} (ω : Sample α) : timeState 0 ω = ω.2 0 := by
  by_cases hω : Clock.GoodClock ω.1
  · rw [timeState, ite_eq_left hω]
    have h := Clock.count_epoch hω 0
    simpa only [Clock.epoch_zero] using congrArg ω.2 h
  · simp [timeState, hω]

theorem measurable_timeState {α : Type*} [MeasurableSpace α] (t : ℝ) :
    Measurable (timeState (α := α) t) := by
  have heval : Measurable (fun p : ℕ × (ℕ → α) => p.2 p.1) :=
    measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
  exact (heval.comp ((Clock.measurable_count t).comp measurable_fst |>.prodMk measurable_snd)).ite
    (Clock.measurableSet_goodClock.preimage measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Independent clock and skeleton, both already constructed probability laws. -/
def pathMeasure (c : ℝ) (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) : Measure (Sample α) :=
  (Clock.clockMeasure c).prod (trajectoryMeasure p hp x)

theorem pathMeasure_probability {c : ℝ} (hc : 0 < c) (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    IsProbabilityMeasure (pathMeasure c p hp x) := by
  letI := Clock.clockMeasure_probability hc
  unfold pathMeasure
  infer_instance

/-- All real times in the closed interval are tested. -/
def SurvivalEvent (safe : α → Prop) (t : ℝ) : Set (Sample α) :=
  {ω | ∀ s : ℝ, 0 ≤ s → s ≤ t → safe (timeState s ω)}

def JointEvent (safe : α → Prop) (t : ℝ) (y : α) : Set (Sample α) :=
  {ω | timeState t ω = y ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → safe (timeState s ω)}

theorem timeState_survival_iff (safe : α → Prop) (ω : Sample α)
    (hω : Clock.GoodClock ω.1) (t : ℝ) (ht : 0 ≤ t) :
    ω ∈ SurvivalEvent safe t ↔ ∀ n ≤ Clock.count t ω.1, safe (ω.2 n) := by
  have he : (fun s => timeState s ω) = interpolate (Clock.epoch ω.1) ω.2 := by
    funext s
    exact timeState_eq_interpolate ω hω s
  have hex := Clock.exists_crossing hω t
  change (∀ s : ℝ, 0 ≤ s → s ≤ t → safe ((fun u => timeState u ω) s)) ↔ _
  rw [he, interpolate_survival_iff safe _ _ (Clock.strictMono_epoch hω.1)
    (Clock.epoch_zero _) t ht hex]
  simp only [epochCount, dite_eq_left hex, Clock.count_eq_find hex]

theorem jointEvent_decomposition (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (y : α) :
    JointEvent safe t y =
      (⋃ n : ℕ, {a : Clock.Space | Clock.GoodClock a ∧ Clock.count t a = n} ×ˢ
        PrefixEvent safe n y) ∪
      ({a : Clock.Space | ¬ Clock.GoodClock a} ×ˢ PrefixEvent safe 0 y) := by
  ext ω
  simp only [mem_union, mem_iUnion, mem_prod, mem_setOf_eq]
  change (timeState t ω = y ∧ ω ∈ SurvivalEvent safe t) ↔
    ((∃ n : ℕ, (Clock.GoodClock ω.1 ∧ Clock.count t ω.1 = n) ∧
      ω.2 ∈ PrefixEvent safe n y) ∨
      (¬ Clock.GoodClock ω.1 ∧ ω.2 ∈ PrefixEvent safe 0 y))
  by_cases hω : Clock.GoodClock ω.1
  · rw [timeState_survival_iff safe ω hω t ht]
    simp [timeState, hω, PrefixEvent]
  · have hs : ω ∈ SurvivalEvent safe t ↔ safe (ω.2 0) := by
      change (∀ s : ℝ, 0 ≤ s → s ≤ t → safe (timeState s ω)) ↔ _
      simp only [timeState, ite_eq_right hω]
      exact ⟨fun h => h 0 le_rfl ht, fun h _ _ _ => h⟩
    rw [hs]
    simp [timeState, hω, PrefixEvent]

theorem measurableSet_jointEvent (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (y : α) :
    MeasurableSet (JointEvent safe t y) := by
  rw [jointEvent_decomposition safe t ht y]
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro n
    exact (Clock.measurableSet_goodClock.inter
      ((Clock.measurable_count t) (measurableSet_singleton n))).prod
      (measurableSet_prefixEvent safe n y)
  · exact Clock.measurableSet_goodClock.compl.prod (measurableSet_prefixEvent safe 0 y)

end DetStructures.Path
