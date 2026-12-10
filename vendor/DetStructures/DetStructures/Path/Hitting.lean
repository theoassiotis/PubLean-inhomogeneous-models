module

public import DetStructures.Path.Continuous

/-! A measurable actual first exit time of the interpolated trajectory. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal
namespace DetStructures.Path

/-- At least one skeleton state is unsafe, including the initial state. -/
def HasUnsafe {α : Type*} (safe : α → Prop) (Z : ℕ → α) : Prop := ∃ n, ¬ safe (Z n)

/-- The first unsafe skeleton index, with zero as the unused no-exit default. -/
def firstUnsafe {α : Type*} (safe : α → Prop) (Z : ℕ → α) : ℕ :=
  Nat.find (show ∃ n, ¬ safe (Z n) ∨ ¬ HasUnsafe safe Z from by
    by_cases h : HasUnsafe safe Z
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩)

theorem firstUnsafe_eq_find {α : Type*} (safe : α → Prop) (Z : ℕ → α)
    (h : HasUnsafe safe Z) : firstUnsafe safe Z = Nat.find h := by
  apply le_antisymm
  · exact Nat.find_min' _ (Or.inl (Nat.find_spec h))
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ n, ¬ safe (Z n) ∨ ¬ HasUnsafe safe Z from by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩)).resolve_right (not_not_intro h)

theorem firstUnsafe_spec {α : Type*} (safe : α → Prop) (Z : ℕ → α)
    (h : HasUnsafe safe Z) : ¬ safe (Z (firstUnsafe safe Z)) := by
  rw [firstUnsafe_eq_find safe Z h]
  exact Nat.find_spec h

theorem safe_before_firstUnsafe {α : Type*} (safe : α → Prop) (Z : ℕ → α)
    (h : HasUnsafe safe Z) {n : ℕ} (hn : n < firstUnsafe safe Z) : safe (Z n) := by
  rw [firstUnsafe_eq_find safe Z h] at hn
  exact not_not.mp (Nat.find_min h hn)

theorem prefixSafe_iff_lt_firstUnsafe {α : Type*} (safe : α → Prop) (Z : ℕ → α)
    (h : HasUnsafe safe Z) (n : ℕ) :
    (∀ k ≤ n, safe (Z k)) ↔ n < firstUnsafe safe Z := by
  constructor
  · intro hs
    by_contra hn
    exact firstUnsafe_spec safe Z h (hs _ (Nat.le_of_not_gt hn))
  · intro hn k hk
    exact safe_before_firstUnsafe safe Z h (hk.trans_lt hn)

/-- The actual first exit epoch. Bad clocks produce a constant path, so their
first exit is zero precisely when their initial state is unsafe. -/
def exitTime {α : Type*} (safe : α → Prop) (ω : Sample α) : ℝ≥0∞ :=
  if Clock.GoodClock ω.1 then
    if HasUnsafe safe ω.2 then ENNReal.ofReal (Clock.epoch ω.1 (firstUnsafe safe ω.2)) else ∞
  else if safe (ω.2 0) then ∞ else 0

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_hasUnsafe (safe : α → Prop) : MeasurableSet {Z | HasUnsafe safe Z} := by
  simp only [HasUnsafe, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  simpa only [Set.preimage_ofPred_eq] using
    (measurable_pi_apply n : Measurable (fun Z : ℕ → α => Z n))
      (Set.to_countable {a : α | ¬ safe a} |>.measurableSet)

theorem measurable_firstUnsafe (safe : α → Prop) : Measurable (firstUnsafe safe) := by
  apply measurable_find
  intro n
  exact ((measurable_pi_apply n)
    (Set.to_countable {a : α | ¬ safe a} |>.measurableSet)).union
    (measurableSet_hasUnsafe safe).compl

theorem measurable_exitTime (safe : α → Prop) : Measurable (exitTime safe) := by
  have heval : Measurable (fun p : ℕ × Clock.Space => Clock.epoch p.2 p.1) :=
    measurable_from_prod_countable_right (fun n => Clock.measurable_epoch n)
  have hepoch : Measurable (fun ω : Sample α => Clock.epoch ω.1 (firstUnsafe safe ω.2)) :=
    heval.comp (((measurable_firstUnsafe safe).comp measurable_snd).prodMk measurable_fst)
  have hinit : MeasurableSet {ω : Sample α | safe (ω.2 0)} :=
    ((measurable_pi_apply 0).comp measurable_snd)
      (Set.to_countable {a : α | safe a} |>.measurableSet)
  exact ((hepoch.ennreal_ofReal.ite ((measurableSet_hasUnsafe safe).preimage measurable_snd)
    measurable_const).ite (Clock.measurableSet_goodClock.preimage measurable_fst)
      (measurable_const.ite hinit measurable_const))

/-- Closed-interval survival is exactly strict inequality with the actual first exit time. -/
theorem survivalEvent_iff_lt_exitTime (safe : α → Prop) (ω : Sample α)
    (t : ℝ) (ht : 0 ≤ t) :
    ω ∈ SurvivalEvent safe t ↔ ENNReal.ofReal t < exitTime safe ω := by
  by_cases hG : Clock.GoodClock ω.1
  · rw [timeState_survival_iff safe ω hG t ht]
    by_cases hU : HasUnsafe safe ω.2
    · rw [prefixSafe_iff_lt_firstUnsafe safe ω.2 hU, exitTime, ite_eq_left hG, ite_eq_left hU]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
      exact (not_le.symm.trans
        (not_congr (Clock.le_count_iff hG ht (firstUnsafe safe ω.2)))).trans not_le
    · have hs : ∀ n, safe (ω.2 n) := by
        intro n
        by_contra hn
        exact hU ⟨n, hn⟩
      simp [exitTime, hG, hU, hs]
  · have hs : ω ∈ SurvivalEvent safe t ↔ safe (ω.2 0) := by
      change (∀ s : ℝ, 0 ≤ s → s ≤ t → safe (timeState s ω)) ↔ _
      simp only [timeState, ite_eq_right hG]
      exact ⟨fun h => h 0 le_rfl ht, fun h _ _ _ => h⟩
    rw [hs]
    by_cases hi : safe (ω.2 0) <;> simp [exitTime, hG, hi]

/-- By time `t`, exit has occurred exactly when an actual real-time state in
`[0,t]` is unsafe. This includes an unsafe initial state and the exit epoch itself. -/
theorem exitTime_le_iff_exists_unsafe (safe : α → Prop) (ω : Sample α)
    (t : ℝ) (ht : 0 ≤ t) :
    exitTime safe ω ≤ ENNReal.ofReal t ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ ¬ safe (timeState s ω) := by
  rw [← not_lt, ← survivalEvent_iff_lt_exitTime safe ω t ht]
  simp only [SurvivalEvent, Set.mem_ofPred_eq, not_forall, exists_prop]

/-- The usual endpoint-and-no-exit event is literally the all-real-times joint event. -/
theorem jointEvent_eq_before_exit (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (y : α) :
    JointEvent safe t y = {ω | timeState t ω = y ∧ ENNReal.ofReal t < exitTime safe ω} := by
  ext ω
  exact and_congr_right (fun _ => survivalEvent_iff_lt_exitTime safe ω t ht)

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The path is unsafe at the exit epoch whenever a good-clock skeleton exits. -/
theorem unsafe_at_exit_epoch (safe : α → Prop) (ω : Sample α)
    (hG : Clock.GoodClock ω.1) (hU : HasUnsafe safe ω.2) :
    ¬ safe (timeState (Clock.epoch ω.1 (firstUnsafe safe ω.2)) ω) := by
  rw [timeState, ite_eq_left hG, Clock.count_epoch hG]
  exact firstUnsafe_spec safe ω.2 hU

/-- Every actual nonnegative time strictly before exit has a safe state. -/
theorem safe_before_exitTime (safe : α → Prop) (ω : Sample α)
    (s : ℝ) (hs : 0 ≤ s) (h : ENNReal.ofReal s < exitTime safe ω) :
    safe (timeState s ω) :=
  (survivalEvent_iff_lt_exitTime safe ω s hs).2 h s hs le_rfl

/-- An unsafe initial state exits at time zero, and only such a state does. -/
theorem exitTime_eq_zero_iff (safe : α → Prop) (ω : Sample α) :
    exitTime safe ω = 0 ↔ ¬ safe (ω.2 0) := by
  rw [← le_zero_iff, ← ENNReal.ofReal_zero,
    exitTime_le_iff_exists_unsafe safe ω 0 le_rfl]
  constructor
  · rintro ⟨s, hs, hs', hu⟩
    have hsz : s = 0 := le_antisymm hs' hs
    simpa only [hsz, timeState_zero] using hu
  · intro hu
    exact ⟨0, le_rfl, le_rfl, by simpa only [timeState_zero] using hu⟩

/-- The measurable survival event, expressed using the constructed exit time. -/
theorem survivalEvent_eq_before_exit (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) :
    SurvivalEvent safe t = {ω | ENNReal.ofReal t < exitTime safe ω} := by
  ext ω
  exact survivalEvent_iff_lt_exitTime safe ω t ht

theorem measurableSet_survivalEvent (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet (SurvivalEvent safe t) := by
  rw [survivalEvent_eq_before_exit safe t ht]
  exact measurableSet_lt measurable_const (measurable_exitTime safe)

end DetStructures.Path
