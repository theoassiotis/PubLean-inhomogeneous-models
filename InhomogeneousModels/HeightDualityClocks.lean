module

public import InhomogeneousModels.HeightDualityBirthUpdate

/-! Bijection of the actual unblocked clocks and conjugacy of their rate sums
for the continuous branch of Theorem 2.44. Full process-law identification
also requires the stochastic stability and evolution uniqueness statements. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDuality

/-- A clock is indexed by column i and its shifted level r; its actual level is i+r. -/
abbrev AvailableClock (x : StableArray) := {q : ℕ × ℕ // (column x q.1).Available q.2}

/-- The actual legal clock labels are in bijection under height transposition. -/
def availableClockEquiv (x : StableArray) : AvailableClock x ≃ AvailableClock (height x) where
  toFun q := ⟨(q.val.1,(column x q.val.1).value q.val.2),by
    change (column (height x) q.val.1).Available ((column x q.val.1).value q.val.2)
    rw [column_height]
    exact FiniteColumn.available_transpose q.property⟩
  invFun q := ⟨(q.val.1,(column (height x) q.val.1).value q.val.2),by
    have hc : column x q.val.1 = (column (height x) q.val.1).transpose := by
      simpa only [height_involutive x] using column_height (height x) q.val.1
    change (column x q.val.1).Available ((column (height x) q.val.1).value q.val.2)
    rw [hc]
    exact FiniteColumn.available_transpose q.property⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (column (height x) q.val.1).value ((column x q.val.1).value q.val.2) = q.val.2
      rw [column_height]
      exact FiniteColumn.available_cutoff_at q.property
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (column x q.val.1).value ((column (height x) q.val.1).value q.val.2) = q.val.2
      have hc : column x q.val.1 = (column (height x) q.val.1).transpose := by
        simpa only [height_involutive x] using column_height (height x) q.val.1
      rw [hc]
      exact FiniteColumn.available_cutoff_at q.property

/-- The physical rate of an unblocked source clock. -/
def clockRate (θ : ℕ → ℕ → ℝ) (x : StableArray) (q : AvailableClock x) : ℝ :=
  θ (q.val.1+(column x q.val.1).value q.val.2) (q.val.1+q.val.2)

/-- The physical outcome of that same clock, identified with finite birthUpdate. -/
def clockOutcome (x : StableArray) (q : AvailableClock x) : StableArray := ring x q.val.1 q.val.2

theorem clockOutcome_height (x : StableArray) (q : AvailableClock x) :
    height (clockOutcome x q) = clockOutcome (height x) (availableClockEquiv x q) :=
  height_ring x q.val.1 q.val.2 q.property

theorem clockRate_height (θ : ℕ → ℕ → ℝ) (x : StableArray) (q : AvailableClock x) :
    clockRate θ x q = clockRate (fun space level => θ level space) (height x) (availableClockEquiv x q) :=
  clock_rate_transpose θ x q.val.1 q.val.2 q.property

/-- Exact conjugacy of the convergent actual clock-generator sum. It preserves
summability in both directions and makes no positivity assumption on the test function. -/
theorem clockGenerator_hasSum_iff (θ : ℕ → ℕ → ℝ) (x : StableArray)
    (F : StableArray → ℝ) (v : ℝ) :
    HasSum (fun q : AvailableClock x => clockRate θ x q *
      (F (height (clockOutcome x q))-F (height x))) v ↔
    HasSum (fun q : AvailableClock (height x) => clockRate (fun space level => θ level space)
      (height x) q * (F (clockOutcome (height x) q)-F (height x))) v := by
  have he (q : AvailableClock x) : clockRate θ x q *
      (F (height (clockOutcome x q))-F (height x)) =
        clockRate (fun space level => θ level space) (height x) (availableClockEquiv x q) *
          (F (clockOutcome (height x) (availableClockEquiv x q))-F (height x)) := by
    rw [clockRate_height,clockOutcome_height]
  simp_rw [he]
  exact (availableClockEquiv x).hasSum_iff (f := fun q : AvailableClock (height x) =>
    clockRate (fun space level => θ level space) (height x) q *
      (F (clockOutcome (height x) q)-F (height x)))

end InhomogeneousModels.HeightDuality
