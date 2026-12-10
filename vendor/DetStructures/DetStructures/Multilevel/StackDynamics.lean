module
public import DetStructures.Multilevel.StackDynamics.UpperClock

/-! Exact square-array clock updates in lower-array and upper-row coordinates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.Multilevel

@[simp] theorem lastRow_eq_top {n : ℕ} (a : State (n + 1)) : lastRow a = top a := by
  rfl

theorem jump_stack_lower {n : ℕ} (a : State n) (x : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (hinter : Interlaces (lastRow a) x)
    (r i : Fin n) :
    jump (stack a x) r.castSucc i.castSucc =
      stack (jump a r i) (liftUpper (lastRow a) (lastRow (jump a r i)) x) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ n =>
    have hlegal := jump_admissible (stack a x) (stack_admissible a x ha hx hinter)
      r.castSucc i.castSucc
    rw [← stack_project_top _ hlegal, project_stack_lower_jump, top_stack_lower_jump]
    rfl

theorem jump_stack_upper {n : ℕ} (a : State n) (x : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (hinter : Interlaces (lastRow a) x)
    (i : Fin (n + 1)) :
    jump (stack a x) (Fin.last n) i =
      stack a (TwoDynamics.upperBirth (lastRow a, x) i).2 := by
  have hlegal := jump_admissible (stack a x) (stack_admissible a x ha hx hinter)
    (Fin.last n) i
  rw [← stack_project_top _ hlegal, project_stack_upper_jump, top_stack_upper_jump]

theorem liftUpper_lowerBirth {n : ℕ} (y : Row n) (x : Row (n + 1)) (i : Fin n) :
    (KM.rowJump y i, liftUpper y (KM.rowJump y i) x) = TwoDynamics.lowerBirth (y, x) i := by
  simp only [TwoDynamics.lowerBirth, liftUpper_rowJump]

theorem stack_eq_iff {n : ℕ} (a b : State n) (x y : Row (n + 1)) :
    stack a x = stack b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa only [project_stack] using congrArg (project n) h,
      by simpa only [top_stack] using congrArg top h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem delta_stack {n : ℕ} (a b : State n) (x y : Row (n + 1)) :
    delta (stack a x) (stack b y) = delta a b * delta x y := by
  simp only [delta, stack_eq_iff]
  by_cases hab : a = b <;> by_cases hxy : x = y <;> simp [hab, hxy]

end DetStructures.Multilevel
