module
public import DetStructures.Multilevel.StackDynamics.Raw

/-! New-top clocks, including the empty-lower-array boundary. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.Multilevel

theorem blocked_stack_top_iff {n : ℕ} (a : State n) (x : Row (n + 1)) (i : Fin (n + 1)) :
    Blocked (stack a x) n i ↔ TwoDynamics.upperBlocked (lastRow a, x) i := by
  constructor
  · rintro ⟨hn, hi, he⟩
    let j : Fin n := ⟨i.val, hi⟩
    refine ⟨j, Fin.ext rfl, ?_⟩
    rw [entry_stack_top a x i, entry_stack_small a x (show n - 1 < n by omega) hi] at he
    exact he.symm
  · rintro ⟨j, hji, he⟩
    have hn : 0 < n := by have := j.isLt; omega
    have hi : i.val < n := by have := j.isLt; have hh := congrArg Fin.val hji; simp at hh; omega
    refine ⟨hn, hi, ?_⟩
    rw [entry_stack_top a x i, entry_stack_small a x (show n - 1 < n by omega) hi]
    have hh := congrArg Fin.val hji
    simp only [Fin.val_castSucc] at hh
    simpa only [lastRow, hh] using he.symm

theorem project_stack_upper_jump {n : ℕ} (a : State n) (x : Row (n + 1)) (i : Fin (n + 1)) :
    project n (jump (stack a x) (Fin.last n) i) = a := by
  rw [project_jump_of_le (Nat.le_succ n) (stack a x) (Fin.last n) i (by simp), project_stack]

theorem top_stack_upper_jump {n : ℕ} (a : State n) (x : Row (n + 1)) (i : Fin (n + 1)) :
    top (jump (stack a x) (Fin.last n) i) = (TwoDynamics.upperBirth (lastRow a, x) i).2 := by
  by_cases hb : TwoDynamics.upperBlocked (lastRow a, x) i
  · have hblocked := (blocked_stack_top_iff a x i).mpr hb
    have ha : ¬ (i ≤ Fin.last n ∧ ¬ Blocked (stack a x) (Fin.last n) i) := by
      rintro ⟨_, h⟩
      exact h hblocked
    rw [jump, ite_eq_right ha, top_stack]
    simp [TwoDynamics.upperBirth, hb]
  · have hblocked : ¬ Blocked (stack a x) (Fin.last n) i :=
      fun h => hb ((blocked_stack_top_iff a x i).mp h)
    have ha : i ≤ Fin.last n ∧ ¬ Blocked (stack a x) (Fin.last n) i := ⟨Fin.le_last i, hblocked⟩
    simp only [TwoDynamics.upperBirth, hb, ite_false]
    funext j
    have he := entry_jump_of_active (stack a x) (Fin.last n) i ha (Nat.lt_succ_self n) j.isLt
    change entry (jump (stack a x) (Fin.last n) i) n j = _
    rw [he, entry_stack_top a x j]
    have hp : Pushes (stack a x) n i n j ↔ i = j := by
      simp [Pushes, Fin.ext_iff, eq_comm]
    simp only [Fin.val_last, hp]
    by_cases hji : j = i
    · subst j
      simp [KM.rowJump]
    · have hij := Ne.symm hji
      simp [KM.rowJump, hji, hij]

theorem clockRate_stack_lower (E : Environment) {n : ℕ}
    (a : State (n + 1)) (x : Row (n + 2)) (r i : Fin (n + 1)) :
    clockRate E (stack a x) (r.castSucc, i.castSucc) = clockRate E a (r, i) := by
  by_cases h : i ≤ r
  · have h' : i.castSucc ≤ r.castSucc := h
    simp [clockRate, h, h', stack, r.isLt, i.isLt]
  · have h' : ¬ i.castSucc ≤ r.castSucc := h
    simp [clockRate, h, h']

theorem clockRate_stack_upper (E : Environment) {n : ℕ}
    (a : State n) (x : Row (n + 1)) (i : Fin (n + 1)) :
    clockRate E (stack a x) (Fin.last n, i) = E.rate (x i) := by
  simp [clockRate, stack, Fin.le_last]

end DetStructures.Multilevel
