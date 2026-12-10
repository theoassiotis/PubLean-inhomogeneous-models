module
public import DetStructures.Gibbs.Stack
public import DetStructures.TwoLevel.Dynamics.Geometry

/-! Literal clock geometry when a new row is appended to a square array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.Multilevel

/-- A moved lower coordinate pushes its right upper neighbour exactly at a gap of one. -/
def liftUpper {n : ℕ} (y y' : Row n) (x : Row (n + 1)) : Row (n + 1) :=
  Fin.cases (x 0) (fun j =>
    if y' j = y j + 1 ∧ x j.succ = y j + 1 then x j.succ + 1 else x j.succ)

@[simp] theorem liftUpper_self {n : ℕ} (y : Row n) (x : Row (n + 1)) :
    liftUpper y y x = x := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [liftUpper]

theorem liftUpper_rowJump {n : ℕ} (y : Row n) (x : Row (n + 1)) (i : Fin n) :
    liftUpper y (KM.rowJump y i) x =
      if x i.succ = y i + 1 then KM.rowJump x i.succ else x := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have hz : (0 : Fin (n + 1)) ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hh
      omega
    by_cases ht : x i.succ = y i + 1 <;>
      simp [liftUpper, KM.rowJump, Function.update, ht, hz]
  · by_cases hji : j = i
    · subst j
      by_cases ht : x i.succ = y i + 1 <;>
        simp [liftUpper, KM.rowJump, Function.update, ht]
    · by_cases ht : x i.succ = y i + 1 <;>
        simp [liftUpper, KM.rowJump, Function.update, hji, ht]

theorem blocked_stack_lower_iff {n : ℕ} (a : State (n + 1)) (x : Row (n + 2))
    (r i : Fin (n + 1)) :
    Blocked (stack a x) r.castSucc i.castSucc ↔ Blocked a r i := by
  have h := blocked_project_iff (M := n + 1) (stack a x) r.isLt i.isLt
  simpa only [project_stack, Fin.val_castSucc] using h.symm

theorem project_stack_lower_jump {n : ℕ} (a : State (n + 1)) (x : Row (n + 2))
    (r i : Fin (n + 1)) :
    project (n + 1) (jump (stack a x) r.castSucc i.castSucc) = jump a r i := by
  simpa only [project_stack, Fin.val_castSucc] using
    project_jump_of_lt (Nat.le_succ (n + 1)) (stack a x) r.castSucc i.castSucc r.isLt i.isLt

theorem top_jump_add_one_iff {n : ℕ} (a : State (n + 1)) (r i j : Fin (n + 1)) :
    top (jump a r i) j = top a j + 1 ↔
      i ≤ r ∧ ¬ Blocked a r i ∧ Pushes a r i n j := by
  by_cases ha : i ≤ r ∧ ¬ Blocked a r i
  · have he := entry_jump_of_active a r i ha (Nat.lt_succ_self n) j.isLt
    change (entry (jump a r i) n j = entry a n j + 1) ↔ _
    rw [he]
    by_cases hp : Pushes a r i n j <;> simp [ha.1, ha.2, hp]
  · rw [jump, ite_eq_right ha]
    constructor
    · exact fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)
    · rintro ⟨hi, hb, _⟩
      exact False.elim (ha ⟨hi, hb⟩)

theorem pushes_stack_top_iff {n : ℕ} (a : State (n + 1)) (x : Row (n + 2))
    (r i j : Fin (n + 1)) (hin : i ≤ r) :
    Pushes (stack a x) r.castSucc i.castSucc (n + 1) j.succ ↔
      Pushes a r i n j ∧ x j.succ = top a j + 1 := by
  have hproj := pushes_project_iff (M := n + 1) (j := j.val) (stack a x)
    (show i.val ≤ r.val from hin) (Nat.lt_succ_self n)
  have hp : Pushes (stack a x) r i n j ↔ Pushes a r i n j := by
    simpa only [project_stack] using hproj.symm
  constructor
  · intro h
    have hprev := pushes_pred (stack a x) h (show r.val < n + 1 from r.isLt)
    have hn : n + 1 - 1 = n := by omega
    have hj : j.val + 1 - 1 = j.val := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, hn, hj] at hprev
    refine ⟨hp.mp hprev.1, ?_⟩
    have heTop := entry_stack_top a x j.succ
    simp only [Fin.val_succ] at heTop
    rw [heTop, entry_stack_small a x (Nat.lt_succ_self n) j.isLt] at hprev
    exact hprev.2
  · rintro ⟨h, ht⟩
    have he : entry (stack a x) (n + 1) (j.val + 1) = entry (stack a x) n j + 1 := by
      have heTop := entry_stack_top a x j.succ
      simp only [Fin.val_succ] at heTop
      rw [heTop, entry_stack_small a x (Nat.lt_succ_self n) j.isLt]
      exact ht
    exact pushes_succ (stack a x) (hp.mpr h) he

theorem top_stack_lower_jump {n : ℕ} (a : State (n + 1)) (x : Row (n + 2))
    (r i : Fin (n + 1)) :
    top (jump (stack a x) r.castSucc i.castSucc) =
      liftUpper (top a) (top (jump a r i)) x := by
  by_cases ha : i ≤ r ∧ ¬ Blocked a r i
  · have hb : ¬ Blocked (stack a x) r.castSucc i.castSucc :=
      fun h => ha.2 ((blocked_stack_lower_iff a x r i).mp h)
    have hac : i.castSucc ≤ r.castSucc ∧ ¬ Blocked (stack a x) r.castSucc i.castSucc := ⟨ha.1, hb⟩
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · have hn : ¬ Pushes (stack a x) r.castSucc i.castSucc (n + 1) 0 := by
        intro h
        have hcoord := h.2.1
        have hr := r.isLt
        simp only [Fin.val_castSucc] at hcoord
        omega
      have he := entry_jump_of_active (stack a x) r.castSucc i.castSucc hac
        (Nat.lt_succ_self (n + 1)) (show 0 < n + 2 by omega)
      change entry _ (n + 1) 0 = _
      rw [he, ite_eq_right hn]
      change entry (stack a x) (n + 1) 0 = x 0
      exact entry_stack_top a x (0 : Fin (n + 2))
    · have he := entry_jump_of_active (stack a x) r.castSucc i.castSucc hac
        (Nat.lt_succ_self (n + 1)) j.succ.isLt
      change entry _ (n + 1) j.succ.val = _
      rw [he, pushes_stack_top_iff a x r i j ha.1]
      have hm := top_jump_add_one_iff a r i j
      simp only [liftUpper, Fin.cases_succ, entry_stack_top]
      simp only [hm, ha.1, ha.2, not_false_eq_true, true_and]
  · have hac : ¬ (i.castSucc ≤ r.castSucc ∧ ¬ Blocked (stack a x) r.castSucc i.castSucc) := by
      rintro ⟨hi, hb⟩
      exact ha ⟨hi, fun h => hb ((blocked_stack_lower_iff a x r i).mpr h)⟩
    rw [jump, ite_eq_right hac, jump, ite_eq_right ha, top_stack, liftUpper_self]

end DetStructures.Multilevel
