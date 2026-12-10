module

public import DetStructures.Gibbs.Tower

                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures

def lastRow {n : ℕ} (a : State n) : Row n := fun i => entry a (n - 1) i

theorem entry_stack_small {n : ℕ} (a : State n) (x : Row (n + 1))
    {m j : ℕ} (hm : m < n) (hj : j < n) :
    entry (stack a x) m j = entry a m j := by
  simp [entry, stack, hm, hj, Nat.lt_succ_of_lt hm, Nat.lt_succ_of_lt hj]

theorem entry_stack_top {n : ℕ} (a : State n) (x : Row (n + 1)) (i : Fin (n + 1)) :
    entry (stack a x) n i = x i := by
  simp [entry, stack, i.isLt]

/-- A legal adjacent top row produces an admissible larger square. -/
theorem stack_admissible {n : ℕ} (a : State n) (x : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (h : Interlaces (lastRow a) x) :
    Admissible (stack a x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m i hmi
    by_cases hm : m.val < n
    · by_cases hi : i.val < n
      · simpa [stack, hm, hi] using ha.1 ⟨m.val, hm⟩ ⟨i.val, hi⟩ hmi
      · simp [stack, hm, hi]
    · have hbad : ¬ m < i := by have := m.isLt; have := i.isLt; omega
      exact (hbad hmi).elim
  · intro m i j hij hjm
    by_cases hm : m.val < n
    · have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      simpa [stack, hm, hi, hj] using
        ha.2.1 ⟨m.val, hm⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hjm
    · simpa [stack, hm] using hx hij
  · intro m i hm hi
    by_cases hm' : m + 1 < n
    · have hm0 : m < n := by omega
      have hi0 : i < n := by omega
      have hi1 : i + 1 < n := by omega
      rw [entry_stack_small a x hm' hi0, entry_stack_small a x hm0 hi0,
        entry_stack_small a x hm' hi1]
      exact ha.2.2 m i hm' hi
    · have hmn : m + 1 = n := by omega
      have hi0 : i < n := by omega
      have hi1 : i + 1 < n + 1 := by omega
      have hm0 : m < n := by omega
      have h0 := h ⟨i, hi0⟩
      have hpred : n - 1 = m := by omega
      simp only [lastRow, hpred, Fin.castSucc_mk, Fin.succ_mk] at h0
      rw [hmn]
      rw [entry_stack_top a x ⟨i, by omega⟩, entry_stack_top a x ⟨i + 1, hi1⟩,
        entry_stack_small a x hm0 hi0]
      exact h0

/-- Every admissible square is reconstructed from its lower projection and top. -/
theorem stack_project_top {n : ℕ} (a : State (n + 1)) (ha : Admissible a) :
    stack (project n a) (top a) = a := by
  funext m i
  by_cases hm : m.val < n
  · by_cases hi : i.val < n
    · simp [stack, hm, hi, project, entry, m.isLt, i.isLt]
    · have hmi : m < i := by omega
      simp [stack, hm, hi, ha.1 m i hmi]
  · have hmn : m.val = n := by have := m.isLt; omega
    have he : m = Fin.last n := Fin.ext hmn
    subst m
    simp [stack, top, row, entry, i.isLt, Fin.last]

theorem admissible_top_strictMono {n : ℕ} (a : State (n + 1)) (ha : Admissible a) :
    StrictMono (top a) := by
  intro i j hij
  simpa [top, row, entry, i.isLt, j.isLt, Fin.last] using
    ha.2.1 (Fin.last n) i j hij (Nat.le_of_lt_succ j.isLt)

theorem lastRow_project_interlaces {n : ℕ} (a : State (n + 1)) (ha : Admissible a) :
    Interlaces (lastRow (project n a)) (top a) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    intro i
    have hh := ha.2.2 n i.val (by omega) (Nat.le_of_lt_succ i.isLt)
    have he := entry_project (M := n + 1) a (Nat.lt_succ_self n) i.isLt
    simpa [lastRow, top, row, he] using hh

end DetStructures
