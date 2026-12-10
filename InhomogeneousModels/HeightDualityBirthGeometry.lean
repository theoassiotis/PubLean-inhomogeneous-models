module

public import InhomogeneousModels.HeightDualityCorners
public import InhomogeneousModels.ContinuousArrayAdapter

/-! Literal source birthUpdate geometry in the column coordinates used by §11. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- The source diagonal-pushing condition is exactly a plateau of the column
partitions at one fixed shifted level. -/
theorem pushedBy_iff_plateau (x : InfiniteArray) {N : ℕ} (q s : Slot N) :
    pushedBy (x.truncate N).val q s ↔
      q.2.val ≤ s.2.val ∧ s.1.val-s.2.val = q.1.val-q.2.val ∧
        columnValue x s.2.val (q.1.val-q.2.val) = columnValue x q.2.val (q.1.val-q.2.val) := by
  have hqbound : q.2.val ≤ q.1.val := Nat.le_of_lt_succ q.2.isLt
  have hsbound : s.2.val ≤ s.1.val := Nat.le_of_lt_succ s.2.isLt
  have hq := particle_eq_column_at x q.1.val q.2
  have hs := particle_eq_column_at x s.1.val s.2
  constructor
  · intro h
    obtain ⟨hle,hidx,hall⟩ := h
    have hindex : s.2.val = q.2.val + (s.1.val-q.1.val) := hidx
    have hsame : s.1.val-s.2.val = q.1.val-q.2.val := by omega
    refine ⟨by omega, hsame, ?_⟩
    have he := hall s hle le_rfl hidx
    change x.data s.1.val s.2 = x.data q.1.val q.2 + (s.1.val-q.1.val) at he
    rw [hsame] at hs
    omega
  · rintro ⟨hcol,hsame,he⟩
    have hle : q.1.val ≤ s.1.val := by omega
    have hidx : s.2.val = q.2.val + (s.1.val-q.1.val) := by omega
    refine ⟨hle,hidx,?_⟩
    intro t hqt hts hti
    have htbound : t.2.val ≤ t.1.val := Nat.le_of_lt_succ t.2.isLt
    have hti' : t.2.val = q.2.val + (t.1.val-q.1.val) := hti
    have htr : t.1.val-t.2.val = q.1.val-q.2.val := by omega
    have hqi : q.2.val ≤ t.2.val := by omega
    have his : t.2.val ≤ s.2.val := by omega
    have hlo := columnValue_mono_index x (q.1.val-q.2.val) hqi
    have hhi := columnValue_mono_index x (q.1.val-q.2.val) his
    have hvalue : columnValue x t.2.val (q.1.val-q.2.val) = columnValue x q.2.val (q.1.val-q.2.val) :=
      le_antisymm (hhi.trans he.le) hlo
    have ht := particle_eq_column_at x t.1.val t.2
    rw [htr,hvalue] at ht
    change x.data t.1.val t.2 = x.data q.1.val q.2 + (t.1.val-q.1.val)
    omega

/-- Availability includes the first particle of each column. The source's
lower-right blocking convention is exactly the strict column corner. -/
theorem available_iff_not_blocked (x : StableArray) {N : ℕ} (q : Slot N) :
    (column x q.2.val).Available (q.1.val-q.2.val) ↔
      lowerRight (x.val.truncate N).val q ≠ some ((x.val.truncate N).val q.1 q.2) := by
  have hqbound : q.2.val ≤ q.1.val := Nat.le_of_lt_succ q.2.isLt
  by_cases hlow : q.2.val < q.1.val
  · have hr : q.1.val-q.2.val ≠ 0 := by omega
    have hprev : q.2.val < q.1.val-1+1 := by omega
    have hp := particle_eq_column_at x.val (q.1.val-1) ⟨q.2.val,hprev⟩
    have hq := particle_eq_column_at x.val q.1.val q.2
    have he : q.1.val-1-q.2.val = (q.1.val-q.2.val)-1 := by omega
    rw [he] at hp
    have hanti := (column x q.2.val).antitone (show (q.1.val-q.2.val)-1 ≤ q.1.val-q.2.val by omega)
    simp only [FiniteColumn.Available, hr, false_or, lowerRight, hlow, dite_true,
      InfiniteArray.truncate, truncateRaw, Option.some.injEq, ne_eq]
    change columnValue x.val q.2.val (q.1.val-q.2.val) <
      columnValue x.val q.2.val ((q.1.val-q.2.val)-1) ↔ _
    change columnValue x.val q.2.val (q.1.val-q.2.val) ≤
      columnValue x.val q.2.val ((q.1.val-q.2.val)-1) at hanti
    simp only [Fin.val_mk] at hp hq
    omega
  · have hr : q.1.val-q.2.val = 0 := by omega
    simp [FiniteColumn.Available, hr, lowerRight, hlow]

/-- With an unblocked ringing clock, the literal finite update increments
exactly the plateau-diagonal particles and no others. -/
theorem birthUpdate_eq_plateau (x : StableArray) {N : ℕ} (q s : Slot N)
    (ha : (column x q.2.val).Available (q.1.val-q.2.val)) :
    birthUpdate (x.val.truncate N).val q s.1 s.2 = (x.val.truncate N).val s.1 s.2 +
      if q.2.val ≤ s.2.val ∧ s.1.val-s.2.val = q.1.val-q.2.val ∧
        columnValue x.val s.2.val (q.1.val-q.2.val) = columnValue x.val q.2.val (q.1.val-q.2.val)
      then 1 else 0 := by
  have hnb := (available_iff_not_blocked x q).1 ha
  unfold birthUpdate
  rw [if_neg hnb, pushedBy_iff_plateau x.val q s]
  split_ifs <;> omega

end InhomogeneousModels.HeightDuality
