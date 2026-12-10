module

public import InhomogeneousModels.HeightDualityClocks

/-! Finite graphical histories: a positive displacement at shifted diagonal r
requires a clock from that same diagonal among the first i+1 columns. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- Every actual attempt modifies only its own shifted diagonal. -/
theorem column_ring_value (x : StableArray) (i r k s : ℕ) :
    (column (ring x i r) k).value s = (column x k).value s +
      if (column x i).Available r ∧ i ≤ k ∧ s = r ∧ (column x k).value r = (column x i).value r
      then 1 else 0 := by
  change ringData x i r (k+s) ⟨k,by omega⟩ - k = _
  have hp := particle_eq_columnValue x.val k s
  simp only [ringData, Fin.val_mk, Nat.add_sub_cancel_left]
  change x.val.data (k+s) ⟨k,by omega⟩ = k + (column x k).value s at hp
  rw [hp]
  omega

theorem column_ring_eq_of_no_trigger (x : StableArray) (i r k s : ℕ)
    (hn : ¬(i ≤ k ∧ r = s)) : (column (ring x i r) k).value s = (column x k).value s := by
  rw [column_ring_value]
  have he : ¬((column x i).Available r ∧ i ≤ k ∧ s = r ∧
      (column x k).value r = (column x i).value r) := by tauto
  rw [if_neg he,Nat.add_zero]

def runHistory : StableArray → List (ℕ × ℕ) → StableArray
  | x, [] => x
  | x, (i,r)::qs => runHistory (ring x i r) qs

/-- The finite stopped trajectory cannot create displacement without a ring
in the required diagonal and one of the first k+1 columns. -/
theorem runHistory_column_eq_of_no_trigger (x : StableArray) (qs : List (ℕ × ℕ)) (k s : ℕ)
    (hqs : ∀ q ∈ qs, ¬(q.1 ≤ k ∧ q.2 = s)) :
    (column (runHistory x qs) k).value s = (column x k).value s := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    change (column (runHistory (ring x q.1 q.2) qs) k).value s = _
    rw [ih _ (fun p hp => hqs p (List.mem_cons_of_mem q hp))]
    exact column_ring_eq_of_no_trigger x q.1 q.2 k s (hqs q (List.mem_cons_self))

theorem runHistory_positive_requires_trigger (x : StableArray) (qs : List (ℕ × ℕ)) (k s : ℕ)
    (hzero : (column x k).value s = 0) (hpos : 0 < (column (runHistory x qs) k).value s) :
    ∃ q ∈ qs, q.1 ≤ k ∧ q.2 = s := by
  by_contra hn
  push_neg at hn
  have he := runHistory_column_eq_of_no_trigger x qs k s (by
    intro q hq
    exact fun h => hn q hq h.1 h.2)
  rw [he,hzero] at hpos
  omega

end InhomogeneousModels.HeightDuality
