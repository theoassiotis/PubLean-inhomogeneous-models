module

public import DetStructures.Harmonic
public import DetStructures.Patterns
public import DetStructures.Uniformization

/-! The packed chamber has a unique interlacing predecessor, so its
normalized downward link is the packed point mass (Section 1.2 / (19)). -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- The row (0,1,...,n-1) as an actual strict chamber element. -/
def packedChamber (n : ℕ) : W n := ⟨fun i => i.val, fun _ _ h => h⟩

theorem interlaces_packed_iff {n : ℕ} (y : Row n) :
    Interlaces y (fun i : Fin (n + 1) => i.val) ↔ y = fun i => i.val := by
  constructor
  · intro hy
    funext i
    have hi := hy i
    change i.val ≤ y i ∧ y i < i.val + 1 at hi
    omega
  · rintro rfl
    intro i
    exact ⟨le_rfl, Nat.lt_succ_self _⟩

theorem doobLink_packed_off_diagonal (E : Environment) {n : ℕ} (y : W n)
    (hy : y ≠ packedChamber n) :
    doobLink E (packedChamber (n + 1)).val y.val = 0 := by
  have hnot : ¬ Interlaces y.val (packedChamber (n + 1)).val := by
    intro h
    apply hy
    apply Subtype.ext
    exact interlaces_packed_iff y.val |>.mp h
  simp [doobLink, link, hnot]

theorem doobLink_packed_diagonal (E : Environment) (n : ℕ) :
    doobLink E (packedChamber (n + 1)).val (packedChamber n).val = 1 := by
  have h := doobLink_tsum E (packedChamber (n + 1))
  rw [tsum_eq_single (packedChamber n) (fun y hy => doobLink_packed_off_diagonal E y hy)] at h
  exact h

/-- The normalized packed link is exactly a probability point mass. -/
theorem doobLink_packed (E : Environment) (n : ℕ) (y : W n) :
    doobLink E (packedChamber (n + 1)).val y.val = delta (packedChamber n) y := by
  by_cases hy : y = packedChamber n
  · subst y
    rw [doobLink_packed_diagonal]
    simp [delta]
  · rw [doobLink_packed_off_diagonal E y hy]
    simp [delta, Ne.symm hy]


/-- Reading any active row of the packed square gives its packed chamber row. -/
theorem row_packed (N r : ℕ) (hr : r < N) :
    row (packed N) r = fun i => i.val := by
  funext i
  have hi : i.val < N := i.isLt.trans_le (Nat.succ_le_of_lt hr)
  have hir : (⟨i.val, hi⟩ : Fin N) ≤ ⟨r, hr⟩ := Nat.le_of_lt_succ i.isLt
  simp [row, entry, hr, hi, packed, hir]

@[simp] theorem top_packed (N : ℕ) :
    top (packed (N + 1)) = fun i => i.val :=
  row_packed (N + 1) N (Nat.lt_succ_self N)

/-- A packed top row forces every lower row in a source GT pattern. -/
theorem pattern_rows_packed {N : ℕ} (b : Pattern (N + 1))
    (htop : b.rows (Fin.last N) = fun i => i.val) :
    ∀ n : Fin (N + 1), b.rows n = fun i => i.val := by
  intro r
  refine Fin.reverseInduction (motive := fun n : Fin (N + 1) =>
    b.rows n = fun i => i.val) htop ?_ r
  intro n ih
  have hn : n.val + 1 < N + 1 := Nat.succ_lt_succ n.isLt
  have h := b.interlacing n.castSucc hn
  change Interlaces (b.rows n.castSucc) (b.rows n.succ) at h
  rw [ih] at h
  exact (interlaces_packed_iff _).mp h

/-- There is only one admissible array above the packed top-row fibre. -/
theorem eq_packed_of_top_packed {N : ℕ} (a : State (N + 1)) (ha : Admissible a)
    (htop : top a = fun i => i.val) : a = packed (N + 1) := by
  let b := patternOfAdmissible a ha
  have hb : b.rows (Fin.last N) = fun i => i.val := by
    funext i
    have hi := congrFun htop i
    have hiN : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    simpa [b, patternOfAdmissible, top, row, entry, i.isLt, hiN, Fin.last] using hi
  have hrows := pattern_rows_packed b hb
  rw [← store_patternOfAdmissible a ha]
  change store b = packed (N + 1)
  funext n i
  by_cases hi : i.val < n.val + 1
  · have hin : i ≤ n := Nat.le_of_lt_succ hi
    simp [store, hi, packed, hin, hrows n]
  · have hin : ¬ i ≤ n := by omega
    simp [store, hi, packed, hin]

/-- Equation (26) has unit mass at the packed array for a packed top point mass. -/
theorem gibbs_packed_diagonal (E : Environment) (N : ℕ) :
    gibbs E N (delta (fun i : Fin (N + 1) => i.val)) (packed (N + 1)) = 1 := by
  classical
  rw [gibbs, ite_eq_left (packed_admissible (N + 1)), top_packed]
  have hd : delta (fun i : Fin (N + 1) => i.val) (fun i => i.val) = 1 := by simp [delta]
  rw [hd, one_mul]
  apply Finset.prod_eq_one
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [row_packed (N + 1) (n + 1) (by omega), row_packed (N + 1) n (by omega)]
  exact doobLink_packed_diagonal E (n + 1)

/-- The densely packed initial condition is exactly the Gibbs measure with
packed deterministic top row, including source depth one. -/
theorem gibbs_packed (E : Environment) (N : ℕ) :
    gibbs E N (delta (fun i : Fin (N + 1) => i.val)) = delta (packed (N + 1)) := by
  funext a
  by_cases ha : Admissible a
  · by_cases ht : top a = fun i => i.val
    · have he := eq_packed_of_top_packed a ha ht
      subst a
      rw [gibbs_packed_diagonal]
      simp [delta]
    · have hne : a ≠ packed (N + 1) := by
        rintro rfl
        exact ht (top_packed N)
      simp [gibbs, ha, delta, Ne.symm ht, Ne.symm hne]
  · have hne : a ≠ packed (N + 1) := by
      rintro rfl
      exact ha (packed_admissible (N + 1))
    simp [gibbs, ha, delta, Ne.symm hne]

end DetStructures
