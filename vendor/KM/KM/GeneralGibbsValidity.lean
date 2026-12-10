module

public import KM.GeneralGibbsGenerator

/-! The level-dependent push and block updates preserve the actual
interlacing chamber, on both lattices and for both layouts. -/

@[expose] public section

noncomputable section

namespace KM.GeneralGibbs

open scoped BigOperators

private theorem size_le (A : Layout) (l : ℕ) : A.size l ≤ l+1 := by
  cases A with
  | increasing => simp [Layout.size]
  | alternating => simp [Layout.size, rowSize]; omega

private theorem same_size (A : Layout) {l : ℕ} (hl : 0 < l)
    (h : A.sameAbove l = true) : A.size (l-1) = A.size l := by
  cases A with
  | increasing => simp [Layout.sameAbove] at h
  | alternating =>
    simp only [Layout.sameAbove, decide_eq_true_eq] at h
    simp only [Layout.size, rowSize]
    omega

private theorem up_size (A : Layout) {l : ℕ} (hl : 0 < l)
    (h : A.sameAbove l = false) : A.size l = A.size (l-1) + 1 := by
  cases A with
  | increasing => simp [Layout.size]; omega
  | alternating =>
    simp only [Layout.sameAbove, decide_eq_false_iff_not] at h
    simp only [Layout.size, rowSize]
    omega

/-- Local strictness and lattice membership of the active row. -/
def GoodRow (L : Lattice) (k : ℕ) (x : ℕ → ℤ) : Prop :=
  (∀ i < k, InLattice L (x i)) ∧ (∀ i j, i < j → j < k → x i < x j)

theorem ordered_of_adjacent (A : Layout) {l : ℕ} (hl : 0 < l)
    {y x : ℕ → ℤ} (ha : Adjacent A l y x) :
    ∀ i j, i < j → j < A.size l → x i < x j := by
  have hnext (i : ℕ) (hi : i+1 < A.size l) : x i < x (i+1) := by
    unfold Adjacent at ha
    cases hs : A.sameAbove l with
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at ha
      have hu := up_size A hl hs
      exact (ha i (by omega)).1.trans_lt (ha i (by omega)).2
    | true =>
      simp only [hs, ite_true] at ha
      exact ((ha i (by omega)).2 hi).trans_le (ha (i+1) hi).1
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · simpa only [e] using hnext j hj
    · exact (ih (by omega) (by omega)).trans (hnext j hj)

private theorem repair_adjacent (A : Layout) {l : ℕ} (hl : 0 < l)
    {y x : ℕ → ℤ}
    (hy : ∀ i j, i < j → j < A.size (l-1) → y i < y j) :
    Adjacent A l y (repair A l y x) := by
  unfold Adjacent
  cases hs : A.sameAbove l with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hsize := up_size A hl hs
    intro i hi
    have hi0 : i < A.size l := by omega
    have hi1 : i+1 < A.size l := by omega
    constructor
    · rw [repair]
      simp only [hi0, hi, hs, Bool.false_eq_true, ite_false, ite_true]
      split_ifs with hz
      · exact min_le_right _ _
      · apply max_le (by
          have h := hy (i-1) i (by omega) hi
          omega) (min_le_right _ _)
    · rw [repair]
      simp only [hi1, hs, Bool.false_eq_true, ite_false, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
      calc
        y i < y i + 1 := by omega
        _ ≤ max (y i+1) _ := le_max_left _ _
  | true =>
    simp only [ite_true]
    have hsize := same_size A hl hs
    intro i hi
    constructor
    · simp only [repair, hi, hs, ite_true]
      exact le_max_left _ _
    · intro hj
      simp only [repair, hi, hj, hs, ite_true]
      exact max_lt (hy i (i+1) (by omega) (by omega))
        ((min_le_right _ _).trans_lt (by omega))

private theorem repair_lattice (L : Lattice) (A : Layout) {l : ℕ} (hl : 0 < l)
    {y x : ℕ → ℤ} (hy : ∀ i < A.size (l-1), InLattice L (y i))
    (hx : ∀ i < A.size l, InLattice L (x i)) (i : ℕ) (hi : i < A.size l) :
    InLattice L (repair A l y x i) := by
  by_cases hL : L = .bilateral
  · exact Or.inl hL
  · apply Or.inr
    have hy' (j : ℕ) (hj : j < A.size (l-1)) : 0 ≤ y j := (hy j hj).resolve_left hL
    have hx' : 0 ≤ x i := (hx i hi).resolve_left hL
    cases hs : A.sameAbove l with
    | true =>
      have hsize := same_size A hl hs
      simp only [repair, hi, hs, ite_true]
      exact (hy' i (by omega)).trans (le_max_left _ _)
    | false =>
      have hsize := up_size A hl hs
      simp only [repair, hi, hs, Bool.false_eq_true, ite_false, ite_true]
      split_ifs with h
      · exact le_min hx' (hy' i (by omega))
      · exact hx'
      · have hpos : 0 ≤ y (i-1) := hy' (i-1) (by omega)
        exact (show 0 ≤ y (i-1)+1 by omega).trans (le_max_left _ _)
      · have hpos : 0 ≤ y (i-1) := hy' (i-1) (by omega)
        exact (show 0 ≤ y (i-1)+1 by omega).trans (le_max_left _ _)

private theorem valid_row {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d} (h : Valid L A a)
    (l : ℕ) (hl : l < d) : GoodRow L (A.size l) (atCoord a l) :=
  ⟨h.2.1 ⟨l,hl⟩, h.2.2.1 ⟨l,hl⟩⟩

private theorem propagated_before {d : ℕ} (A : Layout) (a : Grid d)
    (source index : ℕ) (dir : Direction) (l : ℕ) (hl : l < source) :
    propagated A a source index dir l = atCoord a l := by
  cases l with
  | zero => simp [propagated, show source ≠ 0 by omega]
  | succ l => simp [propagated, hl]

private theorem propagated_at {d : ℕ} (A : Layout) (a : Grid d)
    (source index : ℕ) (dir : Direction) :
    propagated A a source index dir source = attempted a source index dir := by
  cases source <;> simp [propagated]

private theorem propagated_good {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (h : Valid L A a) (c : Clock d) (hc : Enabled L A a c.1 c.2.1 c.2.2) :
    ∀ l < d, GoodRow L (A.size l) (propagated A a c.1.val c.2.1.val c.2.2 l) ∧
      (0 < l → Adjacent A l (propagated A a c.1.val c.2.1.val c.2.2 (l-1))
        (propagated A a c.1.val c.2.1.val c.2.2 l)) := by
  let s := c.1.val
  let j := c.2.1.val
  let dir := c.2.2
  have halt : GoodRow L (A.size s) (attempted a s j dir) := by
    refine ⟨fun i hi => ?_, hc.2.2.1⟩
    by_cases e : i = j
    · subst i
      exact hc.2.1
    · have he : attempted a s j dir i = atCoord a s i := Function.update_of_ne e _ _
      rw [he]
      exact (valid_row h s c.1.isLt).1 i hi
  intro l hl
  induction l with
  | zero =>
    by_cases e : 0 = s
    · rw [show propagated A a s j dir 0 = attempted a s j dir from e ▸ propagated_at A a s j dir]
      exact ⟨e ▸ halt, fun hpos => False.elim (Nat.lt_irrefl _ hpos)⟩
    · rw [propagated_before _ _ _ _ _ _ (show 0 < s by omega)]
      exact ⟨valid_row h _ hl, fun hpos => False.elim (Nat.lt_irrefl _ hpos)⟩
  | succ l ih =>
    have hpos : 0 < l+1 := Nat.succ_pos _
    by_cases hlt : l+1 < s
    · rw [propagated_before _ _ _ _ _ _ hlt,
        propagated_before _ _ _ _ _ _ (show l+1-1 < s by omega)]
      exact ⟨valid_row h _ hl, fun hp => h.2.2.2 (l+1) hp hl⟩
    · by_cases he : l+1 = s
      · have hh : propagated A a s j dir (l+1) = attempted a s j dir := by
          rw [he, propagated_at]
        rw [hh, propagated_before _ _ _ _ _ _ (show l+1-1 < s by omega)]
        refine ⟨he ▸ halt, fun hp => ?_⟩
        rw [he]
        exact hc.2.2.2 (show 0 < s by omega)
      · have hh : propagated A a s j dir (l+1) =
            repair A (l+1) (propagated A a s j dir l) (atCoord a (l+1)) := by
          simp [propagated, hlt, he]
        have hy := (ih (by omega)).1
        have ha : Adjacent A (l+1) (propagated A a s j dir l)
            (repair A (l+1) (propagated A a s j dir l) (atCoord a (l+1))) :=
          repair_adjacent A hpos hy.2
        rw [hh]
        exact ⟨⟨repair_lattice L A hpos hy.1 (valid_row h _ hl).1, ordered_of_adjacent A hpos ha⟩,
          fun _ => ha⟩

/-- Every source clock, including a blocked wall attempt, sends a legal
array to a legal array. -/
theorem clockMove_valid {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (h : Valid L A a) (c : Clock d) : Valid L A (clockMove L A a c) := by
  classical
  by_cases hc : Enabled L A a c.1 c.2.1 c.2.2
  · have hh := propagated_good h c hc
    have he (l i : ℕ) (hl : l < d) (hi : i < A.size l) :
        atCoord (clockMove L A a c) l i = propagated A a c.1.val c.2.1.val c.2.2 l i := by
      have hid : i < d := hi.trans_le ((size_le A l).trans (Nat.succ_le_of_lt hl))
      simp [atCoord, clockMove, hc, hl, hid, hi]
    refine ⟨fun l i hi => ?_, fun l i hi => ?_, fun l i j hij hj => ?_, fun l hpos hl => ?_⟩
    · simp [clockMove, hc, not_lt.mpr hi]
    · rw [he l.val i l.isLt hi]
      exact (hh l.val l.isLt).1.1 i hi
    · rw [he l.val i l.isLt (hij.trans hj), he l.val j l.isLt hj]
      exact (hh l.val l.isLt).1.2 i j hij hj
    · have had := (hh l hl).2 hpos
      unfold Adjacent at had ⊢
      split_ifs with hs
      · rw [ite_eq_left hs] at had
        intro i hi
        have hsize := same_size A hpos (by simpa using hs)
        refine ⟨?_, fun hj => ?_⟩
        · rw [he (l-1) i (by omega) (by omega), he l i hl hi]
          exact (had i hi).1
        · rw [he l i hl hi, he (l-1) (i+1) (by omega) (by omega)]
          exact (had i hi).2 hj
      · rw [ite_eq_right hs] at had
        intro i hi
        have hsize := up_size A hpos (by simpa using hs)
        refine ⟨?_, ?_⟩
        · rw [he (l-1) i (by omega) hi, he l i hl (by omega)]
          exact (had i hi).1
        · rw [he (l-1) i (by omega) hi, he l (i+1) hl (by omega)]
          exact (had i hi).2
  · simpa [clockMove, hc] using h

end KM.GeneralGibbs
