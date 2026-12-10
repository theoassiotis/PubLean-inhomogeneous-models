module

public import KM.GeneralGibbsBoundedPaths

/-! Each push carries a coordinate at most one lattice step, in the
direction of the initiating clock. A fixed target therefore has finitely
many generator predecessors, also on the bilateral lattice. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators
namespace KM.GeneralGibbs

/-- Moving every lower coordinate within an interval containing zero
moves each repaired upper coordinate within the same interval. -/
theorem repair_displacement {A : Layout} {l : ℕ} (hl : 0 < l)
    {y y' x : ℕ → ℤ} (ha : Adjacent A l y x)
    (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hy : ∀ i, y i + lo ≤ y' i ∧ y' i ≤ y i + hi)
    (i : ℕ) (h : i < A.size l) :
    x i + lo ≤ repair A l y' x i ∧ repair A l y' x i ≤ x i + hi := by
  unfold Adjacent at ha
  cases hh : A.sameAbove l with
  | true =>
    simp only [hh, ite_true] at ha
    simp only [repair, h, hh, ite_true]
    have hfloor : y' i ≤ x i + hi := by
      have h₁ := (hy i).2
      have h₂ := (ha i h).1
      omega
    by_cases hj : i+1 < A.size l
    · rw [ite_eq_left hj]
      constructor
      · apply le_trans _ (le_max_right _ _)
        refine le_min (by omega) ?_
        have hs := (ha i h).2 hj
        have ht := (hy (i+1)).1
        omega
      · exact max_le hfloor ((min_le_left _ _).trans (by omega))
    · rw [ite_eq_right hj]
      exact ⟨(show x i + lo ≤ x i by omega).trans (le_max_right _ _),
        max_le hfloor (by omega)⟩
  | false =>
    simp only [hh, Bool.false_eq_true, ite_false] at ha
    simp only [repair, h, hh, Bool.false_eq_true, ite_false, ite_true]
    let u := if i < A.size (l-1) then min (x i) (y' i) else x i
    have hu : x i + lo ≤ u ∧ u ≤ x i + hi := by
      dsimp only [u]
      split_ifs with hrow
      · refine ⟨le_min (by omega) ?_, (min_le_left _ _).trans (by omega)⟩
        have h₁ := (ha i hrow).1
        have h₂ := (hy i).1
        omega
      · constructor <;> omega
    change x i + lo ≤ (if i = 0 then u else max (y' (i-1)+1) u) ∧
      (if i = 0 then u else max (y' (i-1)+1) u) ≤ x i + hi
    by_cases hz : i = 0
    · simpa only [hz, ite_true] using hu
    · have hsz : A.size l = A.size (l-1)+1 := by
        cases A with
        | increasing => simp [Layout.size]; omega
        | alternating =>
          simp only [Layout.sameAbove, decide_eq_false_iff_not] at hh
          simp only [Layout.size, rowSize]
          omega
      have hb := (ha (i-1) (by omega)).2
      have hn : i - 1 + 1 = i := by omega
      rw [hn] at hb
      rw [ite_eq_right hz]
      exact ⟨hu.1.trans (le_max_right _ _), max_le (by have := (hy (i-1)).2; omega) hu.2⟩

private def shiftLow : Direction → ℤ
  | .left => -1
  | .right => 0

private def shiftHigh : Direction → ℤ
  | .left => 0
  | .right => 1

private theorem attempted_displacement {d : ℕ} (a : Grid d) (l j : ℕ) (δ : Direction) (i : ℕ) :
    atCoord a l i + shiftLow δ ≤ attempted a l j δ i ∧
      attempted a l j δ i ≤ atCoord a l i + shiftHigh δ := by
  classical
  by_cases h : i = j
  · subst i
    cases δ <;> simp [attempted, shiftLow, shiftHigh]
  · cases δ <;> simp [attempted, shiftLow, shiftHigh, Function.update_of_ne h]

private theorem propagated_displacement {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (ha : Valid L A a) (c : Clock d) (l : ℕ) (hl : l < d) (i : ℕ) :
    atCoord a l i + shiftLow c.2.2 ≤ propagated A a c.1.val c.2.1.val c.2.2 l i ∧
      propagated A a c.1.val c.2.1.val c.2.2 l i ≤ atCoord a l i + shiftHigh c.2.2 := by
  have h₀ : shiftLow c.2.2 ≤ 0 := by cases c.2.2 <;> norm_num [shiftLow]
  have h₁ : 0 ≤ shiftHigh c.2.2 := by cases c.2.2 <;> norm_num [shiftHigh]
  induction l generalizing i with
  | zero =>
    rw [propagated]
    split_ifs
    · exact attempted_displacement a _ _ _ _
    · constructor <;> omega
  | succ l ih =>
    rw [propagated]
    split_ifs with hlt he
    · constructor <;> omega
    · exact attempted_displacement a _ _ _ _
    · by_cases hi : i < A.size (l+1)
      · exact repair_displacement (Nat.succ_pos l)
          (ha.2.2.2 _ (Nat.succ_pos l) hl) _ _ h₀ h₁ (fun j => ih (by omega) j) i hi
      · rw [show repair A (l+1) _ _ i = 0 by simp [repair, hi]]
        have hz : atCoord a (l+1) i = 0 := by
          by_cases hd : i < d
          · have hz := ha.1 ⟨l+1,hl⟩ ⟨i,hd⟩ (Nat.le_of_not_lt hi)
            simpa only [atCoord, dite_eq_left hl, dite_eq_left hd] using hz
          · simp [atCoord, hd]
        rw [hz]
        constructor <;> omega

private theorem clockMove_shift_bounds {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (ha : Valid L A a) (c : Clock d) (l i : Fin d) :
    a l i + shiftLow c.2.2 ≤ clockMove L A a c l i ∧
      clockMove L A a c l i ≤ a l i + shiftHigh c.2.2 := by
  classical
  have hlo : shiftLow c.2.2 ≤ 0 := by cases c.2.2 <;> norm_num [shiftLow]
  have hhi : 0 ≤ shiftHigh c.2.2 := by cases c.2.2 <;> norm_num [shiftHigh]
  by_cases he : Enabled L A a c.1 c.2.1 c.2.2
  · rw [clockMove, ite_eq_left he]
    by_cases hi : i.val < A.size l.val
    · simp only [hi, ite_true]
      have h := propagated_displacement ha c l.val l.isLt i.val
      have hc : atCoord a l.val i.val = a l i := by simp [atCoord, l.isLt, i.isLt]
      rw [hc] at h
      exact h
    · simp only [hi, ite_false, ha.1 l i (Nat.le_of_not_lt hi)]
      constructor <;> omega
  · rw [clockMove, ite_eq_right he]
    constructor <;> omega

theorem clockMove_directed_displacement {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (ha : Valid L A a) (c : Clock d) (l i : Fin d) :
    match c.2.2 with
    | .left => a l i - 1 ≤ clockMove L A a c l i ∧ clockMove L A a c l i ≤ a l i
    | .right => a l i ≤ clockMove L A a c l i ∧ clockMove L A a c l i ≤ a l i + 1 := by
  have h := clockMove_shift_bounds ha c l i
  cases he : c.2.2 <;> simp only [he, shiftLow, shiftHigh, add_zero] at h ⊢ <;> omega

theorem clockMove_displacement {L : Lattice} {A : Layout} {d : ℕ} {a : Grid d}
    (ha : Valid L A a) (c : Clock d) (l i : Fin d) :
    a l i - 1 ≤ clockMove L A a c l i ∧ clockMove L A a c l i ≤ a l i + 1 := by
  have h := clockMove_directed_displacement ha c l i
  cases he : c.2.2 <;> rw [he] at h <;> omega

theorem clockGenerator_finite_predecessors {L : Lattice} {A : Layout} {d : ℕ}
    (R : Fin d → Rates) (b : LegalState L A d) :
    {a : LegalState L A d | clockGenerator L A R a.val b.val ≠ 0}.Finite := by
  classical
  let S := {a : LegalState L A d | ∀ l i,
    a.val l i ∈ Icc (b.val l i-1) (b.val l i+1)}
  have hS : S.Finite := by
    let f (a : S) (l i : Fin d) : ↥(Icc (b.val l i-1) (b.val l i+1)) :=
      ⟨a.val.val l i, a.prop l i⟩
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (funext fun l => funext fun i =>
        congrArg Subtype.val (congrFun (congrFun h l) i)))
    let hfinite (l i : Fin d) : Finite ↥(Icc (b.val l i-1) (b.val l i+1)) := finite_Icc _ _
    let : Finite S := Finite.of_injective f hf
    exact Set.toFinite S
  apply hS.subset
  intro a ha
  change clockGenerator L A R a.val b.val ≠ 0 at ha
  have hstep : a.val = b.val ∨ ∃ c : Clock d, clockMove L A a.val c = b.val := by
    by_contra h
    push Not at h
    apply ha
    unfold clockGenerator
    simp [DetStructures.delta, h.1, h.2]
  intro l i
  change b.val l i - 1 ≤ a.val l i ∧ a.val l i ≤ b.val l i + 1
  rcases hstep with he | ⟨c,hc⟩
  · rw [he]
    constructor <;> omega
  · have hm := clockMove_displacement a.prop c l i
    rw [hc] at hm
    omega

end KM.GeneralGibbs
