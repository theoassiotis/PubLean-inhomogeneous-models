module

public import KM.GeneralGibbsTopGeometry

/-! Splitting off the last row of the original array clock generator.
A prefix update transports the new top row by the deterministic repair;
the top's own clocks have support only on a fixed prefix. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DetStructures (delta)
open scoped BigOperators

namespace KM.GeneralGibbs

open Function

attribute [local instance] Classical.propDecidable

variable {L : Lattice} {A : Layout} {d : ℕ}

private theorem size_le_succ (A : Layout) (n : ℕ) : A.size n ≤ n+1 := by
  cases A with
  | increasing => rfl
  | alternating => simp [Layout.size, rowSize]; omega

private theorem size_of_up (A : Layout) {l : ℕ} (hl : 0 < l)
    (h : A.sameAbove l = false) : A.size l = A.size (l-1)+1 := by
  cases A with
  | increasing => simp [Layout.size]; omega
  | alternating =>
    simp only [Layout.sameAbove, decide_eq_false_iff_not] at h
    simp only [Layout.size, rowSize]
    omega

/-- Repair leaves a row unchanged when it already interlaces with the lower row. -/
theorem repair_eq_of_adjacent (A : Layout) {l : ℕ} (hl : 0 < l) {y x : ℕ → ℤ}
    (ha : Adjacent A l y x) (hz : ∀ i, A.size l ≤ i → x i = 0) :
    repair A l y x = x := by
  funext i
  by_cases hi : i < A.size l
  · unfold Adjacent at ha
    unfold repair
    simp only [hi, ite_true]
    cases h : A.sameAbove l with
    | true =>
      simp only [h, ite_true] at ha ⊢
      have hy := ha i hi
      split_ifs with hj
      · rw [min_eq_left (by have := hy.2 hj; omega), max_eq_right hy.1]
      · exact max_eq_right hy.1
    | false =>
      simp only [h, Bool.false_eq_true, ite_false] at ha ⊢
      have hmin : (if i < A.size (l-1) then min (x i) (y i) else x i) = x i := by
        split_ifs with hi'
        · exact min_eq_left (ha i hi').1
        · rfl
      rw [hmin]
      split_ifs with h0
      · rfl
      · have hn := size_of_up A hl h
        have hprev : i-1 < A.size (l-1) := by omega
        have hbound := (ha (i-1) hprev).2
        rw [show i-1+1=i by omega] at hbound
        exact max_eq_right (by omega)
  · rw [repair, ite_eq_right hi, hz i (Nat.le_of_not_lt hi)]

/-- The zero padding convention also holds for the natural-coordinate map. -/
theorem atCoord_eq_zero_of_inactive (a : LegalState L A d)
    {l i : ℕ} (hl : l < d) (hi : A.size l ≤ i) : atCoord a.val l i = 0 := by
  by_cases h : i < d
  · simpa only [atCoord, dite_eq_left hl, dite_eq_left h] using a.prop.1 ⟨l,hl⟩ ⟨i,h⟩ hi
  · simp [atCoord, h]

/-- The top row in an array with depth at least two, with its zero padding. -/
abbrev appendedRow (a : LegalState L A (d+2)) : ℕ → ℤ := atCoord a.val (d+1)

/-- The row closing the lower prefix of an array of depth at least two. -/
abbrev prefixTop (a : LegalState L A (d+2)) : ℕ → ℤ := atCoord a.val d

private theorem repair_prefixTop (a : LegalState L A (d+2)) :
    repair A (d+1) (prefixTop a) (appendedRow a) = appendedRow a := by
  apply repair_eq_of_adjacent A (Nat.zero_lt_succ d)
  · exact a.prop.2.2.2 (d+1) (Nat.zero_lt_succ d) (Nat.lt_succ_self (d+1))
  · exact fun i hi => atCoord_eq_zero_of_inactive a (Nat.lt_succ_self (d+1)) hi

/-- Every lower clock carries the last row by repairing it against the
updated prefix top. This includes blocked lower attempts. -/
theorem appendedRow_legalMove_of_below (a : LegalState L A (d+2))
    (c : Clock (d+2)) (hc : c.1.val < d+1) :
    appendedRow (legalMove a c) =
      repair A (d+1) (prefixTop (legalMove a c)) (appendedRow a) := by
  classical
  by_cases he : Enabled L A a.val c.1 c.2.1 c.2.2
  · rw [show appendedRow (legalMove a c) = _ from
        atCoord_legalMove_enabled a c he (d+1) (by omega),
      show prefixTop (legalMove a c) = _ from
        atCoord_legalMove_enabled a c he d (by omega)]
    simp [propagated, show ¬ d+1 < c.1.val by omega, show d+1 ≠ c.1.val by omega]
  · have hf : legalMove a c = a := Subtype.ext (by simp [legalMove, clockMove, he])
    rw [hf, repair_prefixTop]

abbrev lowerPrefix (a : LegalState L A (d+2)) : LegalState L A (d+1) :=
  restrictLegal (Nat.le_succ (d+1)) a

private theorem prefixTop_congr {a b : LegalState L A (d+2)}
    (h : lowerPrefix a = lowerPrefix b) : prefixTop a = prefixTop b := by
  rw [show prefixTop a = atCoord (lowerPrefix a).val d from
    (atCoord_restrict (Nat.le_succ (d+1)) a.prop (Nat.lt_succ_self d)).symm, h]
  exact atCoord_restrict (Nat.le_succ (d+1)) b.prop (Nat.lt_succ_self d)

private theorem grid_eq_iff_lowerPrefix_appendedRow (a b : LegalState L A (d+2)) :
    a.val = b.val ↔ lowerPrefix a = lowerPrefix b ∧ appendedRow a = appendedRow b := by
  constructor
  · intro h
    have he : a = b := Subtype.ext h
    subst b
    exact ⟨rfl, rfl⟩
  · rintro ⟨hp, ht⟩
    funext l i
    rw [← atCoord_fin a.val l i, ← atCoord_fin b.val l i]
    by_cases hl : l.val < d+1
    · rw [← atCoord_restrict (Nat.le_succ (d+1)) a.prop hl,
        ← atCoord_restrict (Nat.le_succ (d+1)) b.prop hl]
      exact congrFun (congrArg (fun z : LegalState L A (d+1) => atCoord z.val l.val) hp) i.val
    · have he : l.val = d+1 := by omega
      rw [he]
      exact congrFun ht i.val

private theorem delta_grid_eq_delta_prefix_mul_delta_row (a b : LegalState L A (d+2)) :
    delta a.val b.val =
      delta (lowerPrefix a).val (lowerPrefix b).val * delta (appendedRow a) (appendedRow b) := by
  classical
  have h : a.val = b.val ↔ (lowerPrefix a).val = (lowerPrefix b).val ∧
      appendedRow a = appendedRow b :=
    (grid_eq_iff_lowerPrefix_appendedRow a b).trans (and_congr Subtype.ext_iff Iff.rfl)
  by_cases hp : (lowerPrefix a).val = (lowerPrefix b).val <;>
    by_cases ht : appendedRow a = appendedRow b <;> simp [delta, h, hp, ht]

/-- Transport on the newly appended row for a transition from lower top
(y) to lower top (y'). The new row is deterministic. -/
def appendTransport (A : Layout) (l : ℕ) (y' x x' : ℕ → ℤ) : ℝ :=
  delta (repair A l y' x) x'

private theorem lowerClock_delta_factor (a b : LegalState L A (d+2))
    (c : Clock (d+2)) (hc : c.1.val < d+1) :
    delta (legalMove a c).val b.val - delta a.val b.val =
      (delta (lowerPrefix (legalMove a c)).val (lowerPrefix b).val -
        delta (lowerPrefix a).val (lowerPrefix b).val) *
      appendTransport A (d+1) (prefixTop b) (appendedRow a) (appendedRow b) := by
  classical
  have hf (a' : LegalState L A (d+2))
      (he : appendedRow a' = repair A (d+1) (prefixTop a') (appendedRow a)) :
      delta a'.val b.val = delta (lowerPrefix a').val (lowerPrefix b).val *
        appendTransport A (d+1) (prefixTop b) (appendedRow a) (appendedRow b) := by
    rw [delta_grid_eq_delta_prefix_mul_delta_row]
    by_cases h : (lowerPrefix a').val = (lowerPrefix b).val
    · rw [he, prefixTop_congr (Subtype.ext h), appendTransport]
    · simp [delta, h]
  rw [hf (legalMove a c) (appendedRow_legalMove_of_below a c hc),
    hf a (repair_prefixTop a).symm, sub_mul]

/-- The part of the array generator consisting of clocks on the retained
prefix, with their complete effects on the appended row. -/
theorem clockGenerator_below_eq_transport (R : Fin (d+2) → Rates)
    (a b : LegalState L A (d+2)) :
    (∑ c : Clock (d+2), if c.1.val < d+1 then
      clockRate A R a.val c * (delta (legalMove a c).val b.val - delta a.val b.val) else 0) =
      clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l))
        (lowerPrefix a).val (lowerPrefix b).val *
      appendTransport A (d+1) (prefixTop b) (appendedRow a) (appendedRow b) := by
  classical
  let h := Nat.le_succ (d+1)
  let f (c : Clock (d+2)) : ℝ :=
    if c.1.val < d+1 then
      clockRate A R a.val c * (delta (legalMove a c).val b.val - delta a.val b.val) else 0
  have hι : Injective (embedClock h) := by
    intro c c' he
    exact Prod.ext (Fin.ext (congrArg (fun w : Clock (d+2) => w.1.val) he))
      (Prod.ext (Fin.ext (congrArg (fun w : Clock (d+2) => w.2.1.val) he))
        (congrArg (fun w : Clock (d+2) => w.2.2) he))
  have hsum : (∑ c : Clock (d+1), f (embedClock h c)) = ∑ c : Clock (d+2), f c := by
    apply Fintype.sum_of_injective (embedClock h) hι
    · intro c hc
      by_cases hs : c.1.val < d+1
      · have hi : d+1 ≤ c.2.1.val := by
          by_contra hi
          exact hc ⟨(⟨c.1.val,hs⟩, ⟨c.2.1.val, by omega⟩, c.2.2),
            Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl)⟩
        have hb := size_le_succ A c.1.val
        dsimp only [f]
        rw [ite_eq_left hs]
        simp [clockRate, show ¬ c.2.1.val < A.size c.1.val by omega]
      · exact ite_eq_right hs
    · intro c
      rfl
  change (∑ c : Clock (d+2), f c) = _
  rw [← hsum, clockGenerator, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have hc : (embedClock h c).1.val < d+1 := c.1.isLt
  simp only [f, hc, ite_true, lowerClock_delta_factor a b _ hc, mul_assoc]
  have he : (lowerPrefix (legalMove a (embedClock h c))).val =
      clockMove L A (lowerPrefix a).val c := restrictGrid_clockMove h a.prop c
  rw [he]
  rfl

/-- A top-row attempted move in terms of just the two adjacent rows. -/
def appendOwnMove (L : Lattice) (A : Layout) (l : ℕ) (y x : ℕ → ℤ)
    (i : ℕ) (δ : Direction) : ℕ → ℤ :=
  let moved := Function.update x i (match δ with | .right => x i+1 | .left => x i-1)
  if i < A.size l ∧ InLattice L (moved i) ∧
    (∀ j k, j < k → k < A.size l → moved j < moved k) ∧ Adjacent A l y moved then
    moved
  else x

/-- Signed generator of the appended row's own clocks with the lower
row frozen. Blocked moves, including wall attempts, contribute zero. -/
def appendOwnGenerator (L : Lattice) (A : Layout) (d : ℕ) (R : Rates)
    (y x x' : ℕ → ℤ) : ℝ :=
  ∑ c : Fin (d+2) × Direction,
    (if c.1.val < A.size (d+1) then
      (match c.2 with | .right => R.birth (x c.1.val) | .left => R.death (x c.1.val))
    else 0) *
    (delta (appendOwnMove L A (d+1) y x c.1.val c.2) x' - delta x x')

private theorem appendedRow_legalMove_top (a : LegalState L A (d+2))
    (i : Fin (d+2)) (δ : Direction) :
    appendedRow (legalMove a (Fin.last (d+1), i, δ)) =
      appendOwnMove L A (d+1) (prefixTop a) (appendedRow a) i.val δ := by
  classical
  let moved := Function.update (appendedRow a) i.val
    (match δ with | .right => appendedRow a i.val+1 | .left => appendedRow a i.val-1)
  have he : Enabled L A a.val (Fin.last (d+1)) i δ ↔
      i.val < A.size (d+1) ∧ InLattice L (moved i.val) ∧
      (∀ j k, j < k → k < A.size (d+1) → moved j < moved k) ∧
        Adjacent A (d+1) (prefixTop a) moved := by
    simp only [Enabled, Fin.val_last, Nat.zero_lt_succ, true_imp_iff, Nat.add_sub_cancel, moved, attempted, appendedRow, prefixTop]
    rfl
  by_cases hh : Enabled L A a.val (Fin.last (d+1)) i δ
  · rw [show appendedRow (legalMove a (Fin.last (d+1), i, δ)) = _ from
      atCoord_legalMove_enabled a _ hh (d+1) (by omega)]
    change _ = if i.val < A.size (d+1) ∧ InLattice L (moved i.val) ∧
      (∀ j k, j < k → k < A.size (d+1) → moved j < moved k) ∧
      Adjacent A (d+1) (prefixTop a) moved then moved else appendedRow a
    rw [ite_eq_left (he.mp hh)]
    simp [propagated, moved, attempted, appendedRow]
    rfl
  · have hv : legalMove a (Fin.last (d+1), i, δ) = a :=
      Subtype.ext (by simp [legalMove, clockMove, hh])
    rw [hv]
    change _ = if i.val < A.size (d+1) ∧ InLattice L (moved i.val) ∧
      (∀ j k, j < k → k < A.size (d+1) → moved j < moved k) ∧
      Adjacent A (d+1) (prefixTop a) moved then moved else appendedRow a
    exact (ite_eq_right (fun hh' => hh (he.mpr hh'))).symm

/-- The remaining clocks are on the new row, keeping the lower array fixed. -/
theorem clockGenerator_top_eq_own (R : Fin (d+2) → Rates)
    (a b : LegalState L A (d+2)) :
    (∑ c : Clock (d+2), if c.1.val < d+1 then 0 else
      clockRate A R a.val c * (delta (legalMove a c).val b.val - delta a.val b.val)) =
      if lowerPrefix a = lowerPrefix b then
        appendOwnGenerator L A d (R (Fin.last (d+1))) (prefixTop a) (appendedRow a) (appendedRow b)
      else 0 := by
  classical
  let ι (c : Fin (d+2) × Direction) : Clock (d+2) := (Fin.last (d+1), c.1, c.2)
  let f (c : Clock (d+2)) : ℝ := if c.1.val < d+1 then 0 else
      clockRate A R a.val c * (delta (legalMove a c).val b.val - delta a.val b.val)
  have hι : Injective ι := fun _ _ h => congrArg Prod.snd h
  have hsum : (∑ c : Fin (d+2) × Direction, f (ι c)) = ∑ c : Clock (d+2), f c := by
    apply Fintype.sum_of_injective ι hι
    · intro c hc
      have hs : c.1.val < d+1 := by
        by_contra hn
        have hz : c.1.val = d+1 := by have := c.1.isLt; omega
        exact hc ⟨c.2, Prod.ext (Fin.ext hz.symm) rfl⟩
      exact ite_eq_left hs
    · intro c
      rfl
  change (∑ c : Clock (d+2), f c) = _
  rw [← hsum]
  have hf (c : Fin (d+2) × Direction) : lowerPrefix (legalMove a (ι c)) = lowerPrefix a :=
    Subtype.ext (restrictGrid_clockMove_of_above (Nat.le_succ (d+1)) a.prop (ι c) (by simp [ι]))
  by_cases h : lowerPrefix a = lowerPrefix b
  · rw [ite_eq_left h, appendOwnGenerator]
    apply Finset.sum_congr rfl
    intro c _
    have hd : delta (lowerPrefix b).val (lowerPrefix b).val = 1 := by simp [delta]
    simp only [f, ι, Fin.val_last, lt_self_iff_false, ite_false,
      delta_grid_eq_delta_prefix_mul_delta_row, hf c, h, hd, one_mul, appendedRow_legalMove_top]
    congr 1
    unfold clockRate
    simp only [Fin.val_last]
    rw [show appendedRow a c.1.val = a.val (Fin.last (d+1)) c.1 from
      atCoord_fin a.val (Fin.last (d+1)) c.1]
    rfl
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro c _
    simp only [f, ι, Fin.val_last, lt_self_iff_false, ite_false,
      delta_grid_eq_delta_prefix_mul_delta_row, hf c]
    simp [delta, show (lowerPrefix a).val ≠ (lowerPrefix b).val from fun h' => h (Subtype.ext h')]

/-- The literal Section 3 clock generator has the lower-transport plus
upper-own form used in the countable Gibbs lift. The identity includes
the diagonal and is independent of a total-rate bound. -/
theorem clockGenerator_append (R : Fin (d+2) → Rates) (a b : LegalState L A (d+2)) :
    clockGenerator L A R a.val b.val =
      clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l))
        (lowerPrefix a).val (lowerPrefix b).val *
        appendTransport A (d+1) (prefixTop b) (appendedRow a) (appendedRow b) +
      if lowerPrefix a = lowerPrefix b then
        appendOwnGenerator L A d (R (Fin.last (d+1))) (prefixTop a) (appendedRow a) (appendedRow b)
      else 0 := by
  rw [← clockGenerator_below_eq_transport R a b, ← clockGenerator_top_eq_own R a b,
    ← Finset.sum_add_distrib]
  unfold clockGenerator
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.1.val < d+1
  · simp only [h, ite_true, add_zero, legalMove]
  · simp only [h, ite_false, zero_add, legalMove]

end KM.GeneralGibbs
