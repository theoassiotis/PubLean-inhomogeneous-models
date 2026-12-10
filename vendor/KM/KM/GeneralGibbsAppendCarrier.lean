module

public import KM.GeneralGibbsAppendGenerator
public import DetStructures.Multilevel.GeneratorLift

/-! Exact countable carriers for appending one actual legal array row.
Canonical zero padding makes natural-index rows uniquely determined by their
finite active coordinates. The array/extended-state equivalence is literal. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.GeneralGibbs.AppendCarrier
open DetStructures.GeneratorLift
variable {L : Lattice} {A : Layout} {d : ℕ}

/-- A good lattice row with the array's canonical zero padding. -/
abbrev CanonicalRow (L : Lattice) (k : ℕ) :=
  {x : ℕ → ℤ // GoodRow L k x ∧ ∀ i, k ≤ i → x i = 0}

instance canonicalRow_countable (L : Lattice) (k : ℕ) : Countable (CanonicalRow L k) := by
  let f : CanonicalRow L k → (Fin k → ℤ) := fun x i => x.val i.val
  apply Function.Injective.countable (f := f)
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i < k
  · exact congrFun h ⟨i,hi⟩
  · rw [x.prop.2 i (by omega), y.prop.2 i (by omega)]

theorem size_le_succ (A : Layout) (l : ℕ) : A.size l ≤ l+1 := by
  cases A with
  | increasing => rfl
  | alternating => simp [Layout.size, rowSize]; omega

/-- The actual top row of a nonempty finite array, with all padding retained. -/
def canonicalTop (a : LegalState L A (d+1)) : CanonicalRow L (A.size d) :=
  ⟨atCoord a.val d,
    ⟨a.prop.2.1 (Fin.last d), a.prop.2.2.1 (Fin.last d)⟩,
    fun _ hi => atCoord_eq_zero_of_inactive a (Nat.lt_succ_self d) hi⟩

def Legal (y : CanonicalRow L (A.size d)) (x : CanonicalRow L (A.size (d+1))) : Prop :=
  Adjacent A (d+1) y.val x.val

abbrev Extended := ExtendedA (canonicalTop (L := L) (A := A) (d := d))
  (Legal (L := L) (A := A) (d := d))

theorem atCoord_lowerPrefix (a : LegalState L A (d+2)) {l : ℕ} (hl : l < d+1) :
    atCoord (lowerPrefix a).val l = atCoord a.val l :=
  atCoord_restrict (Nat.le_succ (d+1)) a.prop hl

/-- Separate the literal lower prefix and the canonical appended row. -/
def toExtended (a : LegalState L A (d+2)) : Extended (L := L) (A := A) (d := d) :=
  ⟨(lowerPrefix a, canonicalTop a), by
    change Adjacent A (d+1) (atCoord (lowerPrefix a).val d) (atCoord a.val (d+1))
    rw [atCoord_lowerPrefix a (Nat.lt_succ_self d)]
    exact a.prop.2.2.2 (d+1) (Nat.zero_lt_succ d) (Nat.lt_succ_self (d+1))⟩

/-- The old lower square uses its natural zero extension for the newly
available dummy column. The appended row supplies exactly the last row. -/
def assembleGrid (p : LegalState L A (d+1)) (x : CanonicalRow L (A.size (d+1))) : Grid (d+2) :=
  fun l i => if l.val < d+1 then atCoord p.val l.val i.val else x.val i.val

theorem atCoord_assemble_below (p : LegalState L A (d+1))
    (x : CanonicalRow L (A.size (d+1))) {l : ℕ} (hl : l < d+1) :
    atCoord (assembleGrid p x) l = atCoord p.val l := by
  funext i
  by_cases hi : i < d+2
  · simp [atCoord, assembleGrid, hl, show l < d+2 by omega, hi]
  · simp [atCoord, hi, show ¬ i < d+1 by omega]

theorem atCoord_assemble_top (p : LegalState L A (d+1))
    (x : CanonicalRow L (A.size (d+1))) :
    atCoord (assembleGrid p x) (d+1) = x.val := by
  funext i
  by_cases hi : i < d+2
  · simp [atCoord, assembleGrid, hi]
  · have hz := x.prop.2 i (by have := size_le_succ A (d+1); omega)
    simp [atCoord, hi, hz]

theorem assembleGrid_valid (p : LegalState L A (d+1))
    (x : CanonicalRow L (A.size (d+1))) (h : Legal (canonicalTop p) x) :
    Valid L A (assembleGrid p x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l i hi
    unfold assembleGrid
    split_ifs with hl
    · exact atCoord_eq_zero_of_inactive p hl hi
    · have he : l.val = d+1 := by have := l.isLt; omega
      exact x.prop.2 i.val (by simpa only [he] using hi)
  · intro l i hi
    by_cases hl : l.val < d+1
    · rw [atCoord_assemble_below p x hl]
      exact p.prop.2.1 ⟨l.val,hl⟩ i hi
    · have he : l.val = d+1 := by have := l.isLt; omega
      rw [he, atCoord_assemble_top]
      exact x.prop.1.1 i (by simpa only [he] using hi)
  · intro l i j hij hj
    by_cases hl : l.val < d+1
    · rw [atCoord_assemble_below p x hl]
      exact p.prop.2.2.1 ⟨l.val,hl⟩ i j hij hj
    · have he : l.val = d+1 := by have := l.isLt; omega
      rw [he, atCoord_assemble_top]
      exact x.prop.1.2 i j hij (by simpa only [he] using hj)
  · intro l hl hld
    by_cases hb : l < d+1
    · rw [atCoord_assemble_below p x hb,
        atCoord_assemble_below p x (show l-1 < d+1 by omega)]
      exact p.prop.2.2.2 l hl hb
    · have he : l = d+1 := by omega
      rw [he, Nat.add_sub_cancel, atCoord_assemble_top,
        atCoord_assemble_below p x (Nat.lt_succ_self d)]
      exact h

/-- Reconstruct the exact array from its lower prefix and appended row. -/
def fromExtended (a : Extended (L := L) (A := A) (d := d)) : LegalState L A (d+2) :=
  ⟨assembleGrid a.val.1 a.val.2, assembleGrid_valid a.val.1 a.val.2 a.prop⟩

theorem lowerPrefix_fromExtended (a : Extended (L := L) (A := A) (d := d)) :
    lowerPrefix (fromExtended a) = a.val.1 := by
  apply Subtype.ext
  funext l i
  change (if (Fin.castLE (Nat.le_succ (d+1)) l).val < d+1 then
      atCoord a.val.1.val (Fin.castLE (Nat.le_succ (d+1)) l).val
        (Fin.castLE (Nat.le_succ (d+1)) i).val else _) = _
  simp only [Fin.val_castLE, l.isLt, ite_true]
  exact atCoord_fin a.val.1.val l i

theorem canonicalTop_fromExtended (a : Extended (L := L) (A := A) (d := d)) :
    canonicalTop (fromExtended a) = a.val.2 := by
  apply Subtype.ext
  exact atCoord_assemble_top a.val.1 a.val.2

theorem toExtended_fromExtended (a : Extended (L := L) (A := A) (d := d)) :
    toExtended (fromExtended a) = a := by
  apply Subtype.ext
  exact Prod.ext (lowerPrefix_fromExtended a) (canonicalTop_fromExtended a)

theorem fromExtended_toExtended (a : LegalState L A (d+2)) :
    fromExtended (toExtended a) = a := by
  apply Subtype.ext
  funext l i
  change assembleGrid (lowerPrefix a) (canonicalTop a) l i = a.val l i
  unfold assembleGrid
  split_ifs with hl
  · rw [atCoord_lowerPrefix a hl]
    exact atCoord_fin a.val l i
  · have he : l.val = d+1 := by have := l.isLt; omega
    change atCoord a.val (d+1) i.val = a.val l i
    rw [← he]
    exact atCoord_fin a.val l i

/-- Exact carrier equivalence for the countable generator-lift calculation. -/
def equiv : LegalState L A (d+2) ≃ Extended (L := L) (A := A) (d := d) where
  toFun := toExtended
  invFun := fromExtended
  left_inv := fromExtended_toExtended
  right_inv := toExtended_fromExtended

@[simp] theorem equiv_lowerPrefix (a : LegalState L A (d+2)) :
    (equiv a).val.1 = lowerPrefix a := rfl

@[simp] theorem equiv_appendedRow (a : LegalState L A (d+2)) :
    (equiv a).val.2.val = appendedRow a := rfl

                                                                        
                                                                          
theorem clockGenerator_eq_lowerExtended (R : Fin (d+2) → Rates)
    (a b : LegalState L A (d+2)) :
    clockGenerator L A R a.val b.val =
      lowerExtendedGenerator (canonicalTop (L := L) (A := A) (d := d)) Legal
        (fun p q => clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) p.val q.val)
        (fun _ y' x x' => appendTransport A (d+1) y'.val x.val x'.val)
        (fun y x x' => appendOwnGenerator L A d (R (Fin.last (d+1))) y.val x.val x'.val)
        (equiv a) (equiv b) := by
  rw [clockGenerator_append]
  change _ = clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l))
      (lowerPrefix a).val (lowerPrefix b).val *
      appendTransport A (d+1) (atCoord (lowerPrefix b).val d) (appendedRow a) (appendedRow b) +
      if lowerPrefix a = lowerPrefix b then
        appendOwnGenerator L A d (R (Fin.last (d+1)))
          (atCoord (lowerPrefix a).val d) (appendedRow a) (appendedRow b)
      else 0
  rw [atCoord_lowerPrefix b (Nat.lt_succ_self d), atCoord_lowerPrefix a (Nat.lt_succ_self d)]

theorem lowerExtended_eq_clockGenerator (R : Fin (d+2) → Rates)
    (a b : Extended (L := L) (A := A) (d := d)) :
    lowerExtendedGenerator (canonicalTop (L := L) (A := A) (d := d)) Legal
        (fun p q => clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) p.val q.val)
        (fun _ y' x x' => appendTransport A (d+1) y'.val x.val x'.val)
        (fun y x x' => appendOwnGenerator L A d (R (Fin.last (d+1))) y.val x.val x'.val) a b =
      clockGenerator L A R (equiv.symm a).val (equiv.symm b).val := by
  simpa only [Equiv.apply_symm_apply] using
    (clockGenerator_eq_lowerExtended R (equiv.symm a) (equiv.symm b)).symm

#print axioms equiv
#print axioms assembleGrid_valid
#print axioms clockGenerator_eq_lowerExtended
#print axioms lowerExtended_eq_clockGenerator
end KM.GeneralGibbs.AppendCarrier
