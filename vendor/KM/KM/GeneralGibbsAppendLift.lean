module

public import KM.GeneralGibbsAppendCarrier
public import KM.CountableGeneratorLift

/-! Conditional countable generator lifting on the exact general array
carrier. The lower-prefix generator relation is an explicit premise. The
projected adjacent-generator identification and semigroup transfer remain
separate obligations; no source Gibbs evolution statement is claimed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.GeneralGibbs.AppendLift
open DetStructures.GeneratorLift
open AppendCarrier
variable {L : Lattice} {A : Layout} {d : ℕ}

abbrev ProjectedState := ExtendedY (AppendCarrier.Legal (L := L) (A := A) (d := d))

/-- The exact lifted lower-prefix link, now indexed by actual full arrays. -/
def arrayLink (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (p : ProjectedState (L := L) (A := A) (d := d)) (a : LegalState L A (d+2)) : ℝ :=
  liftedLink (canonicalTop (L := L) (A := A) (d := d)) AppendCarrier.Legal Λ p (equiv a)

/-- The two explicit adjacent-row terms obtained from the source transport
and source own-row clocks. Identification with a source adjacent semigroup
is not included in this definition. -/
def projectedGenerator (R : Fin (d+2) → Rates)
    (Q : Matrix (CanonicalRow L (A.size d)) (CanonicalRow L (A.size d)) ℝ) :
    Matrix (ProjectedState (L := L) (A := A) (d := d)) (ProjectedState (L := L) (A := A) (d := d)) ℝ :=
  projectedExtendedGenerator AppendCarrier.Legal Q
    (fun _ y' x x' => appendTransport A (d+1) y'.val x.val x'.val)
    (fun y x x' => appendOwnGenerator L A d (R (Fin.last (d+1))) y.val x.val x'.val)

@[simp] theorem arrayLink_eq
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (p : ProjectedState (L := L) (A := A) (d := d)) (a : LegalState L A (d+2)) :
    arrayLink Λ p a = if canonicalTop a = p.val.2 then Λ p.val.1 (lowerPrefix a) else 0 := rfl

/-- A proved lower-prefix generator relation lifts to the actual whole-array
clock generator. Both signed sums are genuine `HasSum` statements; no totalized
`tsum`, bounded-rate premise or semigroup correspondence substitutes for them. -/
theorem generator_intertwining (R : Fin (d+2) → Rates)
    (Q : Matrix (CanonicalRow L (A.size d)) (CanonicalRow L (A.size d)) ℝ)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hgen : ∀ y a', HasSum (fun a : LegalState L A (d+1) => Λ y a *
        clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) a.val a'.val)
      (Q y (canonicalTop a') * Λ (canonicalTop a') a'))
    (p : ProjectedState (L := L) (A := A) (d := d)) (b : LegalState L A (d+2)) :
    ∃ s : ℝ,
      HasSum (fun a : LegalState L A (d+2) => arrayLink Λ p a * clockGenerator L A R a.val b.val) s ∧
      HasSum (fun z : ProjectedState (L := L) (A := A) (d := d) =>
        projectedGenerator R Q p z * arrayLink Λ z b) s := by
  classical
  obtain ⟨s, hs, ht⟩ := KM.CountableGeneratorLift.generator_intertwining
    (canonicalTop (L := L) (A := A) (d := d)) AppendCarrier.Legal Λ hsupport
    (fun a a' => clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) a.val a'.val)
    Q (fun _ y' x x' => appendTransport A (d+1) y'.val x.val x'.val)
    (fun y x x' => appendOwnGenerator L A d (R (Fin.last (d+1))) y.val x.val x'.val)
    hgen p (equiv b)
  refine ⟨s, ?_, ht⟩
  have h := (equiv.hasSum_iff).mpr hs
  convert h using 1
  funext a
  rw [clockGenerator_eq_lowerExtended R a b]
  rfl

#print axioms generator_intertwining
end KM.GeneralGibbs.AppendLift
