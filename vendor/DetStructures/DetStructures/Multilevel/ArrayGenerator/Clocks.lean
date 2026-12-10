module
public import DetStructures.Multilevel.FiniteArray.Geometry

/-! Literal transported clock generators on lower-array/upper-row pairs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

def upperTransport {N B : ℕ} (y y' : KM.Chamber N B)
    (x z : KM.Chamber (N + 1) B) : ℝ :=
  delta (liftUpper (KM.chamberEmbed y).val (KM.chamberEmbed y').val
    (KM.chamberEmbed x).val) (KM.chamberEmbed z).val

def upperClockGenerator (E : Environment) {N B : ℕ} (y : KM.Chamber N B)
    (x z : KM.Chamber (N + 1) B) : ℝ :=
  ∑ j : Fin (N + 1), E.rate ((KM.chamberEmbed x).val j) *
    (delta (TwoDynamics.upperBirth ((KM.chamberEmbed y).val, (KM.chamberEmbed x).val) j).2
      (KM.chamberEmbed z).val - delta (KM.chamberEmbed x).val (KM.chamberEmbed z).val)

theorem arrayGenerator_assemble (E : Environment) {N B : ℕ} (p q : ArrayPair N B) :
    arrayGenerator E (N + 1) B (arrayAssemble p) (arrayAssemble q) =
      GeneratorLift.lowerExtendedGenerator arrayTop LegalRows
        (arrayGenerator E N B) upperTransport (upperClockGenerator E) p q := by
  rw [arrayGenerator_apply]
  have hp : Interlaces (lastRow p.val.1.val) (KM.chamberEmbed p.val.2).val := by
    simpa only [LegalRows, chamberEmbed_arrayTop_lastRow] using p.property
  change clockGenerator E (stack p.val.1.val (KM.chamberEmbed p.val.2).val)
    (stack q.val.1.val (KM.chamberEmbed q.val.2).val) = _
  rw [clockGenerator_stack E _ _ _ _ p.val.1.property.1 (KM.chamberEmbed p.val.2).property hp]
  simp only [GeneratorLift.lowerExtendedGenerator, upperTransport, upperClockGenerator,
    arrayGenerator_apply, chamberEmbed_arrayTop_lastRow]
  by_cases he : p.val.1 = q.val.1
  · simp [delta, he]
  · have hn : p.val.1.val ≠ q.val.1.val := fun h => he (Subtype.ext h)
    simp [delta, he, hn]

end DetStructures.Multilevel
