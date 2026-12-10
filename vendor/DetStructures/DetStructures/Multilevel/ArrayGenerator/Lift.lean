module
public import DetStructures.Multilevel.ArrayGenerator.Fibre
public import DetStructures.Multilevel.ArrayGenerator.Clocks

/-! The lower fibre link is lifted by preserving the actual upper coordinate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

def arrayLink (E : Environment) (N B : ℕ) : Matrix (RowPair N B) (ArrayPair N B) ℝ :=
  GeneratorLift.liftedLink arrayTop LegalRows (fibreMatrix E N B)

def pairFibreEntry (E : Environment) {N B : ℕ} (x : KM.Chamber (N + 1) B)
    (p : KM.Chamber N B × KM.Chamber (N + 1) B) : ℝ :=
  if x = p.2 then doobLink E (KM.chamberEmbed p.2).val (KM.chamberEmbed p.1).val else 0

def pairFibreMatrix (E : Environment) (N B : ℕ) : Matrix (KM.Chamber (N + 1) B) (RowPair N B) ℝ :=
  fun x p => pairFibreEntry E x p.val

theorem pairFibreMatrix_eq (E : Environment) {N B : ℕ}
    (x : KM.Chamber (N + 1) B) (p : RowPair N B) :
    pairFibreMatrix E N B x p = FiniteDoob.fibreLinkMatrix E N B x (rowPairAsTwo p) := by
  rw [FiniteDoob.fibreLinkMatrix_apply]
  rfl

theorem fibreMatrix_assemble (E : Environment) {N B : ℕ}
    (x : KM.Chamber (N + 1) B) (q : ArrayPair N B) :
    fibreMatrix E (N + 1) B x (arrayAssemble q) =
      (pairFibreMatrix E N B * arrayLink E N B) x q := by
  rw [Matrix.mul_apply]
  change _ = ∑ p : RowPair N B, pairFibreEntry E x p.val *
    GeneratorLift.liftedLink arrayTop LegalRows (fibreMatrix E N B) p q
  rw [GeneratorLift.sum_lifted_right arrayTop LegalRows (fibreMatrix E N B)
    (fibreMatrix_support E) q (pairFibreEntry E x)]
  rw [fibreMatrix_succ_factor, ← pairFibreMatrix_eq]
  rfl

def assembledGenerator (E : Environment) (N B : ℕ) : Matrix (ArrayPair N B) (ArrayPair N B) ℝ :=
  fun p q => arrayGenerator E (N + 1) B (arrayAssemble p) (arrayAssemble q)

theorem arrayLink_generator_intertwining (E : Environment) {N B : ℕ}
    (hgen : fibreMatrix E N B * arrayGenerator E N B =
      rowGenerator E N B * fibreMatrix E N B) :
    arrayLink E N B * assembledGenerator E N B =
      GeneratorLift.projectedExtendedGenerator LegalRows (rowGenerator E N B)
        upperTransport (upperClockGenerator E) * arrayLink E N B := by
  have he : assembledGenerator E N B = GeneratorLift.lowerExtendedGenerator
      arrayTop LegalRows (arrayGenerator E N B) upperTransport (upperClockGenerator E) := by
    ext p q
    exact arrayGenerator_assemble E p q
  rw [he]
  exact GeneratorLift.generator_intertwining arrayTop LegalRows (fibreMatrix E N B)
      (arrayGenerator E N B) (rowGenerator E N B) upperTransport (upperClockGenerator E)
      (fibreMatrix_support E) hgen

end DetStructures.Multilevel
