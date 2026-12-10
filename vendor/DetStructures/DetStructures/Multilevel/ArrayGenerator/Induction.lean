module
public import DetStructures.Multilevel.ArrayGenerator.Lift
public import DetStructures.Multilevel.ArrayGenerator.Base
public import DetStructures.Multilevel.TwoLevelGenerator

/-! Induction over actual array depth: two-level intertwining and the exact
Gibbs product factorization close the full finite generator relation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

theorem pairFibreMatrix_generator (E : Environment) (N B : ℕ) :
    pairFibreMatrix E N B *
        GeneratorLift.projectedExtendedGenerator LegalRows (rowGenerator E N B)
          upperTransport (upperClockGenerator E) =
      rowGenerator E (N + 1) B * pairFibreMatrix E N B := by
  ext x r
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc
    _ = ∑ q : TwoDynamics.FiniteTwo N B,
        FiniteDoob.fibreLinkMatrix E N B x q *
          FiniteDoob.twoGenerator E N B q (rowPairAsTwo r) := by
      symm
      apply Fintype.sum_equiv (twoPairEquiv N B)
      intro q
      change _ = pairFibreMatrix E N B x (twoAsRowPair q) * _
      rw [pairFibreMatrix_eq, ← twoGenerator_rowPair]
      have hq : rowPairAsTwo (twoAsRowPair q) = q := (twoPairEquiv N B).left_inv q
      change FiniteDoob.fibreLinkMatrix E N B x q *
        FiniteDoob.twoGenerator E N B q (rowPairAsTwo r) =
        FiniteDoob.fibreLinkMatrix E N B x (rowPairAsTwo (twoAsRowPair q)) *
          FiniteDoob.twoGenerator E N B (rowPairAsTwo (twoAsRowPair q)) (rowPairAsTwo r)
      rw [hq]
    _ = ∑ z : KM.Chamber (N + 1) B,
        rowGenerator E (N + 1) B x z * pairFibreMatrix E N B z r := by
      change (FiniteDoob.fibreLinkMatrix E N B * FiniteDoob.twoGenerator E N B) x
        (rowPairAsTwo r) = _
      rw [FiniteDoob.generator_intertwining, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [pairFibreMatrix_eq]
      rfl

def assembledFibre (E : Environment) (N B : ℕ) :
    Matrix (KM.Chamber (N + 1) B) (ArrayPair N B) ℝ :=
  fun x p => fibreMatrix E (N + 1) B x (arrayAssemble p)

theorem assembledFibre_eq (E : Environment) (N B : ℕ) :
    assembledFibre E N B = pairFibreMatrix E N B * arrayLink E N B := by
  ext x p
  exact fibreMatrix_assemble E x p

theorem fibreMatrix_generator_succ (E : Environment) (N B : ℕ)
    (hgen : fibreMatrix E N B * arrayGenerator E N B =
      rowGenerator E N B * fibreMatrix E N B) :
    fibreMatrix E (N + 1) B * arrayGenerator E (N + 1) B =
      rowGenerator E (N + 1) B * fibreMatrix E (N + 1) B := by
  have hass : assembledFibre E N B * assembledGenerator E N B =
      rowGenerator E (N + 1) B * assembledFibre E N B := by
    rw [assembledFibre_eq, Matrix.mul_assoc, arrayLink_generator_intertwining E hgen,
      ← Matrix.mul_assoc, pairFibreMatrix_generator, Matrix.mul_assoc]
  ext x a
  have he := congrFun (congrFun hass x) (arrayDecompose a)
  rw [Matrix.mul_apply, Matrix.mul_apply] at he ⊢
  have hl : (∑ p : ArrayPair N B, assembledFibre E N B x p *
      assembledGenerator E N B p (arrayDecompose a)) =
      ∑ b : ArrayBox (N + 1) B, fibreMatrix E (N + 1) B x b *
        arrayGenerator E (N + 1) B b a := by
    symm
    apply Fintype.sum_equiv (arrayPairEquiv N B)
    intro b
    change fibreMatrix E (N + 1) B x b * arrayGenerator E (N + 1) B b a =
      fibreMatrix E (N + 1) B x (arrayAssemble (arrayDecompose b)) *
        arrayGenerator E (N + 1) B (arrayAssemble (arrayDecompose b))
          (arrayAssemble (arrayDecompose a))
    rw [arrayAssemble_arrayDecompose, arrayAssemble_arrayDecompose]
  rw [hl] at he
  simpa only [assembledFibre, arrayAssemble_arrayDecompose] using he

end DetStructures.Multilevel
