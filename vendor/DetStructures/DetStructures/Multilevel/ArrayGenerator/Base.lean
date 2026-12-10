module
public import DetStructures.Multilevel.FiniteArray

/-! Zero-particle arrays and rows are genuine one-point zero generators. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

@[simp] theorem arrayGenerator_zero (E : Environment) (B : ℕ) :
    arrayGenerator E 0 B = 0 := by
  ext a b
  rw [arrayGenerator_apply]
  simp [clockGenerator]

@[simp] theorem rowGenerator_zero (E : Environment) (B : ℕ) :
    rowGenerator E 0 B = 0 := by
  ext x y
  have he : x = y := Subsingleton.elim _ _
  subst y
  simp [rowGenerator, FiniteIntertwining.gaugeMatrix, KM.chamberGenerator,
    KM.chamberStep, KM.scanStep, delta]

theorem fibreMatrix_generator_zero (E : Environment) (B : ℕ) :
    fibreMatrix E 0 B * arrayGenerator E 0 B =
      rowGenerator E 0 B * fibreMatrix E 0 B := by
  rw [arrayGenerator_zero, rowGenerator_zero, Matrix.mul_zero, Matrix.zero_mul]

end DetStructures.Multilevel
