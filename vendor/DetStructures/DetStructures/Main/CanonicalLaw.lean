module
public import DetStructures.Main.Zero
public import DetStructures.DeterminantalDensity.FiniteModel

/-! The canonical all-depth finite-model density is exactly the actual
packed push-block transition law, including the empty square. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures

/-- The canonical model law and actual dynamics agree as actual functions,
so every cutoff mass and event can use the same density. -/
theorem packed_arrayDensity_eq_pushBlock (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    DeterminantalDensity.FiniteModel.arrayDensity E t N = pushBlock E N t (packed N) := by
  cases N with
  | zero =>
    funext a
    rw [pushBlock_zero_depth E t ht]
    have he : packed 0 = a := Subsingleton.elim _ _
    simp [DeterminantalDensity.FiniteModel.arrayDensity, delta, he]
  | succ n => exact (pushBlock_packed_eq_packedGibbs E n t ht).symm

end DetStructures
