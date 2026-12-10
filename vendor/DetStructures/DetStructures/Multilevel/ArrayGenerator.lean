module
public import DetStructures.Multilevel.ArrayGenerator.Induction

/-! The actual bounded full-array Gibbs link intertwines the actual array
and chamber generators. No Gibbs evolution or array intertwining is assumed. -/
@[expose] public section
noncomputable section
namespace DetStructures.Multilevel

/-- Full-array Gibbs generator intertwining, proved by induction on depth. -/
theorem fibreMatrix_generator_intertwining (E : Environment) (N B : ℕ) :
    fibreMatrix E N B * arrayGenerator E N B =
      rowGenerator E N B * fibreMatrix E N B := by
  induction N with
  | zero => exact fibreMatrix_generator_zero E B
  | succ N ih => exact fibreMatrix_generator_succ E N B ih

end DetStructures.Multilevel
