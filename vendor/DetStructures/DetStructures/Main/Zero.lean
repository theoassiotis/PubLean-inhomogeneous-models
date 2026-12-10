module
public import DetStructures.PackedDeterminantalLaw

/-! The zero-depth endpoint for canonical finite-array density transport. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures

/-- The empty square has its unique unit transition mass. -/
theorem pushBlock_zero_depth (E : Environment) (t : ℝ) (ht : 0 ≤ t) (a b : State 0) :
    pushBlock E 0 t a b = 1 := by
  have hs := (pushBlock_countingProbability E 0 t ht a).2.2
  rw [tsum_eq_single b (fun c hc => False.elim (hc (Subsingleton.elim c b)))] at hs
  exact hs

end DetStructures
