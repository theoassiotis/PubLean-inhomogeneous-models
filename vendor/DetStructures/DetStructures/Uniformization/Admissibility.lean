module

public import DetStructures.Uniformization.Generator
public import DetStructures.Patterns

/-! Support preservation of the literal finite push-block transition masses. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace DetStructures

theorem discreteStep_eq_zero_of_not_admissible (E : Environment) (N : ℕ)
    (a b : State N) (ha : Admissible a) (hb : ¬ Admissible b) :
    discreteStep E N a b = 0 := by
  have hab : a ≠ b := by rintro rfl; exact hb ha
  have hj (c : Fin N × Fin N) : jump a c.1 c.2 ≠ b := by
    intro heq
    exact hb (heq ▸ jump_admissible a ha c.1 c.2)
  simp [discreteStep, delta, hab, hj]

theorem pushBlock_eq_zero_of_not_admissible (E : Environment) (N : ℕ)
    (a b : State N) (ha : Admissible a) (hb : ¬ Admissible b) (t : ℝ) :
    pushBlock E N t a b = 0 :=
  poissonEvolution_invariant_support (discreteStep_eq_zero_of_not_admissible E N)
    (clockBound E N) t a b ha hb

end DetStructures
