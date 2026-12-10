module

public import DetStructures.Gibbs.Stack
public import DetStructures.Gibbs.Density

/-! Every admissible square state comes from a unique chamber tower. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DetStructures

def towerOfAdmissible : (n : ℕ) → (a : State n) → Admissible a → ChamberTower n
  | 0, _, _ => PUnit.unit
  | n + 1, a, ha =>
    (towerOfAdmissible n (project n a) (project_admissible n.le_succ a ha),
      ⟨top a, admissible_top_strictMono a ha⟩)

theorem towerState_towerOfAdmissible (n : ℕ) (a : State n) (ha : Admissible a) :
    towerState n (towerOfAdmissible n a ha) = a := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [towerOfAdmissible, towerState]
    rw [ih]
    exact stack_project_top a ha

end DetStructures
