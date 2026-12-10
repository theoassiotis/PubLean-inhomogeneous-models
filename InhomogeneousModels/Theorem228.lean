module

public import InhomogeneousModels.Theorem228Continuous
public import InhomogeneousModels.Theorem228Discrete

@[expose] public section

namespace InhomogeneousModels

/-- Theorem 2.28 for all three particle-dependent dynamics. -/
def Theorem228 : Prop := Theorem228Continuous ∧ Theorem228Discrete

theorem theorem228 : Theorem228 := ⟨theorem228Continuous, theorem228Discrete⟩

end InhomogeneousModels
