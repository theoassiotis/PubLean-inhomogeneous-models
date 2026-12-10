module

public import InhomogeneousModels.Theorem224Discrete
public import InhomogeneousModels.Theorem224Continuous

@[expose] public section
namespace InhomogeneousModels

                                                                                
def Theorem224 : Prop := Theorem224Discrete ∧ Theorem224Continuous

theorem theorem224 : Theorem224 := ⟨theorem224Discrete, theorem224Continuous⟩

end InhomogeneousModels
