module

public import DetStructures.Uniformization.ProjectionConsistency
public import DetStructures.Uniformization.Admissibility

                                                                    
@[expose] public section
noncomputable section
namespace DetStructures

theorem finiteDynamics : FiniteDynamicsTarget := by
  refine ⟨storageCorrespondence, boundsIndependence, projectionConsistency, ?_⟩
  intro E N
  refine ⟨pushBlock_stochasticSemigroup E N, ?_, pushBlock_hasDerivAt_zero E N⟩
  intro a ha t _ b hb
  exact pushBlock_eq_zero_of_not_admissible E N a b ha hb t

end DetStructures
