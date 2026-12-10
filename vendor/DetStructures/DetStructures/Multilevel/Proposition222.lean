module
public import DetStructures.Multilevel.Evolution
public import DetStructures.Multilevel.SemigroupIntertwining

                                                                      
                                                                    
                                                        
@[expose] public section
noncomputable section
namespace DetStructures

/-- The single full-array link identity implies Gibbs evolution and every
row's full finite-dimensional Markov law. -/
theorem proposition222_of_array_intertwining
    (harray : ∀ (E : Environment) (N : ℕ) (t : ℝ), 0 ≤ t →
      ∀ (x : W (N+1)) (b : State (N+1)),
        HasSum (fun a => Multilevel.arrayFibre E N x a * pushBlock E (N+1) t a b)
          (gibbs E N (fun z => doobKM E (N+1) t x.val z) b)) :
    Proposition222 := by
  intro E N μ
  refine ⟨gibbs_countingProbability E N μ, ?_, ?_, ?_⟩
  · intro k
    exact chamberKM_stochasticSemigroup E (k.val+1)
  · exact Multilevel.Evolution.gibbs_evolution harray E N μ
  · exact Multilevel.Evolution.row_fdd harray E N μ

/-- Proposition 2.22: Gibbs evolution and every row's full Markov law,
with the actual array-fibre semigroup identity independently proved. -/
theorem proposition222 : Proposition222 :=
  proposition222_of_array_intertwining Multilevel.arrayFibre_pushBlock_hasSum

end DetStructures
