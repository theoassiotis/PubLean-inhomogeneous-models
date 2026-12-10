module

public import InhomogeneousModels.GraphDualitySourceMass
public import InhomogeneousModels.GraphDualityFactorization
public import InhomogeneousModels.GraphDualityDominatedRecovery

                                                                          
                                                         
@[expose] public section

open Set
noncomputable section

namespace InhomogeneousModels

open GraphDuality

private theorem graph_symbolFamily_extreme {a : Rates} (ha : 1 ≤ a.lower)
    (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C) :
    symbolFamily a C ω.symbol ∈ (coherentSet a).extremePoints ℝ := by
  apply extreme_of_torus_extreme a ha (symbolFamily a C ω.symbol)
    (ω.symbolFamily_coherent hR hβR hC) (torusFamily_extreme a ha ω hR hβR hC)
  exact rowFamily_eq_symbolFamily_of_domination hR hC (ω.differentiableOn_symbol hR hβR)

/-- The corrected graph measures are extremal on any allowed scalar
contour. The inversion proof may enlarge its holomorphic half-plane
while leaving the user's contour and the row weights fixed. -/
theorem theorem237_on_contour (a : Rates) (ha : 1 ≤ a.lower) (ω : GraphParameters a)
    {R : ℝ} {C : Contour} (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C) :
    correctedMass a C ω.symbol ∈ (coherentSet a).extremePoints ℝ := by
  obtain ⟨S,hS,hβS⟩ := ω.exists_halfPlane
  let T := max R S
  have hT : a.spread < T := hS.trans_le (le_max_right _ _)
  have hβT : ω.beta 0 * T < 1 := by
    dsimp only [T]
    rcases le_total R S with h | h
    · simpa only [max_eq_right h] using hβS
    · simpa only [max_eq_left h] using hβR
  rw [correctedMass_eq_symbolFamily]
  exact graph_symbolFamily_extreme ha ω hT hβT (hC.mono (le_max_left _ _))

/-- Theorem 2.37. The source family is exactly the corrected (22) and is an
extreme point of the set of coherent counting probabilities. -/
theorem theorem237 : Theorem237 := by
  intro a ha ω
  obtain ⟨R,C,hR,hβR,hC,_⟩ := ω.exists_coherent_symbolFamily
  exact ⟨⟨R,C,a.spread_nonneg.trans_lt hR,hβR,hC⟩,
    fun _ _ _ hβ hcontour => theorem237_on_contour a ha ω hβ hcontour⟩

end InhomogeneousModels
