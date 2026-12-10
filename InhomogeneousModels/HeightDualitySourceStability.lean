module

public import InhomogeneousModels.HeightDualityBirthStability
public import InhomogeneousModels.HeightDualityDiscretePathGeometric
public import InhomogeneousModels.HeightDualityEnvironment

/-! The checked pure-birth and geometric branches of Proposition 2.43
under the exact site-and-level environment assumptions (24), (25). -/
@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section

namespace InhomogeneousModels.HeightDuality

theorem proposition243Birth (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityBirthPath.depthMeasure (environmentRates θ h) x.val,
      ∀ t : ℝ≥0, Stable (HeightDualityBirthPath.realization ω t) := by
  obtain ⟨R,hR,hu⟩ := environmentRates_uniform_upper θ h
  exact HeightDualityBirthStability.realization_stable_all_times_ae _ x R hR hu

theorem proposition243Geometric (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ h)
        (.geometric 1) zero_le_one x.val, ∀ t : ℕ, Stable (ω t) :=
  HeightDualityDiscretePath.geometric_pathMeasure_stable_all_times_ae _ 1 zero_le_one x

end InhomogeneousModels.HeightDuality
