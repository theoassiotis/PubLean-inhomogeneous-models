module

public import InhomogeneousModels.HeightDualityDiscreteTheorem

@[expose] public section

namespace InhomogeneousModels

/-- The three source height-duality laws with their exact environment,
initial state, particle updates, and coordinatewise height pushforward. -/
def Theorem244 : Prop :=
  (∀ θ h x, (HeightDualityBirthPath.pathMeasure (HeightDuality.environmentRates θ h) x.val).map
    HeightDuality.heightPath = HeightDualityBirthPath.pathMeasure
      (HeightDuality.environmentRates (fun u n => θ n u) h.transpose) (HeightDuality.height x).val) ∧
  (∀ θ h x, (HeightDualityDiscretePath.pathMeasure (HeightDuality.environmentRates θ h.continuous)
    (.bernoulli 1) (HeightDuality.bernoulliEnvironment_admissible θ h) x.val).map HeightDuality.heightPath =
      HeightDualityDiscretePath.pathMeasure (HeightDuality.geometricEnvironmentRates (fun u n => θ n u) h.transpose)
        (.geometric 1) zero_le_one (HeightDuality.height x).val) ∧
  (∀ θ h x, (HeightDualityDiscretePath.pathMeasure (HeightDuality.geometricEnvironmentRates θ h)
    (.geometric 1) zero_le_one x.val).map HeightDuality.heightPath = HeightDualityDiscretePath.pathMeasure
      (HeightDuality.environmentRates (fun u n => θ n u) h.transpose.continuous) (.bernoulli 1)
      (HeightDuality.bernoulliEnvironment_admissible _ h.transpose) (HeightDuality.height x).val)

theorem theorem244 : Theorem244 :=
  ⟨HeightDuality.theorem244Birth, HeightDuality.theorem244Bernoulli, HeightDuality.theorem244Geometric⟩

end InhomogeneousModels
