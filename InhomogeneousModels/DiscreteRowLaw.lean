module

public import InhomogeneousModels.BernoulliCouplingNormalized
public import InhomogeneousModels.GeometricCoupling
public import InhomogeneousModels.DiscreteTopProcess
public import InhomogeneousModels.DiscreteRowCorrelations
public import InhomogeneousModels.ContinuousRowCorrelations

@[expose] public section

noncomputable section

namespace InhomogeneousModels

theorem DiscreteStep.twoLevelLink (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) : DiscreteTwoLevelLink a step := by
  cases step with
  | bernoulli α => exact BernoulliCoupling.bernoulli_discreteTwoLevelLink a α
  | geometric β => exact proposition515_geometric_hasSum a hstep.1

/-- The actual packed array row laws from Proposition 6.1, for every
admissible mixed discrete schedule. -/
theorem packedDiscrete_row_fdd (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) (h : ℕ) (C I : Contour)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) :
    DiscreteRowFDD a steps (DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps) h C n :=
  packedDiscrete_row_fdd_of_twoLevel a steps hsteps
    (fun i => (steps i).twoLevelLink a (hsteps i)) h C I hCI n

/-- The mixed-discrete branch of Theorem 2.14. -/
theorem theorem214Discrete : Theorem214Discrete :=
  theorem214Discrete_of_rowFDD packedDiscrete_row_fdd

/-- Theorem 2.14 for both discrete and continuous schedules in the source. -/
theorem theorem214 : Theorem214 :=
  ⟨theorem214Discrete, theorem214Continuous⟩

end InhomogeneousModels
