module

public import InhomogeneousModels.DiscreteArrayNormalization
public import InhomogeneousModels.DiscreteRows

@[expose] public section

noncomputable section

namespace InhomogeneousModels

/-- Conditional mass of the upper row, given both states of the lower row.
The Bernoulli update uses the new lower row for both neighbours. The geometric
update uses the old lower row for blocking and the new lower row for pushing. -/
def discreteUpperMass (a : Rates) (step : DiscreteStep) {n : ℕ}
    (x x' : W n) (y y' : W (n + 1)) : ℝ :=
  match step with
  | .bernoulli α => bernoulliRowMass a α y.val x'.val y'.val
  | .geometric β => geometricRowMass a β y.val x.val x'.val y'.val

/-- The one-step harmonic transform of the independent killed row. -/
def discreteRowKernel (a : Rates) (step : DiscreteStep) {n : ℕ}
    (x y : W n) : ℝ :=
  rowH a n y / rowH a n x * KilledDiscrete.killedMass a step x.val y.val

theorem discreteRowKernel_nonneg (a : Rates) (step : DiscreteStep)
    (hs : step.admissible a) {n : ℕ} (x y : W n) : 0 ≤ discreteRowKernel a step x y :=
  mul_nonneg (div_nonneg (rowH_pos a y).le (rowH_pos a x).le)
    (KilledDiscrete.killedMass_nonneg a step hs x.val y.val)

/-- The upper Gibbs intertwining of the paper's adjacent-row couplings.
It is the precise one-step input for the array induction in Proposition 6.1. -/
def DiscreteTwoLevelLink (a : Rates) (step : DiscreteStep) : Prop :=
  ∀ (n : ℕ) (y y' : W (n + 1)) (x' : W n),
    HasSum (fun x : W n => rowLink a y x * discreteRowKernel a step x x' *
      discreteUpperMass a step x x' y y')
      (discreteRowKernel a step y y' * rowLink a y' x')

theorem discreteRowKernel_eq_rowTransition {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (step : DiscreteStep)
    (hs : step.admissible a) (hgeom : ∀ β, step = .geometric β → β * R ≤ 1)
    {n : ℕ} (x y : W n) :
    (discreteRowKernel a step x y : ℂ) = rowTransition a C step.symbol x y := by
  rw [rowTransition_eq_rowHKernel,rowHKernel, KilledDiscrete.rowMinor_step hR hC step hs hgeom]
  push_cast [discreteRowKernel]
  rfl

end InhomogeneousModels
