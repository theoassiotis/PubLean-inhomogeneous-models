module

public import InhomogeneousModels.HeightDualityDiscreteWindowLaw
public import InhomogeneousModels.HeightDualitySourceStability

/-! Exact conjugacy of the discrete path laws on finite window histories. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityDiscreteWindowPath

open HeightDuality HeightDualityBirthWindow

/-- The law of an observed literal discrete array cylinder at minimal depth. -/
theorem discrete_pathMeasure_cylinder {K L D m : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray)
    (times : Fin (m+1) → ℕ) (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    ((HeightDualityDiscretePath.pathMeasure b step hs x) (cylinder times states)).toReal =
      finiteHistoryWeight (transition b step le_rfl) (observe le_rfl (x.truncate (K+L))) times states :=
  pathMeasure_observed_cylinder b step hs x le_rfl m times states htimes

/-- The actual geometric window history is the transpose of the Bernoulli
window history started from the transposed array. -/
theorem discrete_pathMeasure_height_cylinder {K L D m : ℕ} (θ : ℕ → ℕ → ℝ)
    (h : DiscreteEnvironment θ) (x : StableArray) (times : Fin (m+1) → ℕ)
    (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    (HeightDualityDiscretePath.pathMeasure
      (environmentRates (fun u n => θ n u) h.transpose.continuous) (.bernoulli 1)
      (bernoulliEnvironment_admissible _ h.transpose) (height x).val)
      (cylinder times (fun i => Window.stateTranspose K L D (states i))) =
    (HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ h) (.geometric 1)
      zero_le_one x.val) (cylinder times states) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [discrete_pathMeasure_cylinder _ _ _ _ _ _ htimes,
    discrete_pathMeasure_cylinder _ _ _ _ _ _ htimes]
  have hinit : observe le_rfl ((height x).val.truncate (K+D)) =
      Window.stateTranspose K L D (observe le_rfl (x.val.truncate (K+L))) := by
    rw [Window.stateTranspose_apply]
    exact observeStable_height x
  rw [hinit]
  exact finiteHistoryWeight_congr_equiv (Window.stateTranspose K L D) _ _
    (transition_height le_rfl le_rfl θ h) _ _ _

end InhomogeneousModels.HeightDualityDiscreteWindowPath
