module

public import InhomogeneousModels.HeightDualityWindowCylinders
public import InhomogeneousModels.HeightDualityBirthWindowHistories
public import InhomogeneousModels.HeightDualitySourceStability

/-! Theorem 2.44, pure-birth window law from every stable start. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityBirthWindow

open HeightDuality

theorem birth_pathMeasure_stable_ae (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ)
    (x : StableArray) (t : ℝ≥0) :
    ∀ᵐ ω ∂HeightDualityBirthPath.pathMeasure (environmentRates θ h) x.val, Stable (ω t) := by
  rw [HeightDualityBirthPath.pathMeasure_eq_map_realization]
  apply (ae_map_iff HeightDualityBirthPath.measurable_realization.aemeasurable
    ((measurable_pi_apply t) measurableSet_stable)).mpr
  exact (proposition243Birth θ h x).mono (fun ω hω => hω t)

theorem birth_pathMeasure_cylinder {K L D m : ℕ} (b : ℕ → Rates) (x : InfiniteArray)
    (times : Fin (m+1) → ℝ≥0) (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    ((HeightDualityBirthPath.pathMeasure b x) (cylinder times states)).toReal =
      finiteHistoryWeight (transition b) (observe le_rfl (x.truncate (K+L))) times states := by
  rw [HeightDualityBirthPath.pathMeasure_eq_map_realization,
    Measure.map_apply HeightDualityBirthPath.measurable_realization (measurableSet_cylinder _ _)]
  exact realization_observe_cylinder le_rfl b x m times states htimes

/-- The actual pure-birth path laws agree under height transposition on
all bounded first-column tests, including repeated times and overflow. -/
theorem birth_pathMeasure_height_cylinder {K L D m : ℕ} (θ : ℕ → ℕ → ℝ)
    (h : ContinuousEnvironment θ) (x : StableArray) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    (HeightDualityBirthPath.pathMeasure (environmentRates (fun u n => θ n u) h.transpose) (height x).val)
      (cylinder times (fun i => Window.stateTranspose K L D (states i))) =
    (HeightDualityBirthPath.pathMeasure (environmentRates θ h) x.val) (cylinder times states) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [birth_pathMeasure_cylinder _ _ _ _ htimes, birth_pathMeasure_cylinder _ _ _ _ htimes]
  have hinit : observe le_rfl ((height x).val.truncate (K+D)) =
      Window.stateTranspose K L D (observe le_rfl (x.val.truncate (K+L))) := by
    rw [Window.stateTranspose_apply]
    exact observeStable_height x
  rw [hinit]
  exact finiteHistoryWeight_congr_equiv (Window.stateTranspose K L D) _ _
    (fun s t u v => birth_transpose θ h ((t-s : ℝ≥0) : ℝ) u v) _ _ _

end InhomogeneousModels.HeightDualityBirthWindow
