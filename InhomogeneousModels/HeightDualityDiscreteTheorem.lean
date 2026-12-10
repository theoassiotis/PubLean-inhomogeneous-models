module

public import InhomogeneousModels.HeightDualityContinuousTheorem
public import InhomogeneousModels.HeightDualityDiscreteDuality
public import InhomogeneousModels.HeightDualityDiscreteWindowStability

/-! The Bernoulli stability statement and both discrete directions of
Theorem 2.44 for the actual arbitrary-start trajectory measures. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

open HeightDualityBirthWindow HeightDualityDiscreteWindowPath HeightDualityDiscreteWindowStability

/-- Bernoulli stability follows by transporting the probabilities of finite
live windows from the geometric branch, whose old caps preserve IA*. -/
theorem proposition243Bernoulli (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityDiscretePath.pathMeasure (environmentRates θ h.continuous)
      (.bernoulli 1) (bernoulliEnvironment_admissible θ h) x.val, ∀ t : ℕ, Stable (ω t) := by
  let θ' := fun u n => θ n u
  let μ := HeightDualityDiscretePath.pathMeasure (environmentRates θ h.continuous)
    (.bernoulli 1) (bernoulliEnvironment_admissible θ h) x.val
  let ν := HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ' h.transpose)
    (.geometric 1) zero_le_one (height x).val
  apply stable_paths_ae_transfer_of_square_atoms μ ν (proposition243Geometric θ' h.transpose (height x))
  intro t K M w
  have he := discrete_pathMeasure_height_cylinder θ' h.transpose (height x)
    (fun _ : Fin 1 => t) (fun _ => some w.transpose) monotone_const
  rw [height_involutive x] at he
  simp only [Window.stateTranspose_apply,Option.map_some,Window.transpose_transpose] at he
  have hc (v : Window K M M) :
      HeightDualityBirthWindow.cylinder (fun _ : Fin 1 => t) (fun _ => some v) =
        {ω : ℕ → InfiniteArray | squareObservation K M (ω t) = some v} := by
    ext ω
    change (∀ _ : Fin 1, squareObservation K M (ω t) = some v) ↔
      squareObservation K M (ω t) = some v
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [hc w,hc w.transpose] at he
  exact he

/-- The geometric-to-Bernoulli direction of Theorem 2.44. -/
theorem theorem244Geometric (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ) (x : StableArray) :
    (HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ h)
        (.geometric 1) zero_le_one x.val).map heightPath =
      HeightDualityDiscretePath.pathMeasure (environmentRates (fun u n => θ n u) h.transpose.continuous)
        (.bernoulli 1) (bernoulliEnvironment_admissible _ h.transpose) (height x).val := by
  let μ := HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ h)
    (.geometric 1) zero_le_one x.val
  let ν := HeightDualityDiscretePath.pathMeasure (environmentRates (fun u n => θ n u) h.transpose.continuous)
    (.bernoulli 1) (bernoulliEnvironment_admissible _ h.transpose) (height x).val
  have hμ (t : ℕ) : ∀ᵐ ω ∂μ, Stable (ω t) :=
    (proposition243Geometric θ h x).mono (fun ω hω => hω t)
  have hν (t : ℕ) : ∀ᵐ ω ∂ν, Stable (ω t) :=
    (proposition243Bernoulli _ h.transpose (height x)).mono (fun ω hω => hω t)
  apply pathMeasure_eq_of_live_square_cylinders (μ.map heightPath) ν
    (fun t => map_heightPath_stable_ae μ t (hμ t)) hν
  intro K R m times w htimes
  let states : Fin (m+1) → State K R R := fun j => some (w j).transpose
  have he (j : Fin (m+1)) : Window.stateTranspose K R R (states j) = some (w j) := by
    simp [states]
  calc
    _ = μ (cylinder times states) := by
      simpa only [he] using map_heightPath_apply_cylinder μ hμ times states
    _ = _ := by
      simpa only [he] using (discrete_pathMeasure_height_cylinder θ h x times states htimes).symm

/-- The Bernoulli-to-geometric direction follows from the same checked
one-step correspondence and the measurable source involution. -/
theorem theorem244Bernoulli (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ) (x : StableArray) :
    (HeightDualityDiscretePath.pathMeasure (environmentRates θ h.continuous)
        (.bernoulli 1) (bernoulliEnvironment_admissible θ h) x.val).map heightPath =
      HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates (fun u n => θ n u) h.transpose)
        (.geometric 1) zero_le_one (height x).val := by
  have he := theorem244Geometric (fun u n => θ n u) h.transpose (height x)
  rw [height_involutive x] at he
  rw [← he, Measure.map_map measurable_heightPath measurable_heightPath,
    show heightPath ∘ heightPath = @id (ℕ → InfiniteArray) from funext heightPath_involutive,
    Measure.map_id]

end InhomogeneousModels.HeightDuality
