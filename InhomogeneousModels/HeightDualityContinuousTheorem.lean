module

public import InhomogeneousModels.HeightDualityBirthDuality
public import InhomogeneousModels.HeightDualityWindowLift

/-! Equality of the actual arbitrary-start pure-birth path laws in
Theorem 2.44. First compare finite windows, then recover the path law. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

open HeightDualityBirthWindow

theorem map_heightPath_stable_ae {τ : Type*} (μ : Measure (τ → InfiniteArray))
    (t : τ) (ht : ∀ᵐ ω ∂μ, Stable (ω t)) : ∀ᵐ ω ∂(μ.map heightPath), Stable (ω t) := by
  apply (ae_map_iff measurable_heightPath.aemeasurable
    ((measurable_pi_apply t) measurableSet_stable)).mpr
  filter_upwards [ht] with ω hω
  let x : StableArray := ⟨ω t,hω⟩
  change Stable (heightOnArray (ω t))
  rw [heightOnArray_of_stable x]
  exact (height x).property

/-- The pure-birth part of Theorem 2.44 for the actual inhomogeneous
array process started from any stable deterministic array. -/
theorem theorem244Birth (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ) (x : StableArray) :
    (HeightDualityBirthPath.pathMeasure (environmentRates θ h) x.val).map heightPath =
      HeightDualityBirthPath.pathMeasure (environmentRates (fun u n => θ n u) h.transpose)
        (height x).val := by
  let μ := HeightDualityBirthPath.pathMeasure (environmentRates θ h) x.val
  let ν := HeightDualityBirthPath.pathMeasure (environmentRates (fun u n => θ n u) h.transpose)
    (height x).val
  have hμ (t) : ∀ᵐ ω ∂μ, Stable (ω t) := birth_pathMeasure_stable_ae θ h x t
  have hν (t) : ∀ᵐ ω ∂ν, Stable (ω t) := birth_pathMeasure_stable_ae _ h.transpose (height x) t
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
      simpa only [he] using (birth_pathMeasure_height_cylinder θ h x times states htimes).symm

end InhomogeneousModels.HeightDuality
