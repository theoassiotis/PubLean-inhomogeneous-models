module

public import InhomogeneousModels.HeightDualityBirthWindowLaw
public import InhomogeneousModels.HeightDualityMeasurable

/-! Chronological window weights and their coordinatewise pushforward by
height transposition. These statements apply to both time conventions. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityBirthWindow

open HeightDuality

/-- A finite window cylinder, including explicit cemetery observations. -/
def cylinder {τ : Type*} {K L D m : ℕ} (times : Fin (m+1) → τ)
    (states : Fin (m+1) → State K L D) : Set (τ → InfiniteArray) :=
  {ω | ∀ i, observe le_rfl ((ω (times i)).truncate (K+L)) = states i}

theorem measurableSet_cylinder {τ : Type*} {K L D m : ℕ} (times : Fin (m+1) → τ)
    (states : Fin (m+1) → State K L D) : MeasurableSet (cylinder times states) := by
  have he : cylinder times states = ⋂ i : Fin (m+1),
      {ω | observe le_rfl ((ω (times i)).truncate (K+L)) = states i} := by
    ext ω
    simp only [cylinder,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_of_countable (observe le_rfl)).comp
      ((measurable_truncateArray (K+L)).comp (measurable_pi_apply (times i)))) measurable_const

/-- Path transposition carries a cylinder to the transpose of its windows
on every trajectory with stable arrays at the queried times. -/
theorem map_heightPath_apply_cylinder {τ : Type*} {K L D m : ℕ}
    (μ : Measure (τ → InfiniteArray)) (hμ : ∀ t, ∀ᵐ ω ∂μ, Stable (ω t))
    (times : Fin (m+1) → τ) (states : Fin (m+1) → State K L D) :
    (μ.map heightPath) (cylinder times (fun i => Window.stateTranspose K L D (states i))) =
      μ (cylinder times states) := by
  rw [Measure.map_apply measurable_heightPath (measurableSet_cylinder _ _)]
  apply measure_congr
  have hs : ∀ᵐ ω ∂μ, ∀ i, Stable (ω (times i)) := ae_all_iff.mpr (fun i => hμ (times i))
  filter_upwards [hs] with ω hω
  apply propext
  change (∀ i, observe le_rfl ((heightOnArray (ω (times i))).truncate (K+D)) =
      Window.stateTranspose K L D (states i)) ↔
    (∀ i, observe le_rfl ((ω (times i)).truncate (K+L)) = states i)
  have hh (i : Fin (m+1)) :
      observe le_rfl ((heightOnArray (ω (times i))).truncate (K+D)) =
        Window.stateTranspose K L D (observe le_rfl ((ω (times i)).truncate (K+L))) := by
    let x : StableArray := ⟨ω (times i),hω i⟩
    rw [heightOnArray_of_stable x, Window.stateTranspose_apply]
    exact observeStable_height x
  simp_rw [hh, (Window.stateTranspose K L D).injective.eq_iff]

/-- Finite-history products commute with any checked transition conjugacy. -/
theorem finiteHistoryWeight_congr_equiv {τ S T R : Type*} [Zero τ] [CommMonoid R]
    (e : S ≃ T) (P : τ → τ → S → S → R) (Q : τ → τ → T → T → R)
    (h : ∀ s t x y, Q s t (e x) (e y) = P s t x y)
    (x : S) {m : ℕ} (times : Fin (m+1) → τ) (states : Fin (m+1) → S) :
    finiteHistoryWeight Q (e x) times (fun i => e (states i)) =
      finiteHistoryWeight P x times states := by simp only [finiteHistoryWeight,h]

end InhomogeneousModels.HeightDualityBirthWindow
