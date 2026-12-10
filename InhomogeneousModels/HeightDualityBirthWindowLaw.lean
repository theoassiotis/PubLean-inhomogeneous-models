module

public import InhomogeneousModels.HeightDualityBirthConjugacy
public import InhomogeneousModels.HeightDualityBirthWindowClock

/-! Equality of the actual bounded first-column transitions after
transposing the source rates and diagrams. -/
@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityBirthWindow

open HeightDuality

/-- The cemetery is fixed by the rectangular transpose. -/
def Window.stateTranspose (K L D : ℕ) :
    State K L D ≃ State K D L :=
  (Window.transposeEquiv : Window K L D ≃ Window K D L).optionCongr

@[simp] theorem Window.stateTranspose_apply {K L D : ℕ} (u : State K L D) :
    Window.stateTranspose K L D u = u.map Window.transpose := by
  cases u <;> rfl

private theorem generator_eq_sourceGenerator {K L D : ℕ}
    (θ : ℕ → ℕ → ℝ) (hθ : ContinuousEnvironment θ) (u v : State K L D) :
    generator (environmentRates θ hθ) u v = Window.sourceGenerator θ u v := by
  cases u <;> simp only [generator,Window.sourceGenerator,rate,Window.clockContribution,
    environmentRates_atSite]

                                                                   
                   
theorem generator_transpose {K L D : ℕ} (θ : ℕ → ℕ → ℝ) (hθ : ContinuousEnvironment θ)
    (u v : State K L D) :
    generator (environmentRates (fun x n => θ n x) hθ.transpose)
      (Window.stateTranspose K L D u) (Window.stateTranspose K L D v) =
        generator (environmentRates θ hθ) u v := by
  simp only [generator_eq_sourceGenerator, Window.stateTranspose_apply,Window.sourceGenerator_transpose]

/-- The actual height-transposed finite-window law for every elapsed
time. NormedSpace.exp commutes with the finite index reordering. -/
theorem birth_transpose {K L D : ℕ} (θ : ℕ → ℕ → ℝ) (hθ : ContinuousEnvironment θ)
    (t : ℝ) (u v : State K L D) :
    birth (environmentRates (fun x n => θ n x) hθ.transpose) t
      (Window.stateTranspose K L D u) (Window.stateTranspose K L D v) =
        birth (environmentRates θ hθ) t u v := by
  let e := Window.stateTranspose K L D
  let eA := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have hcont : Continuous eA := by
    apply continuous_matrix
    intro i j
    change Continuous (fun m : Matrix (State K D L) (State K D L) ℝ => m (e i) (e j))
    exact (continuous_id.matrix_elem (e i) (e j))
  let A : Matrix (State K D L) (State K D L) ℝ :=
    t • generatorMatrix (environmentRates (fun x n => θ n x) hθ.transpose)
  let B : Matrix (State K L D) (State K L D) ℝ :=
    t • generatorMatrix (environmentRates θ hθ)
  have hA : eA A = B := by
    ext i j
    change A (e i) (e j) = B i j
    simp only [A,B,Matrix.smul_apply,generatorMatrix]
    exact congrArg (t • ·) (generator_transpose θ hθ i j)
  have he := NormedSpace.map_exp eA hcont A
  rw [hA] at he
  exact congrArg (fun m : Matrix (State K L D) (State K L D) ℝ => m u v) he

end InhomogeneousModels.HeightDualityBirthWindow
