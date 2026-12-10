module

public import KM.Geometry
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

                                                                      
                                                                              
                                                                        
                                      
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace KM.KernelGauge

/-- A nonzero diagonal conjugation leaves a square determinant unchanged,
including its empty instance. -/
theorem det_gauge {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (g : ι → 𝕜) (hg : ∀ i, g i ≠ 0) (A : Matrix ι ι 𝕜) :
    (Matrix.of fun i j => (g i)⁻¹ * A i j * g j).det = A.det := by
  have he : (Matrix.of fun i j => (g i)⁻¹ * A i j * g j) =
      Matrix.diagonal (fun i => (g i)⁻¹) * A * Matrix.diagonal g := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  simp [hg]

/-- The positive birth rate at the wall gives a nonzero level gauge. -/
def levelGauge (R : Rates) (l : Level) : ℝ := R.birth 0 ^ (l.second - 1)

theorem levelGauge_ne_zero {R : Rates} (hR : PositiveRates R) (l : Level) :
    levelGauge R l ≠ 0 := by
  exact pow_ne_zero _ (ne_of_gt (hR.1 0 (Or.inr le_rfl)))

/-- Entrywise level gauge equivalence implies equality of every finite
correlation determinant. No injectivity restriction is needed for this
pure algebraic identity. -/
theorem kernel_determinants {S : Type*} {𝕜 : Type*} [Field 𝕜]
    (g : S → 𝕜) (hg : ∀ x, g x ≠ 0) (K L : S → S → 𝕜)
    (hKL : ∀ x y, K x y = (g x)⁻¹ * L x y * g y)
    {k : ℕ} (z : Fin k → S) :
    (Matrix.of fun i j => K (z i) (z j)).det =
      (Matrix.of fun i j => L (z i) (z j)).det := by
  simp_rw [hKL]
  exact det_gauge (fun i => g (z i)) (fun i => hg (z i)) _

end KM.KernelGauge
