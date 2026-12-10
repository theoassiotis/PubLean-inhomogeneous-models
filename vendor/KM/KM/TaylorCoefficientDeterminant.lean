module

public import KM.SpectralCoefficients
public import Mathlib.LinearAlgebra.Matrix.Block

                                                                          
                                                                  
                                                                         

                                                        
                                                                            
                                                                              
  
@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace KM.TaylorCoefficientDeterminant
open SpectralCoefficients

/-- The actual finite Taylor-convolution matrix in ascending degree order. -/
def expCoefficientMatrix (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j l => if l.val ≤ j.val then t ^ (j.val - l.val) /
    ((j.val - l.val).factorial : ℝ) else 0

theorem expCoefficientMatrix_lower (t : ℝ) (N : ℕ) :
    (expCoefficientMatrix t N).IsLowerTriangular := by
  intro j l h
  simp only [OrderDual.toDual_lt_toDual] at h
  simp [expCoefficientMatrix, show ¬ l.val ≤ j.val by exact Nat.not_le_of_lt h]

theorem expCoefficientMatrix_det (t : ℝ) (N : ℕ) :
    (expCoefficientMatrix t N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (expCoefficientMatrix_lower t N)]
  simp [expCoefficientMatrix]

/-- Literal matrix factorization of the finite Taylor convolution. -/
theorem dualCoeff_matrix_factorization (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) {N : ℕ} (ν : Fin N → ℕ) :
    (Matrix.of fun j i : Fin N => dualCoeff E dual t j.val (ν i)) =
      expCoefficientMatrix t N * (Matrix.of fun l i : Fin N => (Q E.rates dual (ν i)).coeff l.val) := by
  ext j i
  rw [Matrix.mul_apply]
  change (∑ l ∈ Finset.range (j.val + 1),
    t ^ (j.val - l) / ((j.val - l).factorial : ℝ) * (Q E.rates dual (ν i)).coeff l) = _
  simp only [expCoefficientMatrix, ite_mul, zero_mul]
  change _ = ∑ l : Fin N, (fun l : ℕ => if l ≤ j.val then
    t ^ (j.val - l) / ((j.val - l).factorial : ℝ) * (Q E.rates dual (ν i)).coeff l
    else 0) l.val
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l ≤ j.val then
    t ^ (j.val - l) / ((j.val - l).factorial : ℝ) * (Q E.rates dual (ν i)).coeff l
    else 0) N]
  calc
    _ = ∑ l ∈ Finset.range (j.val + 1), if l ≤ j.val then
        t ^ (j.val - l) / ((j.val - l).factorial : ℝ) * (Q E.rates dual (ν i)).coeff l
        else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp [Nat.le_of_lt_succ (Finset.mem_range.mp hl)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt))
      intro l hl hl'
      simp only [Finset.mem_range, not_lt] at hl'
      simp [show ¬ l ≤ j.val by omega]

/-- Exact determinant identity, including the empty determinant and every real
time. The right side has particle indices as rows, so the transpose is explicit. -/
theorem det_dualCoeff_eq_coefficientDet (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) {N : ℕ} (ν : Fin N → ℕ) :
    (Matrix.of fun j i : Fin N => dualCoeff E dual t j.val (ν i)).det =
      (Matrix.of fun i j : Fin N => (Q E.rates dual (ν i)).coeff j.val).det := by
  rw [dualCoeff_matrix_factorization, Matrix.det_mul, expCoefficientMatrix_det, one_mul]
  exact Matrix.det_transpose _

#print axioms expCoefficientMatrix_det
#print axioms dualCoeff_matrix_factorization
#print axioms det_dualCoeff_eq_coefficientDet

end KM.TaylorCoefficientDeterminant
