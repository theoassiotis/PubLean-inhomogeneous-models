module
public import DetStructures.KarlinMcGregor.CauchyBinet
public import DetStructures.Uniformization
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The finite biorthogonal-ensemble generating determinant, proved from
ordered Cauchy--Binet. This is a single-level finite algebraic core, not the
increasing-particle multilevel Eynard--Mehta theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

abbrev Configuration (n M : ℕ) := KM.FiniteCauchyBinet.Increasing n M

/-- Actual ordered biorthogonal-ensemble weight. -/
def weight {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (x : Configuration n M) : ℝ :=
  (A.submatrix id x.val).det * (B.submatrix x.val id).det

/-- Actual finite correlation kernel of the biorthogonal ensemble. -/
def kernel {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) : Matrix (Fin M) (Fin M) ℝ := B * A

theorem weight_sum {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) : (∑ x, weight A B x) = (A * B).det := by
  exact (KM.FiniteCauchyBinet.determinant_comp A B).symm

theorem weight_countingProbability {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (hAB : A * B = 1)
    (hnonneg : ∀ x, 0 ≤ weight A B x) : CountingProbability (weight A B) := by
  refine ⟨hnonneg, (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype, weight_sum, hAB, Matrix.det_one]

/-- Exact multiplicative perturbation of the finite partition function. -/
theorem weighted_partition {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (f : Fin M → ℝ) :
    (∑ x : Configuration n M, weight A B x * ∏ i, (1 + f (x.val i))) =
      (A * (Matrix.diagonal (fun y => 1 + f y) * B)).det := by
  have h := KM.FiniteCauchyBinet.determinant_comp A
    (Matrix.diagonal (fun y => 1 + f y) * B)
  change (A * (Matrix.diagonal (fun y => 1 + f y) * B)).det = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  have hd : ((Matrix.diagonal (fun y => 1 + f y) * B).submatrix x.val id).det =
      (∏ i, (1 + f (x.val i))) * (B.submatrix x.val id).det := by
    have hm : (Matrix.diagonal (fun y => 1 + f y) * B).submatrix x.val id =
        Matrix.of (fun i j => (1 + f (x.val i)) * (B.submatrix x.val id) i j) := by
      ext i j
      simp
    rw [hm]
    exact Matrix.det_mul_column _ _
  change weight A B x * ∏ i, (1 + f (x.val i)) =
    (A.submatrix id x.val).det * ((Matrix.diagonal (fun y => 1 + f y) * B).submatrix x.val id).det
  rw [hd]
  unfold weight
  ring

/-- The finite Fredholm generating determinant. The pairing condition is a
matrix identity; the determinantal generating conclusion is proved from it. -/
theorem generating_determinant {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (hAB : A * B = 1) (f : Fin M → ℝ) :
    (∑ x : Configuration n M, weight A B x * ∏ i, (1 + f (x.val i))) =
      (1 + Matrix.diagonal f * kernel A B).det := by
  rw [weighted_partition]
  have hd : Matrix.diagonal (fun y => 1 + f y) = 1 + Matrix.diagonal f := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hAB,
    Matrix.det_one_add_mul_comm A (Matrix.diagonal f * B)]
  simp only [kernel, Matrix.mul_assoc]

end DetStructures.EynardMehta
