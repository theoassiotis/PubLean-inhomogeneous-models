module

public import InhomogeneousModels.BlockToeplitzPolynomialUniqueness

/-! The source coefficient system in Proposition13.15, solved with the
actual Gram matrix. This is finite linear algebra, not an RHP assumption. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- The actual polynomial corresponding to a left-stack coefficient matrix. -/
def leftCombination {d : ℕ} [NeZero d] {ι : Type*} (a : Rates) (N : ℕ)
    (A : Matrix ι (Fin (d*N)) ℂ) : Matrix ι (Fin d) (Polynomial ℂ) :=
  Matrix.of (fun i j => ∑ κ, A i κ • leftPolynomialBasis a N κ j)

theorem evaluate_leftCombination {d : ℕ} [NeZero d] {ι : Type*} (a : Rates) (N : ℕ)
    (A : Matrix ι (Fin (d*N)) ℂ) (z : ℂ) :
    evaluate (leftCombination a N A) z=A*leftBasis (d := d) a N z := by
  ext i j
  change (∑ κ, A i κ • leftPolynomialBasis a N κ j).eval z=∑ κ,A i κ*leftBasis (d := d) a N z κ j
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Polynomial.eval_smul,smul_eq_mul]
  congr 1
  exact congrArg (fun B : Matrix (Fin (d*N)) (Fin d) ℂ => B κ j) (evaluate_leftPolynomialBasis a N z)

theorem leftCombination_degree {d : ℕ} [NeZero d] {ι : Type*} (a : Rates) (N : ℕ)
    (A : Matrix ι (Fin (d*N)) ℂ) (i : ι) (j : Fin d) :
    (leftCombination a N A i j).degree<(N : WithBot ℕ) := by
  rw [← Polynomial.mem_degreeLT]
  change (∑ κ,A i κ • leftPolynomialBasis a N κ j)∈Polynomial.degreeLT ℂ N
  apply Submodule.sum_mem
  intro κ _
  apply Submodule.smul_mem
  exact Polynomial.mem_degreeLT.mpr (leftPolynomialBasis_degree a N κ j)

/-- The finite coefficient problem in13.15 has a unique solution; the right
basis change to monomials is unnecessary for solving this equivalent system. -/
theorem existsUnique_coefficient_solution {n : ℕ} {ι : Type*}
    (G : Matrix (Fin n) (Fin n) ℂ) (H : Matrix ι (Fin n) ℂ) (hG : G.det≠0) :
    ∃! A : Matrix ι (Fin n) ℂ,H+A*G=0 := by
  have uG : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  refine ⟨-H*G⁻¹,?_,?_⟩
  · change H+(-H*G⁻¹)*G=0
    rw [Matrix.nonsing_inv_mul_cancel_right G (-H) uG]
    exact add_neg_cancel H
  · intro A hA
    have he : A*G=-H := by exact eq_neg_of_add_eq_zero_right hA
    calc
      A=A*G*G⁻¹ := (Matrix.mul_nonsing_inv_cancel_right G A uG).symm
      _ = -H*G⁻¹ := by rw [he]

/-- Every coefficient choice gives exactly A G in the source polynomial
orthogonality pairing. This is the actual contour version of the13.15 system. -/
theorem coefficient_pairing {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    {ι : Type*} (A : Matrix ι (Fin (d*N)) ℂ) :
    matrixIntegral C (fun z => evaluate (leftCombination a N A) z*matrixWeight a f N M m z*
      rightBasis (d := d) a M N z)=A*BlockToeplitzBridge.gram a C f N M m := by
  simp_rw [evaluate_leftCombination]
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun z => leftBasis (d := d) a N z*matrixWeight a f N M m z*rightBasis (d := d) a M N z
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  change matrixIntegral C (fun z => A*leftBasis (d := d) a N z*matrixWeight a f N M m z*rightBasis (d := d) a M N z)=_
  have he : (fun z => A*leftBasis (d := d) a N z*matrixWeight a f N M m z*rightBasis (d := d) a M N z)=
      (fun z => A*F z) := by funext z; simp only [F,Matrix.mul_assoc]
  rw [he,matrixIntegral_const_mul C A F hF,gram_eq_pairing hC f N M m]

end InhomogeneousModels.BlockToeplitzPolynomial
