module

public import InhomogeneousModels.BlockToeplitzPolynomialCoefficients

/-! The monic polynomial construction in Proposition13.15. The finite
coefficient system is solved in the exact dual basis of (137). -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

theorem matrixContinuous_evaluate {ι κ : Type*} (C : Contour)
    (S : Matrix ι κ (Polynomial ℂ)) : MatrixContinuous C (evaluate S) :=
  fun i j => (S i j).continuous.continuousOn

theorem matrixIntegral_add {ι κ : Type*} (C : Contour) (F G : ℂ → Matrix ι κ ℂ)
    (hF : MatrixContinuous C F) (hG : MatrixContinuous C G) :
    matrixIntegral C (fun z => F z+G z)=matrixIntegral C F+matrixIntegral C G := by
  ext i j
  exact C.integral_add (hF i j) (hG i j)

theorem evaluate_add {ι κ : Type*} (S T : Matrix ι κ (Polynomial ℂ)) (z : ℂ) :
    evaluate (S+T) z=evaluate S z+evaluate T z := by
  ext i j
  exact Polynomial.eval_add

/-- The leading term z^N I_d as an actual matrix polynomial. -/
def leadingPolynomial (d N : ℕ) : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  Matrix.of (fun i j => if i=j then Polynomial.X^N else 0)

/-- The inhomogeneous term in the finite13.15 coefficient system. -/
def leadingMoment {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) : Matrix (Fin d) (Fin (d*N)) ℂ :=
  matrixIntegral C (fun z => evaluate (leadingPolynomial d N) z*matrixWeight a f N M m z*rightBasis a M N z)

/-- The canonical solution of the source coefficient equations. -/
def monicPolynomial {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  leadingPolynomial d N+leftCombination a N (-leadingMoment a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹)

/-- Entrywise form of z^N I+lower terms, including its exact normalization. -/
def MonicDegree {d : ℕ} (N : ℕ) (P : Matrix (Fin d) (Fin d) (Polynomial ℂ)) : Prop :=
  (∀ i j,(P i j).degree≤(N : WithBot ℕ)) ∧
  ∀ i j,(P i j).coeff N=if i=j then 1 else 0

theorem monicPolynomial_monic {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) :
    MonicDegree N (monicPolynomial a C f N M m) := by
  constructor
  · intro i j
    apply (Polynomial.degree_add_le _ _).trans
    apply max_le
    · by_cases h : i=j <;> simp [leadingPolynomial,h]
    · exact (leftCombination_degree a N _ i j).le
  · intro i j
    rw [monicPolynomial,Matrix.add_apply,Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_degree_lt (leftCombination_degree a N _ i j),add_zero]
    by_cases h : i=j <;> simp [leadingPolynomial,h]

/-- The exact finite orthogonality pairing vanishes for the constructed
monic polynomial. This is the solved coefficient system of13.15. -/
theorem monicPolynomial_dual_orthogonality {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    matrixIntegral C (fun z => evaluate (monicPolynomial a C f N M m) z*matrixWeight a f N M m z*
      rightBasis a M N z)=0 := by
  let A := -leadingMoment a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹
  let S := leadingPolynomial d N
  let T := leftCombination a N A
  let F : ℂ → Matrix (Fin d) (Fin (d*N)) ℂ := fun z => evaluate S z*matrixWeight a f N M m z*rightBasis a M N z
  let H : ℂ → Matrix (Fin d) (Fin (d*N)) ℂ := fun z => evaluate T z*matrixWeight a f N M m z*rightBasis a M N z
  have hF : MatrixContinuous C F := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C S) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  have hH : MatrixContinuous C H := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C T) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  have he : (fun z => evaluate (monicPolynomial a C f N M m) z*matrixWeight a f N M m z*rightBasis a M N z)=
      (fun z => F z+H z) := by
    funext z
    simp only [monicPolynomial,evaluate_add,Matrix.add_mul,F,H,S,T,A]
  rw [he,matrixIntegral_add C F H hF hH]
  change leadingMoment a C f N M m+matrixIntegral C (fun z => evaluate (leftCombination a N A) z*
    matrixWeight a f N M m z*rightBasis a M N z)=0
  rw [coefficient_pairing hC N M m hf]
  change leadingMoment a C f N M m+(-leadingMoment a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹)*
    BlockToeplitzBridge.gram a C f N M m=0
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hG)]
  exact add_neg_cancel _

/-- Orthogonality of the constructed monic polynomial against every
matrix polynomial of degree<N, hence against the source monomials z^k I. -/
theorem monicPolynomial_orthogonality {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) :
    matrixIntegral C (fun z => evaluate (monicPolynomial a C f N M m) z*matrixWeight a f N M m z*
      (evaluate S z).transpose)=0 := by
  obtain ⟨B,hB⟩ := exists_right_matrix a M N S hS
  let F : ℂ → Matrix (Fin d) (Fin (d*N)) ℂ := fun z =>
    evaluate (monicPolynomial a C f N M m) z*matrixWeight a f N M m z*rightBasis a M N z
  have hF : MatrixContinuous C F := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C _) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  simp_rw [hB]
  have he : (fun z => evaluate (monicPolynomial a C f N M m) z*matrixWeight a f N M m z*
      (rightBasis a M N z*B))=(fun z => F z*B) := by funext z; simp only [F,Matrix.mul_assoc]
  rw [he,matrixIntegral_mul_const C F B hF,monicPolynomial_dual_orthogonality hC N M m hf hG,Matrix.zero_mul]

end InhomogeneousModels.BlockToeplitzPolynomial
