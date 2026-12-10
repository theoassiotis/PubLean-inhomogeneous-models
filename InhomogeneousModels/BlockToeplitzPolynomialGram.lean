module

public import InhomogeneousModels.BlockToeplitzPolynomialDefinitions

/-! Equation (137) and the Gram contraction in Proposition13.13, with the
exact source left/dual polynomial stacks and plain transpose (not conjugate
transpose). Riemann–Hilbert existence is not an input to these finite identities. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- The two Kronecker stacks select exactly the source residue coordinates. -/
theorem basisProduct_apply {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ)
    (W : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (κ μ : Fin (d*N)) :
    ((leftBasis a N z*W*rightBasis a M N z : Matrix (Fin (d*N)) (Fin (d*N)) ℂ)) κ μ=
      p a (coordinate κ).1 z*W (coordinate κ).2 (coordinate μ).2*dual a M N (coordinate μ).1 z := by
  simp [Matrix.mul_apply,leftBasis,rightBasis,dualBasis]

/-- Definition13.3 and the exact dual polynomial give (137), entrywise.
The target rate is a_(M+μ.block), without an extra shift. -/
theorem gram_eq_pairing {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) :
    matrixIntegral C (fun z => leftBasis a N z*matrixWeight a f N M m z*rightBasis a M N z)=
      BlockToeplitzBridge.gram a C f N M m := by
  ext κ μ
  have hκ := coordinate_encode κ
  have hμ := coordinate_encode μ
  have ht : d*M+μ.val=(M+(coordinate μ).1)*d+(coordinate μ).2.val := by
    rw [← hμ]
    ring
  change C.integral (fun z => ((leftBasis a N z*matrixWeight a f N M m z*rightBasis a M N z : Matrix (Fin (d*N)) (Fin (d*N)) ℂ)) κ μ)=
    BlockToeplitz.flat a C (BlockToeplitzBridge.symbolPrefix f (m+1)) κ.val (d*M+μ.val)
  rw [← hκ,ht,BlockToeplitz.flat_apply_blockIndices]
  simp only [basisProduct_apply]
  have he : EqOn
      (fun z => p a (coordinate κ).1 z *
        matrixWeight a f N M m z (coordinate κ).2 (coordinate μ).2 *dual a M N (coordinate μ).1 z)
      (fun z => -(a.atSite (M+(coordinate μ).1) : ℂ)⁻¹ *
        (p a (coordinate κ).1 z/p a (M+(coordinate μ).1+1) z *
          BlockToeplitzBridge.symbolPrefix f (m+1) z (coordinate κ).2 (coordinate μ).2)) C.trace := by
    intro z hz
    dsimp only
    rw [dual_eq_ratio hC M N (coordinate μ).1 (coordinate_block_lt μ) hz]
    change p a (coordinate κ).1 z *
      (BlockToeplitzBridge.symbolPrefix f (m+1) z (coordinate κ).2 (coordinate μ).2/p a (M+N) z) *
      (-(a.atSite (M+(coordinate μ).1) : ℂ)⁻¹ * (p a (M+N) z/p a (M+(coordinate μ).1+1) z))=_
    field_simp [p_ne_zero_on_trace hC (M+N) hz,p_ne_zero_on_trace hC (M+(coordinate μ).1+1) hz]
  rw [C.integral_congr he,C.integral_const_mul]
  rfl

/-- The actual integrand in the Gram pairing is continuous on the contour. -/
theorem matrixContinuous_basisProduct {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) :
    MatrixContinuous C (fun z => leftBasis a N z*matrixWeight a f N M m z*rightBasis a M N z) :=
  matrixContinuous_mul (matrixContinuous_mul (matrixContinuous_leftBasis a N C)
    (matrixContinuous_weight hC N M m hf)) (matrixContinuous_rightBasis a M N C)

/-- The stacked source polynomials P_j, prior to splitting the row blocks. -/
def leftStack {d : ℕ} [NeZero d] (a : Rates) (N : ℕ)
    (P : Matrix (Fin (d*N)) (Fin (d*N)) ℂ) (z : ℂ) : Matrix (Fin (d*N)) (Fin d) ℂ :=
  P*leftBasis a N z

/-- The stacked source dual polynomials Q_j, using the exact -1/a_(M+k)
factors of the defining display before Proposition13.13. -/
def dualStack {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ)
    (Q : Matrix (Fin (d*N)) (Fin (d*N)) ℂ) (z : ℂ) : Matrix (Fin (d*N)) (Fin d) ℂ :=
  Q*dualBasis a M N z

/-- The block orthogonality matrix X in the source proof of13.13. -/
def orthogonalityMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (P Q : Matrix (Fin (d*N)) (Fin (d*N)) ℂ) : Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
  matrixIntegral C (fun z => leftStack a N P z*matrixWeight a f N M m z*(dualStack a M N Q z).transpose)

/-- The exact source contraction X=P G Qᵀ. Every contour linearity input
is supplied by the actual polynomial and weight definitions. -/
theorem orthogonalityMatrix_eq {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (P Q : Matrix (Fin (d*N)) (Fin (d*N)) ℂ) :
    orthogonalityMatrix a C f N M m P Q=P*BlockToeplitzBridge.gram a C f N M m*Q.transpose := by
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun z => leftBasis a N z*matrixWeight a f N M m z*rightBasis a M N z
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hPF : MatrixContinuous C (fun z => P*F z) :=
    matrixContinuous_mul (fun _ _ => continuousOn_const) hF
  have he : (fun z => leftStack a N P z*matrixWeight a f N M m z*(dualStack a M N Q z).transpose)=
      (fun z => P*F z*Q.transpose) := by
    funext z
    simp only [leftStack,dualStack,F,rightBasis,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [orthogonalityMatrix,he,matrixIntegral_mul_const C _ Q.transpose hPF,
    matrixIntegral_const_mul C P F hF]
  rw [show matrixIntegral C F=BlockToeplitzBridge.gram a C f N M m from gram_eq_pairing hC f N M m]

end InhomogeneousModels.BlockToeplitzPolynomial
