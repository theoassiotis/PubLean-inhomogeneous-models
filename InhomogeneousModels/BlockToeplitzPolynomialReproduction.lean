module

public import InhomogeneousModels.BlockToeplitzPolynomialGram

/-! Proposition13.13 and the basis-span reproducing identities of13.14.
The contour integrals are actual integrals of the source weight. Completeness
of the degree<N polynomial bases and the Riemann–Hilbert input are separate. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- Finite matrix algebra in Proposition13.13. All inverses are genuine. -/
theorem gram_inverse_factorization_iff {n : ℕ} (G P Q : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.det≠0) (hP : P.det≠0) :
    G⁻¹=Q.transpose*P ↔ P*G*Q.transpose=1 := by
  have uG : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have uP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  constructor
  · intro h
    calc
      P*G*Q.transpose=(P*G*Q.transpose*P)*P⁻¹ := by
        rw [Matrix.mul_assoc (P*G*Q.transpose) P P⁻¹,Matrix.mul_nonsing_inv P uP,Matrix.mul_one]
      _ = P*(G*(Q.transpose*P))*P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P*(G*G⁻¹)*P⁻¹ := by rw [← h]
      _ = 1 := by rw [Matrix.mul_nonsing_inv G uG,Matrix.mul_one,Matrix.mul_nonsing_inv P uP]
  · intro h
    apply Matrix.inv_eq_right_inv
    have he := congrArg (fun X => P⁻¹*X*P) h
    simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul P uP,Matrix.one_mul,Matrix.mul_one] using he

/-- Exact Proposition13.13 for the source contour orthogonality matrix. -/
theorem inverse_factorization_iff_orthogonality {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (P Q : Matrix (Fin (d*N)) (Fin (d*N)) ℂ)
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) (hP : P.det≠0) :
    (BlockToeplitzBridge.gram a C f N M m)⁻¹=Q.transpose*P ↔
      orthogonalityMatrix a C f N M m P Q=1 := by
  rw [orthogonalityMatrix_eq hC N M m hf]
  exact gram_inverse_factorization_iff _ P Q hG hP

/-- The factorization-independent kernel (138), with source variable order. -/
def reproducingKernel {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (w z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  rightBasis (d := d) a M N w*(BlockToeplitzBridge.gram a C f N M m)⁻¹*leftBasis (d := d) a N z

/-- Any source biorthogonal factorization yields the same kernel (138). -/
theorem kernel_eq_factorized_stacks {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (P Q : Matrix (Fin (d*N)) (Fin (d*N)) ℂ)
    (h : (BlockToeplitzBridge.gram a C f N M m)⁻¹=Q.transpose*P) (w z : ℂ) :
    reproducingKernel a C f N M m w z=(dualStack a M N Q w).transpose*leftStack a N P z := by
  simp only [reproducingKernel,h,dualStack,leftStack,rightBasis,Matrix.transpose_mul,Matrix.mul_assoc]

/-- Left reproduction, for every coefficient matrix in the source p_k basis.
No positivity or probabilistic premise is required. -/
theorem reproduce_left {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (A : Matrix ι (Fin (d*N)) ℂ) (z : ℂ) :
    matrixIntegral C (fun w => (A*leftBasis (d := d) a N w)*matrixWeight a f N M m w*
      reproducingKernel a C f N M m w z)=A*leftBasis (d := d) a N z := by
  let G := BlockToeplitzBridge.gram a C f N M m
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun w => leftBasis (d := d) a N w*matrixWeight a f N M m w*rightBasis (d := d) a M N w
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hAF : MatrixContinuous C (fun w => A*F w) :=
    matrixContinuous_mul (fun _ _ => continuousOn_const) hF
  have he : (fun w => (A*leftBasis (d := d) a N w)*matrixWeight a f N M m w*
      reproducingKernel a C f N M m w z)=(fun w => A*F w*(G⁻¹*leftBasis (d := d) a N z)) := by
    funext w
    simp only [reproducingKernel,F,G,Matrix.mul_assoc]
  rw [he,matrixIntegral_mul_const C _ _ hAF,matrixIntegral_const_mul C A F hF]
  have hFG : matrixIntegral C F=G := gram_eq_pairing hC f N M m
  rw [hFG,← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right G A (isUnit_iff_ne_zero.mpr hG)]

/-- Right reproduction in the source dual polynomial basis. Plain transpose
is already built into rightBasis; no complex conjugation is present. -/
theorem reproduce_right {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (B : Matrix (Fin (d*N)) ι ℂ) (w : ℂ) :
    matrixIntegral C (fun z => reproducingKernel a C f N M m w z*matrixWeight a f N M m z*
      (rightBasis (d := d) a M N z*B))=rightBasis (d := d) a M N w*B := by
  let G := BlockToeplitzBridge.gram a C f N M m
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun z => leftBasis (d := d) a N z*matrixWeight a f N M m z*rightBasis (d := d) a M N z
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hFB : MatrixContinuous C (fun z => F z*B) :=
    matrixContinuous_mul hF (fun _ _ => continuousOn_const)
  have he : (fun z => reproducingKernel a C f N M m w z*matrixWeight a f N M m z*
      (rightBasis (d := d) a M N z*B))=(fun z => (rightBasis (d := d) a M N w*G⁻¹)*(F z*B)) := by
    funext z
    simp only [reproducingKernel,F,G,Matrix.mul_assoc]
  rw [he,matrixIntegral_const_mul C _ _ hFB,matrixIntegral_mul_const C F B hF]
  have hFG : matrixIntegral C F=G := gram_eq_pairing hC f N M m
  rw [hFG,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right G (rightBasis (d := d) a M N w)
    (isUnit_iff_ne_zero.mpr hG)]

end InhomogeneousModels.BlockToeplitzPolynomial
