module

public import InhomogeneousModels.BlockToeplitzPolynomialBasis

/-! Exact contour reproduction for every entrywise polynomial of degree<N,
as in Proposition13.14. This does not assert Riemann–Hilbert existence or
boundary values, and it makes no positivity assumption on matrix entries. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- Equation (139), for every matrix polynomial of degree at most N−1. -/
theorem reproduce_left_polynomial {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) (z : ℂ) :
    matrixIntegral C (fun w => evaluate S w*matrixWeight a f N M m w*
      reproducingKernel a C f N M m w z)=evaluate S z := by
  obtain ⟨A,hA⟩ := exists_left_matrix a N S hS
  simp_rw [hA]
  exact reproduce_left hC N M m hf hG A z

/-- Equation (140), with ordinary transpose as printed in the source. -/
theorem reproduce_right_polynomial {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) (w : ℂ) :
    matrixIntegral C (fun z => reproducingKernel a C f N M m w z*matrixWeight a f N M m z*
      (evaluate S z).transpose)=(evaluate S w).transpose := by
  obtain ⟨B,hB⟩ := exists_right_matrix a M N S hS
  simp_rw [hB]
  exact reproduce_right hC N M m hf hG B w

end InhomogeneousModels.BlockToeplitzPolynomial
