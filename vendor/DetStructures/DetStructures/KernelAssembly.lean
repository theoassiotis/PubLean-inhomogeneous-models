module
public import DetStructures.KernelAssembly.FiniteSum

/-! Exact assembly of equations (5)--(6), arXiv:1910.09500v3, from literal
spatial convolutions and the finite mixed-degree Psi/Phi sum of Section 3.2.
This is an algebraic kernel identity; no determinantal correlation conclusion
is inferred without the separate Eynard--Mehta theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.KA

/-- The finite Eynard--Mehta expression, with actual convolution powers. -/
def assembledKernel (E : Environment) (t R r : ℝ) (z₁ z₂ : Point) : ℂ :=
  -(if z₁.1 < z₂.1 then (CV.spatialConvolution E (z₂.1.val - z₁.1.val) z₁.2 z₂.2 : ℂ) else 0) +
    ∑ k ∈ Finset.range z₂.1.val,
      PsiZ E t R ((z₁.1.val : ℤ) - ((k + 1 : ℕ) : ℤ)) z₁.2 *
        BO.Phi E t r (z₂.1.val - 1 - k) z₂.2

                                                                             
                                                                
theorem assembledKernel_eq_kernel (E : Environment) (t R r : ℝ)
    (hC : GoodContours E R r) (z₁ z₂ : Point) :
    assembledKernel E t R r z₁ z₂ = kernel E t R r z₁ z₂ := by
  unfold assembledKernel kernel
  rw [finite_pairing_geometric E t R r hC]
  by_cases h : z₁.1 < z₂.1
  · rw [ite_eq_left h, ite_eq_left h, CV.spatialConvolution_contour E R hC.1]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

end DetStructures.KA
