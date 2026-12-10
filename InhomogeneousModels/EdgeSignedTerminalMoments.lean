module

public import InhomogeneousModels.EdgeLinkInverseScalar
public import InhomogeneousModels.ScalarRealMoments
public import InhomogeneousModels.VirtualArrayCorrelationsMoments

/-! Polynomial moments of the finite-difference edge terminal families.
These are the actual terminals in (114),(115), before determinant formation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels

/-- Every real-coefficient finite-difference power preserves all polynomial
moments of the real scalar terminal rows. -/
theorem differencePower_re_moment_summable (c : ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ x d, Summable (fun y : ℕ => |(F x y).re| * (y + 1 : ℝ) ^ d))
    (k x d : ℕ) :
    Summable (fun y : ℕ =>
      |(compose (kernelPower (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y).re| *
        (y + 1 : ℝ) ^ d) := by
  induction k generalizing x with
  | zero =>
    simpa only [kernelPower, EdgeLinkInverse.compose_delta_left] using hF x d
  | succ k ih =>
    apply (((ih x).add (ih (x + 1))).mul_left |c x|).of_nonneg_of_le
    · intro y
      positivity
    · intro y
      rw [EdgeLinkInverse.compose_differencePower_succ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re, abs_mul]
      calc
        _ ≤ |c x| * ((|(compose (kernelPower
              (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y).re| +
            |(compose (kernelPower
              (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F (x + 1) y).re|) *
              (y + 1 : ℝ) ^ d) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ = _ := by ring

/-- Polynomial moments of the right signed-edge terminal in (114). -/
theorem rightSignedTerminal_moment_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (k x d : ℕ) :
    Summable (fun y : ℕ =>
      |(compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y).re| *
        (y + 1 : ℝ) ^ d) := by
  simpa only [EdgeLinkInverse.differenceKernel_right] using
    differencePower_re_moment_summable a.atSite (toeplitz a C f)
      (toeplitz_re_moment_summable hR hC hf) k x d

/-- Polynomial moments of the left signed-edge terminal in (115), using
only the valid forward finite-difference powers on the half-line. -/
theorem leftSignedTerminal_moment_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (k x d : ℕ) :
    Summable (fun y : ℕ =>
      |(compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y).re| *
        (y + 1 : ℝ) ^ d) := by
  simpa only [Complex.ofReal_neg, EdgeLinkInverse.differenceKernel_left] using
    differencePower_re_moment_summable (fun z => -a.atSite z) (toeplitz a C f)
      (toeplitz_re_moment_summable hR hC hf) k x d

end InhomogeneousModels
