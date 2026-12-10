module

public import InhomogeneousModels.EdgeSignedTerminalMoments

/-! Reality and complex norm moments of the literal inverse-edge terminals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

/-- Real finite differences preserve reality of every terminal scalar row. -/
theorem differencePower_compose_real (c : ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ x y, F x y = ((F x y).re : ℂ)) (k x y : ℕ) :
    compose (kernelPower (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y =
      ((compose (kernelPower (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y).re : ℂ) := by
  induction k generalizing x with
  | zero => simpa only [kernelPower, EdgeLinkInverse.compose_delta_left] using hF x y
  | succ k ih =>
    rw [EdgeLinkInverse.compose_differencePower_succ]
    rw [ih x, ih (x + 1), ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Reality of the exact right inverse-edge terminal used in (114). -/
theorem rightSignedTerminal_real {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hreal : RealScalarKernel a C f) (k x y : ℕ) :
    compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y =
      ((compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y).re : ℂ) := by
  simpa only [EdgeLinkInverse.differenceKernel_right] using
    differencePower_compose_real a.atSite (toeplitz a C f) hreal k x y

/-- Reality of the exact left inverse-edge terminal used in (115). -/
theorem leftSignedTerminal_real {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hreal : RealScalarKernel a C f) (k x y : ℕ) :
    compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y =
      ((compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y).re : ℂ) := by
  simpa only [Complex.ofReal_neg, EdgeLinkInverse.differenceKernel_left] using
    differencePower_compose_real (fun z => -a.atSite z) (toeplitz a C f) hreal k x y

/-- Complex norm moments of the exact right terminal, from the checked
real scalar kernel and the finite-difference moment estimate. -/
theorem rightSignedTerminal_norm_moment_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hreal : RealScalarKernel a C f)
    (k x d : ℕ) :
    Summable (fun y : ℕ => ‖compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y‖ *
      (y + 1 : ℝ) ^ d) := by
  have he (y : ℕ) : ‖compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y‖ =
      |(compose (kernelPower (psiRightInv a) k) (toeplitz a C f) x y).re| := by
    rw [rightSignedTerminal_real hreal k x y]
    simp only [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs]
  simpa only [he] using rightSignedTerminal_moment_summable hR hC hf k x d

/-- Complex norm moments of the exact left terminal. -/
theorem leftSignedTerminal_norm_moment_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hreal : RealScalarKernel a C f)
    (k x d : ℕ) :
    Summable (fun y : ℕ => ‖compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y‖ *
      (y + 1 : ℝ) ^ d) := by
  have he (y : ℕ) : ‖compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y‖ =
      |(compose (kernelPower (psiLeftInv a) k) (toeplitz a C f) x y).re| := by
    rw [leftSignedTerminal_real hreal k x y]
    simp only [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs]
  simpa only [he] using leftSignedTerminal_moment_summable hR hC hf k x d

end InhomogeneousModels
