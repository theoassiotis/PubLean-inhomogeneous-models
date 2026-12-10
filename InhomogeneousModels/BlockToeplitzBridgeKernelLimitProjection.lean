module

public import InhomogeneousModels.BlockToeplitzBridgeKernelLimit

/-! Exact cancellation of the rate-product and monomial normalization
in the scalar Christoffel–Darboux integrand. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

namespace InhomogeneousModels.BridgeScalar

open BridgeRHP
open BesselKernelLimit (doubleContourIntegral)

/-- After the affine shift, the Christoffel–Darboux denominator is `w-z`.
Undoing the two RHP transformations and dividing by `p_(M+N)(1-w)`
leaves exactly the relative error divided by the limiting factors. -/
theorem scalarReproducingKernel_div_p_eq_relative (a : Rates) (C : Contour)
    (steps : ℕ → DiscreteStep) (N M m : ℕ) (Sp Sm : ℂ → ℂ)
    {Yout Yin Jout Jin : ℂ → ScalarMatrix} {w z : ℂ}
    (hCD : scalarReproducingKernel a C steps N M m (1-w) (1-z) =
      ((Yout w)⁻¹*Yin z) 1 0/(w-z))
    (hout : Yout w = Jout w * modelOuter (rateProduct a (M+N)) (p a (M+N) (1-w)) (Sm w))
    (hin : Yin z = Jin z * modelInner (rateProduct a (M+N)) (Sp z))
    (hP : p a (M+N) (1-w)≠0) (hSm : Sm w≠0) (hSp : Sp z≠0) :
    scalarReproducingKernel a C steps N M m (1-w) (1-z)/p a (M+N) (1-w) =
      relativeEntry Jout Jin (w,z)/(Sm w*Sp z*(z-w)) := by
  have hA : (rateProduct a (M+N) : ℂ)≠0 := by exact_mod_cast (rateProduct_pos a (M+N)).ne'
  have hprod : ((Yout w)⁻¹*Yin z) 1 0/p a (M+N) (1-w) =
      -relativeEntry Jout Jin (w,z)/(Sm w*Sp z) := by
    rw [hout, hin, Matrix.mul_inv_rev]
    simpa only [Matrix.mul_assoc, relativeEntry] using
      normalized_product_21 hA hP hSm hSp ((Jout w)⁻¹*Jin z)
  rw [hCD, div_right_comm, hprod, show w-z=-(z-w) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  ring

/-- The original entire polynomial density equals the normalized relative
error density on separated contours where the finite RHP factors sit in
the respective inner and outer analytic regions. -/
theorem shiftedPolynomialDensity_eq_shiftedRelativeDensity (a : Rates) (C : Contour)
    (steps : ℕ → DiscreteStep) (N M m : ℕ) (Sp Sm : ℂ → ℂ)
    (q u : Fin (m+1) × ℕ) {Yout Yin Jout Jin : ℂ → ScalarMatrix} {w z : ℂ}
    (hCD : scalarReproducingKernel a C steps N M m (1-w) (1-z) =
      ((Yout w)⁻¹*Yin z) 1 0/(w-z))
    (hout : Yout w = Jout w * modelOuter (rateProduct a (M+N)) (p a (M+N) (1-w)) (Sm w))
    (hin : Yin z = Jin z * modelInner (rateProduct a (M+N)) (Sp z))
    (hP : p a (M+N) (1-w)≠0) (hSm : Sm w≠0) (hSp : Sp z≠0) :
    shiftedPolynomialDensity a C steps N M m q u (w,z) =
      shiftedRelativeDensity a steps Sp Sm Jout Jin q u (w,z) := by
  have hR := scalarReproducingKernel_div_p_eq_relative a C steps N M m Sp Sm
    hCD hout hin hP hSm hSp
  let Fo := discreteSymbol steps (u.1.val+1) (m+2) (1-w)
  let Fi := discreteSymbol steps 0 (q.1.val+1) (1-z)
  let py := p a u.2 (1-w)
  let px := p a (q.2+1) (1-z)
  change Fo*scalarReproducingKernel a C steps N M m (1-w) (1-z)*Fi*
    (py/(p a (M+N) (1-w)*px)) =
    (Fo*(Sm w)⁻¹*(Sp z)⁻¹*Fi*(py/px)/(z-w))*relativeEntry Jout Jin (w,z)
  calc
    _ = Fo*(scalarReproducingKernel a C steps N M m (1-w) (1-z)/p a (M+N) (1-w))*Fi*(py/px) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [hR]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The deformed finite contour formula can use the exact transformed
error density, without any limit step or qualitative estimate. -/
theorem shiftedRelativeKernel_eq_of_density (a : Rates) (C : Contour)
    (steps : ℕ → DiscreteStep) (N M m : ℕ) (Sp Sm : ℂ → ℂ) (outer inner : Contour)
    (q u : Fin (m+1) × ℕ) (Jout Jin : ℂ → ScalarMatrix)
    (hFinite : scalarIntegralKernel a C steps N M m q u =
      shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
        doubleContourIntegral outer inner (shiftedPolynomialDensity a C steps N M m q u))
    (hD : EqOn (shiftedPolynomialDensity a C steps N M m q u)
      (shiftedRelativeDensity a steps Sp Sm Jout Jin q u) (outer.trace×ˢinner.trace)) :
    scalarIntegralKernel a C steps N M m q u =
      shiftedRelativeKernel a steps Sp Sm outer inner Jout Jin q u := by
  rw [hFinite, shiftedRelativeKernel]
  congr 2
  apply Contour.integral_congr
  intro w hw
  exact inner.integral_congr (fun z hz => hD ⟨hw,hz⟩)

end InhomogeneousModels.BridgeScalar
