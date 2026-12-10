module

public import InhomogeneousModels.BridgeCircleDeformation
public import InhomogeneousModels.BridgeRHPAnalyticBoundsProducts
public import InhomogeneousModels.BlockToeplitzBridgeKernelScalar

                                                                       
                                                                       
                                                                           
@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology
open Set Metric

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzPolynomial BridgeRHP BridgeCircle
open BesselKernelLimit (doubleContourIntegral)

/-- The first term in the shifted source kernel. The source order `u` to
`q` is encoded by the chronological symbol and the indicator `u.1 < q.1`. -/
def shiftedPropagation (a : Rates) (steps : ℕ → DiscreteStep)
    {m : ℕ} (q u : Fin (m+1) × ℕ) : ℂ :=
  if u.1<q.1 then -(a.atSite q.2 : ℂ)⁻¹ * (circleContour 0 1 zero_lt_one).integral
    (fun z => p a u.2 (1-z)/p a (q.2+1) (1-z) *
      discreteSymbol steps (u.1.val+1) (q.1.val+1) (1-z)) else 0

/-- The finite double-integral integrand, with outer variable `w` first
and its source reproducing polynomial evaluated at `1-w,1-z`. -/
def shiftedPolynomialDensity (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep)
    (N M m : ℕ) (q u : Fin (m+1) × ℕ) (wz : ℂ × ℂ) : ℂ :=
  discreteSymbol steps (u.1.val+1) (m+2) (1-wz.1) *
    scalarReproducingKernel a C steps N M m (1-wz.1) (1-wz.2) *
    discreteSymbol steps 0 (q.1.val+1) (1-wz.2) *
    (p a u.2 (1-wz.1)/(p a (M+N) (1-wz.1)*p a (q.2+1) (1-wz.2)))

/-- Reflect both variables of (132). The signs from the two differentials
cancel, while the single integral acquires one minus sign. -/
theorem scalarIntegralKernel_eq_shifted (a : Rates) (steps : ℕ → DiscreteStep)
    (N M m : ℕ) (q u : Fin (m+1) × ℕ) :
    scalarIntegralKernel a (circleContour 1 1 zero_lt_one) steps N M m q u =
      shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
        doubleContourIntegral (circleContour 0 1 zero_lt_one) (circleContour 0 1 zero_lt_one)
          (shiftedPolynomialDensity a (circleContour 1 1 zero_lt_one) steps N M m q u) := by
  let C := circleContour 1 1 zero_lt_one
  let D := circleContour 0 1 zero_lt_one
  let f (wz : ℂ × ℂ) : ℂ := discreteSymbol steps (u.1.val+1) (m+2) wz.1 *
    scalarReproducingKernel a C steps N M m wz.1 wz.2 *
    discreteSymbol steps 0 (q.1.val+1) wz.2 * (p a u.2 wz.1/(p a (M+N) wz.1*p a (q.2+1) wz.2))
  change (if u.1<q.1 then (a.atSite q.2 : ℂ)⁻¹ * C.integral _ else 0) -
      (a.atSite q.2 : ℂ)⁻¹ * doubleContourIntegral C C f = _
  rw [doubleContourIntegral_reflect 1 zero_lt_one zero_lt_one]
  by_cases h : u.1<q.1
  · simp only [shiftedPropagation, ite_eq_left h]
    rw [circleContour_integral_reflect]
    change (a.atSite q.2 : ℂ)⁻¹ * (-(D.integral _)) -
      (a.atSite q.2 : ℂ)⁻¹ * doubleContourIntegral D D _ =
      -(a.atSite q.2 : ℂ)⁻¹ * D.integral _ - (a.atSite q.2 : ℂ)⁻¹ * doubleContourIntegral D D _
    rw [mul_neg, neg_mul]
    rfl
  · simp only [shiftedPropagation, ite_eq_right h]
    rfl

/-- The finite polynomial reproducing kernel is jointly entire, including
where its two arguments agree. This gives the deformation through the
coincident unit contours before use of the Christoffel--Darboux quotient. -/
theorem differentiable_shiftedReproducingKernel (a : Rates) (C : Contour)
    (steps : ℕ → DiscreteStep) (N M m : ℕ) : Differentiable ℂ
      (fun wz : ℂ × ℂ => scalarReproducingKernel a C steps N M m (1-wz.1) (1-wz.2)) := by
  simp only [scalarReproducingKernel, reproducingKernel, Matrix.mul_apply]
  apply Differentiable.fun_sum
  intro k _
  apply Differentiable.mul
  · apply Differentiable.fun_sum
    intro j _
    apply Differentiable.mul_const
    by_cases h : (coordinate j).2 = (0 : Fin 1)
    · simp only [rightBasis, dualBasis, Matrix.transpose_apply, Matrix.of_apply, ite_eq_left h, dual]
      exact (dualPolynomial a M N (coordinate j).1).differentiable.comp
        ((differentiable_const (1 : ℂ)).sub differentiable_fst)
    · simp only [rightBasis, dualBasis, Matrix.transpose_apply, Matrix.of_apply, ite_eq_right h]
      exact differentiable_const _
  · by_cases h : (coordinate k).2 = (0 : Fin 1)
    · simp only [leftBasis, Matrix.of_apply, ite_eq_left h]
      exact (differentiable_p a (coordinate k).1).comp ((differentiable_const (1 : ℂ)).sub differentiable_snd)
    · simp only [leftBasis, Matrix.of_apply, ite_eq_right h]
      exact differentiable_const _

private theorem differentiableAt_shiftedSymbol {steps : ℕ → DiscreteStep}
    {s t : ℕ} {z : ℂ}
    (hf : ∀ k<t, DifferentiableAt ℂ (fun w => (steps k).symbol (1-w)) z) :
    DifferentiableAt ℂ (fun w => discreteSymbol steps s t (1-w)) z := by
  unfold discreteSymbol
  apply DifferentiableAt.fun_finsetProd
  intro k hk
  exact hf k (Finset.mem_Ico.mp hk).2

theorem differentiableAt_shiftedPolynomialDensity {a : Rates} {c : ℝ} {U : Set ℂ}
    (hc : 0≤c) (ha : CoreBounds a c) (C : Contour) (steps : ℕ → DiscreteStep)
    (N M m : ℕ) (q u : Fin (m+1) × ℕ) (hopen : IsOpen U)
    (hf : ∀ i<m+2, DifferentiableOn ℂ (fun w => (steps i).symbol (1-w)) U)
    {wz : ℂ × ℂ} (hwc : c<‖wz.1‖) (hzc : c<‖wz.2‖)
    (hwU : wz.1 ∈ U) (hzU : wz.2 ∈ U) :
    DifferentiableAt ℂ (shiftedPolynomialDensity a C steps N M m q u) wz := by
  have hW (i : ℕ) (hi : i<m+2) := (hf i hi).differentiableAt (hopen.mem_nhds hwU)
  have hZ (i : ℕ) (hi : i<m+2) := (hf i hi).differentiableAt (hopen.mem_nhds hzU)
  have hS := (differentiableAt_shiftedSymbol (s := u.1.val+1) hW).comp wz differentiableAt_fst
  have hT := (differentiableAt_shiftedSymbol (s := 0) (t := q.1.val+1)
    (fun i hi => hZ i (by have := q.1.isLt; omega))).comp wz differentiableAt_snd
  have hPw (k : ℕ) : DifferentiableAt ℂ (fun yz : ℂ × ℂ => p a k (1-yz.1)) wz :=
    ((differentiable_p a k).comp ((differentiable_const (1 : ℂ)).sub differentiable_fst)) wz
  have hPz (k : ℕ) : DifferentiableAt ℂ (fun yz : ℂ × ℂ => p a k (1-yz.2)) wz :=
    ((differentiable_p a k).comp ((differentiable_const (1 : ℂ)).sub differentiable_snd)) wz
  have hden : DifferentiableAt ℂ (fun yz : ℂ × ℂ =>
      p a u.2 (1-yz.1)/(p a (M+N) (1-yz.1)*p a (q.2+1) (1-yz.2))) wz :=
    by
      have hprod : DifferentiableAt ℂ (fun yz : ℂ × ℂ =>
          p a (M+N) (1-yz.1)*p a (q.2+1) (1-yz.2)) wz :=
        (hPw (M+N)).mul (hPz (q.2+1))
      have hn : p a (M+N) (1-wz.1)*p a (q.2+1) (1-wz.2) ≠ 0 :=
        mul_ne_zero (p_ne_zero hc ha (M+N) wz.1 hwc) (p_ne_zero hc ha (q.2+1) wz.2 hzc)
      simpa only [div_eq_mul_inv] using (hPw u.2).fun_mul (hprod.fun_inv hn)
  exact (((hS.mul (differentiable_shiftedReproducingKernel a C steps N M m wz)).mul hT).mul hden)

                                                                         
                                                                          
                                                                         
                                                                             
theorem scalarIntegralKernel_eq_deformed {a : Rates} {c r R : ℝ} {U : Set ℂ}
    (hc : 0≤c) (ha : CoreBounds a c) (hcr : c<r) (hr1 : r≤1) (h1R : 1≤R)
    (hopen : IsOpen U) (hU : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U)
    (steps : ℕ → DiscreteStep) (N M m : ℕ) (q u : Fin (m+1) × ℕ)
    (hf : ∀ i<m+2, DifferentiableOn ℂ (fun w => (steps i).symbol (1-w)) U) :
    scalarIntegralKernel a (circleContour 1 1 zero_lt_one) steps N M m q u =
      shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
        doubleContourIntegral (circleContour 0 R (zero_lt_one.trans_le h1R))
          (circleContour 0 r (hc.trans_lt hcr))
          (shiftedPolynomialDensity a (circleContour 1 1 zero_lt_one) steps N M m q u) := by
  rw [scalarIntegralKernel_eq_shifted]
  congr 2
  let C := circleContour 1 1 zero_lt_one
  have hD (wz : ℂ × ℂ) (hw₁ : r ≤ ‖wz.1‖) (hw₂ : ‖wz.1‖ ≤ R)
      (hz₁ : r ≤ ‖wz.2‖) (hz₂ : ‖wz.2‖ ≤ R) :
      DifferentiableAt ℂ (shiftedPolynomialDensity a C steps N M m q u) wz :=
    differentiableAt_shiftedPolynomialDensity hc ha C steps N M m q u hopen hf
      (hcr.trans_le hw₁) (hcr.trans_le hz₁) (hU _ hw₁ hw₂) (hU _ hz₁ hz₂)
  apply doubleContourIntegral_deform_unit (hc.trans_lt hcr) hr1 h1R
  · intro wz hwz
    have hw : ‖wz.1‖=1 := by simpa [mem_sphere, dist_zero_right] using hwz.1
    have hz : ‖wz.2‖=r := by simpa [mem_sphere, dist_zero_right] using hwz.2
    exact (hD wz (hw ▸ hr1) (hw ▸ h1R) hz.ge (hz ▸ hr1.trans h1R)).continuousAt.continuousWithinAt
  · intro wz hwz
    have hw : ‖wz.1‖=R := by simpa [mem_sphere, dist_zero_right] using hwz.1
    have hz : ‖wz.2‖=r := by simpa [mem_sphere, dist_zero_right] using hwz.2
    exact (hD wz (hw ▸ hr1.trans h1R) hw.le hz.ge (hz ▸ hr1.trans h1R)).continuousAt.continuousWithinAt
  · intro w hw z hz₁ hz₂
    have hw' : ‖w‖=1 := by simpa [mem_sphere, dist_zero_right] using hw
    exact (hD (w,z) (hw' ▸ hr1) (hw' ▸ h1R) hz₁ (hz₂.trans h1R)).comp z
      (show DifferentiableAt ℂ (fun x : ℂ => (w,x)) z from
        (differentiableAt_const w).prodMk differentiableAt_id)
  · intro z hz w hw₁ hw₂
    have hz' : ‖z‖=r := by simpa [mem_sphere, dist_zero_right] using hz
    exact (hD (w,z) (hr1.trans hw₁) hw₂ hz'.ge (hz' ▸ hr1.trans h1R)).comp w
      (show DifferentiableAt ℂ (fun x : ℂ => (x,z)) w from
        differentiableAt_id.prodMk (differentiableAt_const z))

end InhomogeneousModels.BridgeScalar
