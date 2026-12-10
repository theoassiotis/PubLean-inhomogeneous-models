module

public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitProjection
public import InhomogeneousModels.BridgeCircleDeformationLimit
public import InhomogeneousModels.BridgeRHPTransformSections

/-! Analyticity and contour independence of the corrected scalar limit.
The nested unit-circle prescription can use any radii in the common
pole-free annulus, including radii arbitrarily close to the unit circle. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Metric

namespace InhomogeneousModels.BridgeScalar

open BridgeRHP BridgeCircle BlockToeplitzBridge
open BesselKernelLimit (doubleContourIntegral)

def shiftedOuterFactor (a : Rates) (steps : ℕ → DiscreteStep) (Sm : ℂ → ℂ)
    {m : ℕ} (u : Fin (m+1) × ℕ) (w : ℂ) : ℂ :=
  discreteSymbol steps (u.1.val+1) (m+2) (1-w)*p a u.2 (1-w)/Sm w

def shiftedInnerFactor (a : Rates) (steps : ℕ → DiscreteStep) (Sp : ℂ → ℂ)
    {m : ℕ} (q : Fin (m+1) × ℕ) (z : ℂ) : ℂ :=
  discreteSymbol steps 0 (q.1.val+1) (1-z)/(Sp z*p a (q.2+1) (1-z))

/-- Exact elementary Cauchy separation of the source limiting density. -/
theorem shiftedLimitDensity_eq_cauchyDensity (a : Rates) (steps : ℕ → DiscreteStep)
    (Sp Sm : ℂ → ℂ) {m : ℕ} (q u : Fin (m+1) × ℕ) :
    shiftedLimitDensity a steps Sp Sm q u =
      cauchyDensity (shiftedOuterFactor a steps Sm u) (shiftedInnerFactor a steps Sp q) := by
  funext wz
  simp only [shiftedLimitDensity, cauchyDensity, shiftedOuterFactor, shiftedInnerFactor, div_eq_mul_inv,
    mul_inv_rev]
  ring

private theorem shifted_discreteSymbol_differentiableAt {steps : ℕ → DiscreteStep}
    {R : ℝ} {m s t : ℕ} (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (ht : t≤m+2) {z : ℂ} (hz : 1-z ∈ halfPlane R) :
    DifferentiableAt ℂ (fun z => discreteSymbol steps s t (1-z)) z := by
  have h : BlockToeplitz.Holomorphic R (intervalSymbol (bridgeSymbols steps) s t) :=
    holomorphic_intervalSymbol (fun i hi => hf i (by omega))
  rw [intervalSymbol_bridgeSymbols] at h
  exact ((h 0 0).differentiableAt ((isOpen_halfPlane R).mem_nhds hz)).comp z
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)

private theorem shiftedOuterFactor_differentiableAt {a : Rates} {steps : ℕ → DiscreteStep}
    {R η : ℝ} {m M : ℕ} {Sp Sm : ℂ → ℂ}
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hfac : Factorization (fun z => discreteSymbol steps 0 (m+2) (1-z)) Sp Sm η M)
    (u : Fin (m+1) × ℕ) {w : ℂ} (hw : 1-w ∈ halfPlane R) (hη : η<‖w‖) :
    DifferentiableAt ℂ (shiftedOuterFactor a steps Sm u) w := by
  exact ((shifted_discreteSymbol_differentiableAt hf le_rfl hw).mul
    (((differentiable_p a u.2).differentiableAt).comp w
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id))).div
        (hfac.minus_holomorphic w hη) (hfac.minus_nonzero w hη)

private theorem shiftedInnerFactor_differentiableAt {a : Rates} {steps : ℕ → DiscreteStep}
    {R η c : ℝ} {m M : ℕ} {Sp Sm : ℂ → ℂ}
    (hc : 0≤c) (ha : CoreBounds a c) (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hfac : Factorization (fun z => discreteSymbol steps 0 (m+2) (1-z)) Sp Sm η M)
    (q : Fin (m+1) × ℕ) {z : ℂ} (hz : 1-z ∈ halfPlane R)
    (hc' : c<‖z‖) (hη : ‖z‖<η⁻¹) : DifferentiableAt ℂ (shiftedInnerFactor a steps Sp q) z := by
  exact (shifted_discreteSymbol_differentiableAt hf (by have := q.1.isLt; omega) hz).div
    ((hfac.plus_holomorphic z hη).mul
      (((differentiable_p a (q.2+1)).differentiableAt).comp z
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)))
    (mul_ne_zero (hfac.plus_nonzero z hη) (BridgeRHP.p_ne_zero hc ha (q.2+1) z hc'))

/-- Pole-free, separated radii give continuity of the literal scalar limit
on the product of the two evaluation circles. -/
theorem continuousOn_shiftedLimitDensity_circles {a : Rates} {steps : ℕ → DiscreteStep}
    {R η c r ρ : ℝ} {m M : ℕ} {Sp Sm : ℂ → ℂ}
    (hc : 0≤c) (ha : CoreBounds a c) (hcη : c<η)
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hfac : Factorization (fun z => discreteSymbol steps 0 (m+2) (1-z)) Sp Sm η M)
    (hZ : ∀ z : ℂ, ‖z‖<η⁻¹ → 1-z ∈ halfPlane R)
    (hηr : η<r) (hrρ : r<ρ) (hρη : ρ<η⁻¹) (q u : Fin (m+1) × ℕ) :
    ContinuousOn (shiftedLimitDensity a steps Sp Sm q u)
      (sphere (0 : ℂ) ρ×ˢsphere (0 : ℂ) r) := by
  have ho (w : ℂ) (hw : w∈sphere (0 : ℂ) ρ) : ‖w‖=ρ := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hw
  have hi (z : ℂ) (hz : z∈sphere (0 : ℂ) r) : ‖z‖=r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  refine continuousOn_shiftedLimitDensity a steps Sp Sm q u ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Set.disjoint_left.mpr (fun w hw hz => (ne_of_gt hrρ) ((ho w hw).symm.trans (hi w hz)))
  · intro w hw
    exact (shifted_discreteSymbol_differentiableAt hf le_rfl
      (hZ w (ho w hw ▸ hρη))).continuousAt.continuousWithinAt
  · intro z hz
    exact (shifted_discreteSymbol_differentiableAt hf (by have := q.1.isLt; omega)
      (hZ z (hi z hz ▸ hrρ.trans hρη))).continuousAt.continuousWithinAt
  · intro w hw
    exact (hfac.minus_holomorphic w (ho w hw ▸ hηr.trans hrρ)).continuousAt.continuousWithinAt
  · intro z hz
    exact (hfac.plus_holomorphic z (hi z hz ▸ hrρ.trans hρη)).continuousAt.continuousWithinAt
  · exact fun w hw => hfac.minus_nonzero w (ho w hw ▸ hηr.trans hrρ)
  · exact fun z hz => hfac.plus_nonzero z (hi z hz ▸ hrρ.trans hρη)
  · exact fun z hz => BridgeRHP.p_ne_zero hc ha (q.2+1) z (hi z hz ▸ hcη.trans hηr)

/-- The corrected limit kernel is independent of both nested radii in the
common source annulus. The unit-circle propagator is the same on both sides. -/
theorem shiftedLimitKernel_eq_on_source_windows {a : Rates} {steps : ℕ → DiscreteStep}
    {R η c r₀ R₀ r₁ R₁ r₂ R₂ : ℝ} {m M : ℕ} {Sp Sm : ℂ → ℂ}
    (hc : 0≤c) (ha : CoreBounds a c) (hcη : c<η)
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hfac : Factorization (fun z => discreteSymbol steps 0 (m+2) (1-z)) Sp Sm η M)
    (hZ : ∀ z : ℂ, ‖z‖<η⁻¹ → 1-z ∈ halfPlane R)
    (hηr₀ : η<r₀) (hR₀η : R₀<η⁻¹)
    (hr₁ : r₀≤r₁) (hr₁1 : r₁<1) (h1R₁ : 1<R₁) (hR₁ : R₁≤R₀)
    (hr₂ : r₀≤r₂) (hr₂1 : r₂<1) (h1R₂ : 1<R₂) (hR₂ : R₂≤R₀)
    (q u : Fin (m+1) × ℕ) :
    shiftedLimitKernel a steps Sp Sm (circleContour 0 R₁ (zero_lt_one.trans h1R₁))
      (circleContour 0 r₁ (((hc.trans_lt hcη).trans hηr₀).trans_le hr₁)) q u =
    shiftedLimitKernel a steps Sp Sm (circleContour 0 R₂ (zero_lt_one.trans h1R₂))
      (circleContour 0 r₂ (((hc.trans_lt hcη).trans hηr₀).trans_le hr₂)) q u := by
  have hr₀ : 0<r₀ := (hc.trans_lt hcη).trans hηr₀
  have hη1 : η<1 := hηr₀.trans (hr₁.trans_lt hr₁1)
  have h1η : 1<η⁻¹ := h1R₁.trans (hR₁.trans_lt hR₀η)
  simp only [shiftedLimitKernel, shiftedLimitDensity_eq_cauchyDensity]
  rw [doubleContourIntegral_cauchy_eq_on_unit_windows hr₀ hr₁ hr₁1 h1R₁ hR₁ hr₂ hr₂1 h1R₂ hR₂
      (fun w h₁ h₂ => shiftedOuterFactor_differentiableAt hf hfac u (hZ w (h₂.trans_lt hR₀η))
        (hη1.trans_le h₁))
      (fun z h₁ h₂ => shiftedInnerFactor_differentiableAt hc ha hf hfac q (hZ z (h₂.trans_lt h1η))
        (hcη.trans (hηr₀.trans_le h₁)) (h₂.trans_lt h1η))]

end InhomogeneousModels.BridgeScalar
