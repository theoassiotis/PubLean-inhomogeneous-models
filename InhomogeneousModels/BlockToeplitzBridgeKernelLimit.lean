module

public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitRelative
public import InhomogeneousModels.BridgeCircleDeformationScalar
public import InhomogeneousModels.BesselKernelLimitFactors

/-! The scalar contour limit of Theorem 13.7. The limiting integrand is
written in the source variables with outer variable `w` first. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace InhomogeneousModels.BridgeScalar

open BridgeRHP
open BesselKernelLimit (doubleContourIntegral doubleContourIntegral_tendsto uniform_mul_compact uniform_const)

/-- The literal limiting integrand in Theorem 13.7 for scalar factors.
The factorization is named `Sp * Sm` in the source shifted variable. -/
def shiftedLimitDensity (a : Rates) (steps : ℕ → DiscreteStep) (Sp Sm : ℂ → ℂ)
    {m : ℕ} (q u : Fin (m+1) × ℕ) (wz : ℂ × ℂ) : ℂ :=
  discreteSymbol steps (u.1.val+1) (m+2) (1-wz.1) * (Sm wz.1)⁻¹ * (Sp wz.2)⁻¹ *
    discreteSymbol steps 0 (q.1.val+1) (1-wz.2) *
      (p a u.2 (1-wz.1)/p a (q.2+1) (1-wz.2)) / (wz.2-wz.1)

                                                                           
                                                                         
def shiftedLimitKernel (a : Rates) (steps : ℕ → DiscreteStep) (Sp Sm : ℂ → ℂ)
    (outer inner : Contour) {m : ℕ} (q u : Fin (m+1) × ℕ) : ℂ :=
  shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
    doubleContourIntegral outer inner (shiftedLimitDensity a steps Sp Sm q u)

/-- The exact finite integrand after cancellation of the rate products.
The prelimit retains the relative error entry before taking the limit. -/
def shiftedRelativeDensity (a : Rates) (steps : ℕ → DiscreteStep) (Sp Sm : ℂ → ℂ)
    (Jout Jin : ℂ → ScalarMatrix) {m : ℕ} (q u : Fin (m+1) × ℕ) (wz : ℂ × ℂ) : ℂ :=
  shiftedLimitDensity a steps Sp Sm q u wz * relativeEntry Jout Jin wz

/-- At fixed traces the same kernel with the actual relative error retained. -/
def shiftedRelativeKernel (a : Rates) (steps : ℕ → DiscreteStep) (Sp Sm : ℂ → ℂ)
    (outer inner : Contour) (Jout Jin : ℂ → ScalarMatrix) {m : ℕ} (q u : Fin (m+1) × ℕ) : ℂ :=
  shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
    doubleContourIntegral outer inner (shiftedRelativeDensity a steps Sp Sm Jout Jin q u)

/-- The literal limiting density is continuous on separated traces with the
stated nonvanishing factors. This applies to the nested source circles. -/
theorem continuousOn_shiftedLimitDensity (a : Rates) (steps : ℕ → DiscreteStep)
    (Sp Sm : ℂ → ℂ) {m : ℕ} (q u : Fin (m+1) × ℕ)
    {U V : Set ℂ} (hsep : Disjoint U V)
    (hFo : ContinuousOn (fun w => discreteSymbol steps (u.1.val+1) (m+2) (1-w)) U)
    (hFi : ContinuousOn (fun z => discreteSymbol steps 0 (q.1.val+1) (1-z)) V)
    (hSm : ContinuousOn Sm U) (hSp : ContinuousOn Sp V)
    (hSm₀ : ∀ w∈U, Sm w≠0) (hSp₀ : ∀ z∈V, Sp z≠0)
    (hP₀ : ∀ z∈V, p a (q.2+1) (1-z)≠0) :
    ContinuousOn (shiftedLimitDensity a steps Sp Sm q u) (U×ˢV) := by
  have ho : MapsTo (Prod.fst : ℂ × ℂ → ℂ) (U×ˢV) U := fun _ h => h.1
  have hi : MapsTo (Prod.snd : ℂ × ℂ → ℂ) (U×ˢV) V := fun _ h => h.2
  have hP (k : ℕ) : Continuous (fun z : ℂ => p a k (1-z)) :=
    (differentiable_p a k).continuous.comp (continuous_const.sub continuous_id)
  unfold shiftedLimitDensity
  exact ((((hFo.comp continuous_fst.continuousOn ho).mul
    ((hSm.inv₀ hSm₀).comp continuous_fst.continuousOn ho)).mul
    ((hSp.inv₀ hSp₀).comp continuous_snd.continuousOn hi)).mul
    (hFi.comp continuous_snd.continuousOn hi)).mul
    (((hP u.2).comp continuous_fst).continuousOn.div
      (((hP (q.2+1)).comp continuous_snd).continuousOn)
      (fun _ h => hP₀ _ (hi h))) |>.div
      (continuous_snd.sub continuous_fst).continuousOn
      (fun wz h => sub_ne_zero.mpr (fun he => Set.disjoint_left.mp hsep (ho h) (he ▸ hi h)))

/-- Proposition 13.16's fixed-trace estimates pass through the two normalized
contour integrals. This conclusion uses the actual nonsingular outer inverse. -/
theorem shiftedRelativeKernel_tendsto (a : Rates) (steps : ℕ → DiscreteStep) (Sp Sm : ℂ → ℂ)
    (outer inner : Contour) {m : ℕ} (q u : Fin (m+1) × ℕ)
    {Jout Jin : ℕ → ℂ → ScalarMatrix} {γ BOut BIn : ℝ} (hγ0 : 0≤γ) (hγ1 : γ<1)
    (hout : ∀ᶠ N in atTop, ∀ w∈outer.trace, ‖Jout N w-1‖≤BOut*γ^N)
    (hin : ∀ᶠ N in atTop, ∀ z∈inner.trace, ‖Jin N z-1‖≤BIn*γ^N)
    (hcOut : ∀ᶠ N in atTop, ContinuousOn (Jout N) outer.trace)
    (hcIn : ∀ᶠ N in atTop, ContinuousOn (Jin N) inner.trace)
    (hc : ContinuousOn (shiftedLimitDensity a steps Sp Sm q u) (outer.trace×ˢinner.trace)) :
    Tendsto (fun N => shiftedRelativeKernel a steps Sp Sm outer inner (Jout N) (Jin N) q u)
      atTop (𝓝 (shiftedLimitKernel a steps Sp Sm outer inner q u)) := by
  have hr := relativeEntry_tendstoUniformlyOn hγ0 hγ1 hout hin
  have hrc := relativeEntry_continuous_eventually hγ0 hγ1 hout hcOut hcIn
  have hd := uniform_mul_compact (outer.isCompact_trace.prod inner.isCompact_trace)
    (uniform_const (shiftedLimitDensity a steps Sp Sm q u) _) hr hc continuousOn_const
  have hf : TendstoUniformlyOn
      (fun N => shiftedRelativeDensity a steps Sp Sm (Jout N) (Jin N) q u)
      (shiftedLimitDensity a steps Sp Sm q u) atTop (outer.trace×ˢinner.trace) := by
    change TendstoUniformlyOn
      (fun N wz => shiftedLimitDensity a steps Sp Sm q u wz * relativeEntry (Jout N) (Jin N) wz)
      (shiftedLimitDensity a steps Sp Sm q u) atTop (outer.trace×ˢinner.trace)
    simpa only [mul_one] using hd
  have hfc : ∀ᶠ N in atTop,
      ContinuousOn (shiftedRelativeDensity a steps Sp Sm (Jout N) (Jin N) q u)
        (outer.trace×ˢinner.trace) := by
    filter_upwards [hrc] with N hN
    exact hc.mul hN
  exact tendsto_const_nhds.sub ((doubleContourIntegral_tendsto outer inner hf hfc hc).const_mul _)

end InhomogeneousModels.BridgeScalar
