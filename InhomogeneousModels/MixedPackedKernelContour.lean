module

public import InhomogeneousModels.PackedMixedSpectralSpan
public import InhomogeneousModels.PackedContourDeformation
public import InhomogeneousModels.PackedSpatialContour

@[expose] public section
open scoped BigOperators
open Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.MixedPackedKernelAlgebra

/-- The source finite spectral sum, with all propagated Ψ indices in ℤ. -/
def spectralKernel (a : Rates) (C I : Contour) (α β : List ℝ) (t : ℝ)
    (q r : ArraySite) : ℂ :=
  -(if q.1.val < r.1.val then
    (DetStructures.CV.spatialConvolution a.toDetEnvironment (r.1.val-q.1.val) q.2 r.2 : ℂ) else 0) +
  ∑ j ∈ Finset.range r.1.val,
    packedMixedPsi a C α β t ((q.1.val : ℤ)-(r.1.val : ℤ)+(j : ℤ)) q.2 *
      packedMixedPhi a I α β t j r.2

/-- The finite geometric-series separation used after Lemmas 7.3–7.9.
Both natural contour exponents and integer propagated Ψ degrees are literal. -/
theorem mixed_double_integral_eq_spectral_sum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) (n m x y : ℕ) :
    -(a.atSite x : ℂ)⁻¹ * C.integral (fun w => I.integral (fun u =>
      (p a y u * packedSymbol α β t w) / (p a (x+1) w * packedSymbol α β t u) *
        (w^n/u^m) / (w-u))) =
    ∑ j ∈ Finset.range m,
      packedMixedPsi a C α β t ((n : ℤ)-(m : ℤ)+(j : ℤ)) x * packedMixedPhi a I α β t j y := by
  obtain ⟨F,G,hF,hG,hfac,hInv⟩ := packedSymbol_finite_poles α β t
  let A : ℂ → ℂ := fun w => w^n * packedSymbol α β t w / p a (x+1) w
  let B : ℂ → ℂ := fun u => p a y u / packedSymbol α β t u
  have hA : ContinuousOn A C.trace := by
    have hg := inverseProduct_continuousOn C (geometricPoles β)
      (fun z hz => (geometricPoles_outside hCI z hz).1)
    have hp : ContinuousOn (p a (x+1)) C.trace := (differentiable_p a (x+1)).continuous.continuousOn
    have hne : ∀ w ∈ C.trace, p a (x+1) w ≠ 0 := fun w hw =>
      p_ne_zero_of_ne_rates a (x+1) (fun k _ he => (hCI.1 k).1 (he ▸ hw))
    have hc := ((continuousOn_id.pow n).mul (hF.continuous.continuousOn.mul hg)).div hp hne
    change ContinuousOn (fun w => w^n * (F w * inverseProduct (geometricPoles β) w) / p a (x+1) w) C.trace at hc
    simpa only [A,hfac] using hc
  have hB : ContinuousOn B I.trace := by
    have hg := inverseProduct_continuousOn I (bernoulliPoles α)
      (fun z hz => (bernoulliPoles_outside hCI z hz).1)
    have hc := (differentiable_p a y).continuous.continuousOn.mul (hG.continuous.continuousOn.mul hg)
    change ContinuousOn (fun u => p a y u * (G u * inverseProduct (bernoulliPoles α) u)) I.trace at hc
    simpa only [B,div_eq_mul_inv,hInv,mul_assoc] using hc
  have hbase : ∀ w ∈ C.trace, I.integral (fun u => B u / (w-u)) = 0 := by
    intro w hw
    have h := I.integral_div_sub_mul_inverseProduct_zero hCI.2.2.1
      (nested_outer_trace_outside hCI.2.2.2.1 hw) (bernoulliPoles α)
      (bernoulliPoles_outside hCI) ((differentiable_p a y).mul hG)
    simpa only [B,div_eq_mul_inv,hInv,Pi.mul_apply,mul_assoc] using h
  have hdouble : C.integral (fun w => I.integral (fun u =>
      (p a y u * packedSymbol α β t w) / (p a (x+1) w * packedSymbol α β t u) *
        (w^n/u^m) / (w-u))) =
      C.integral (fun w => A w * I.integral (fun u => B u / u^m / (w-u))) := by
    apply congrArg C.integral
    funext w
    rw [← I.integral_const_mul]
    congr 1
    funext u
    dsimp [A,B]
    ring
  rw [hdouble,C.nested_integral_separate I hCI.2.1 hCI.2.2.1 hCI.2.2.2.1 hA hB hbase,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := (Finset.mem_range.mp hj).le
  have he (w : ℂ) (hw : w ∈ C.trace) : A w / w^(m-j) =
      w^((n : ℤ)-(m : ℤ)+(j : ℤ)) * packedSymbol α β t w / p a (x+1) w := by
    have hw0 : w ≠ 0 := fun hh => hCI.2.1.1 (hh ▸ hw)
    have hdeg : (n : ℤ)-(m : ℤ)+(j : ℤ) = (n : ℤ)-((m-j : ℕ) : ℤ) := by omega
    rw [hdeg,zpow_sub₀ hw0,zpow_natCast,zpow_natCast]
    dsimp [A]
    ring
  rw [C.integral_congr he]
  unfold packedMixedPsi packedMixedPhi
  change _ = _ * I.integral (fun u => p a y u / packedSymbol α β t u / u^(j+1))
  dsimp [B]
  ring

/-- Corrected equation (10) is exactly the source finite spectral kernel.
The negative φ-convolution makes its contour propagation term positive. -/
theorem packedKernel_eq_spectralKernel {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) (q r : ArraySite) :
    packedKernel a C I (packedSymbol α β t) q r = spectralKernel a C I α β t q r := by
  unfold packedKernel spectralKernel
  dsimp
  rw [← mixed_double_integral_eq_spectral_sum hCI]
  by_cases h : q.1.val < r.1.val
  · rw [ite_eq_left h,ite_eq_left h]
    have hk : r.1.val-q.1.val-1+1 = r.1.val-q.1.val := by omega
    have hs := spatialConvolution_integral hCI.1 hCI.2.1
      (r.1.val-q.1.val-1) q.2 r.2
    rw [hk] at hs
    rw [hs]
    ring
  · simp only [ite_eq_right h,neg_zero,zero_add,sub_eq_add_neg]
    ring

end InhomogeneousModels.MixedPackedKernelAlgebra
