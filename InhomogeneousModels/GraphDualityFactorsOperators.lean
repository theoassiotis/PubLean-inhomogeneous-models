module

public import InhomogeneousModels.GraphDualityFactorsConvergence
public import InhomogeneousModels.RowGibbs

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
noncomputable section
namespace InhomogeneousModels

                                                                            
                                                                              
theorem toeplitz_tendsto_of_uniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) C.trace) (hf : ContinuousOn f C.trace)
    (hlim : TendstoUniformlyOn F f l C.trace) (x y : ℕ) :
    Tendsto (fun n => toeplitz a C (F n) x y) l (𝓝 (toeplitz a C f x y)) := by
  let G : ℂ → ℂ := fun z => p a x z / p a (y + 1) z
  have hG : ContinuousOn G C.trace :=
    (differentiable_p a x).continuous.continuousOn.div
      (differentiable_p a (y + 1)).continuous.continuousOn
      (fun z hz => p_ne_zero_on_trace hC (y + 1) hz)
  obtain ⟨M, hM⟩ := C.isCompact_trace.exists_bound_of_continuousOn hG
  let L : ℝ := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hL : 0 ≤ L := div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ => norm_nonneg _)) (norm_nonneg _)
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  unfold toeplitz
  apply Tendsto.const_mul
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (L * B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
  rw [dist_eq_norm]
  change ‖C.integral (fun z => G z * F n z) - C.integral (fun z => G z * f z)‖ < ε
  have hcn : ContinuousOn (fun z => G z * F n z) C.trace := hG.mul (hF n)
  have hcf : ContinuousOn (fun z => G z * f z) C.trace := hG.mul hf
  rw [← C.integral_sub hcn hcf]
  have hbound : ‖C.integral (fun z => G z * F n z - G z * f z)‖ ≤ L * (B * δ) := by
    apply C.norm_integral_le
    intro z hz
    rw [← mul_sub, norm_mul]
    have hdist : ‖F n z - f z‖ < δ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hn z hz
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _)) hdist.le (norm_nonneg _) hB
  refine hbound.trans_lt ?_
  have hden : 0 < L * B + 1 := by positivity
  rw [show L * (B * δ) = ε * (L * B) / (L * B + 1) by unfold δ; ring]
  apply (div_lt_iff₀ hden).2
  nlinarith

/-- Finite row determinants commute with the same scalar contour limit. -/
theorem rowMinor_tendsto_of_uniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) C.trace) (hf : ContinuousOn f C.trace)
    (hlim : TendstoUniformlyOn F f l C.trace) {n : ℕ} (x y : W n) :
    Tendsto (fun m => rowMinor a C (F m) x y) l (𝓝 (rowMinor a C f x y)) := by
  have hm : Tendsto (fun m => (fun i j : Fin n => toeplitz a C (F m) (x.val i) (y.val j))) l
      (𝓝 (fun i j : Fin n => toeplitz a C f (x.val i) (y.val j))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact toeplitz_tendsto_of_uniformlyOn hC hF hf hlim _ _
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hm

namespace GraphParameters
variable {a : Rates}

theorem prefix_toeplitz_tendsto (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C) (x y : ℕ) :
    Tendsto (fun m => toeplitz a C (ω.prefixSymbol m) x y) atTop
      (𝓝 (toeplitz a C ω.symbol x y)) := by
  exact toeplitz_tendsto_of_uniformlyOn hC
    (fun m => (ω.differentiableOn_prefixSymbol hR hβR m).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))
    ((ω.differentiableOn_symbol hR hβR).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))
    (ω.prefix_tendstoUniformlyOn hR hβR C.isCompact_trace (fun _ hz => hC.1 (Or.inl hz))) x y

theorem prefix_rowMinor_tendsto (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    {n : ℕ} (x y : W n) :
    Tendsto (fun m => rowMinor a C (ω.prefixSymbol m) x y) atTop
      (𝓝 (rowMinor a C ω.symbol x y)) := by
  exact rowMinor_tendsto_of_uniformlyOn hC
    (fun m => (ω.differentiableOn_prefixSymbol hR hβR m).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))
    ((ω.differentiableOn_symbol hR hβR).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))
    (ω.prefix_tendstoUniformlyOn hR hβR C.isCompact_trace (fun _ hz => hC.1 (Or.inl hz))) x y

theorem prefix_rowHKernel_tendsto (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    {n : ℕ} (x y : W n) :
    Tendsto (fun m => rowHKernel a C (ω.prefixSymbol m) x y) atTop
      (𝓝 (rowHKernel a C ω.symbol x y)) :=
  (ω.prefix_rowMinor_tendsto hR hβR hC x y).const_mul _

theorem prefix_rowTransition_tendsto (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    {n : ℕ} (x y : W n) :
    Tendsto (fun m => rowTransition a C (ω.prefixSymbol m) x y) atTop
      (𝓝 (rowTransition a C ω.symbol x y)) :=
  (ω.prefix_rowMinor_tendsto hR hβR hC x y).const_mul _

end GraphParameters
end InhomogeneousModels
