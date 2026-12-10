module

public import KM.ScalingHeatConvergence
public import KM.CompactPaths

                                                                         
                                                                     
                                                                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology
namespace KM.ScalingLimit
open BoundedPaths ScalingHeatRemainder TaylorKernelRemainder

private theorem rowMeasure_eq_active (E : Environment) (l : Level) :
    rowMeasure E.rates (BoundedSpectralMeasure.measure E) l =
      BoundedSpectralMeasure.activeMeasure E l.isDual := by
  cases l <;> rfl

private theorem shiftedKernel_eq (E : Environment) (τ η : ℝ) (z z' : Point)
    (N : ℕ) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) ((N:ℝ)*τ) r
        (shiftPoint (displacement η N) z) (shiftPoint (displacement η N) z') =
      -remainderIntegral E z.1.isDual z'.1.isDual ((N:ℝ)*τ)
          (displacement η N+z.1.second) (displacement η N+z'.1.second) z.2 z'.2 +
        if z'.1.height ≤ z.1.height then
          MixedLevelKernel.crossIntegral E z.1.isDual z'.1.isDual
            (z.1.second-z'.1.second) z.2 z'.2 else 0 := by
  unfold shiftPoint
  rw [kernel_eq_remainderIntegral E _ _ _ _ _ hr]
  simp only [shiftLevel_isDual, shiftLevel_second, shiftLevel_height,
    Nat.add_sub_add_left, Nat.add_le_add_iff_left]

private theorem correctedKernel_eq (E : Environment) (τ η : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (z z' : Point) :
    correctedKernel E.rates (BoundedSpectralMeasure.measure E) (η/τ) z z' =
      -(∫ s, saddleIntegrand E (η/τ) z z' s
        ∂BoundedSpectralMeasure.activeMeasure E z.1.isDual) +
        if z'.1.height ≤ z.1.height then
          MixedLevelKernel.crossIntegral E z.1.isDual z'.1.isDual
            (z.1.second-z'.1.second) z.2 z'.2 else 0 := by
  let ν := BoundedSpectralMeasure.activeMeasure E z.1.isDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E z.1.isDual).1
  unfold correctedKernel
  rw [rowMeasure_eq_active]
  simp_rw [← rowWeight_eq_barP E z.1 z.2, tildeP]
  by_cases h : z'.1.height ≤ z.1.height
  · have hs := MixedLevelKernel.second_le_of_height_le z.1 z'.1 h
    have hz : (z.1.second : ℤ) - z'.1.second = ((z.1.second-z'.1.second : ℕ) : ℤ) :=
      (Int.ofNat_sub hs).symm
    simp only [h, if_true]
    let g (s : ℝ) := rowWeight E z.1.isDual z.2 s *
      (s : ℂ)^((z.1.second:ℤ)-z'.1.second) * polyValue E.rates z'.1.isDual z'.2 (s : ℂ)
    have hcont : Continuous g := by
      have hp : Continuous (fun s : ℝ => polyValue E.rates z'.1.isDual z'.2 (s:ℂ)) := by
        simp_rw [polyValue, Polynomial.eval₂_eq_eval_map]
        fun_prop
      simp only [g,hz,zpow_natCast]
      exact ((continuous_rowWeight E z.1.isDual z.2).mul (Complex.continuous_ofReal.pow _)).mul hp
    obtain ⟨C, hC⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E z.1.isDual).bddAbove_image
      hcont.norm.continuousOn
    have hg : Integrable g ν := by
      apply (integrable_const C).mono' hcont.aestronglyMeasurable
      filter_upwards [ν.support_mem_ae] with s hs
      exact hC (Set.mem_image_of_mem _ hs)
    have hsg := integrable_saddleIntegrand E τ η hτ hη z z'
    have hent :
        (fun s : ℝ => (1 - (saddleWeight (η/τ) s : ℂ)) *
          rowWeight E z.1.isDual z.2 s *
          (s : ℂ)^((z.1.second:ℤ)-z'.1.second) * polyValue E.rates z'.1.isDual z'.2 (s : ℂ)) =
        fun s => g s - saddleIntegrand E (η/τ) z z' s := by
      funext s
      unfold saddleIntegrand
      dsimp [g]
      ring
    rw [hent, integral_sub hg hsg, crossIntegral_eq_integral_rowWeight_zpow E _ _ _ _ _ _ hs]
    ring
  · simp only [h, if_false, add_zero]
    have he :
        (fun s : ℝ => (0 - (saddleWeight (η/τ) s : ℂ)) *
          rowWeight E z.1.isDual z.2 s *
          (s : ℂ)^((z.1.second:ℤ)-z'.1.second) * polyValue E.rates z'.1.isDual z'.2 (s : ℂ)) =
        fun s => -saddleIntegrand E (η/τ) z z' s := by
      funext s
      unfold saddleIntegrand
      ring
    rw [he, integral_neg]

theorem bounded_scalingLimit (E : Environment) (τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η)
    (z z' : Point) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    Tendsto (fun N : ℕ => KM.kernel E.rates (BoundedSpectralMeasure.measure E) ((N:ℝ)*τ) r
        (shiftPoint (displacement η N) z) (shiftPoint (displacement η N) z')) atTop
      (𝓝 (correctedKernel E.rates (BoundedSpectralMeasure.measure E) (η/τ) z z')) := by
  simp_rw [shiftedKernel_eq E τ η z z' _ hr,
    correctedKernel_eq E τ η hτ hη z z']
  exact (tendsto_scaled_remainderIntegral E τ η hτ hη z z').neg.add_const _

                                                                       
                                                                      
theorem theorem14_corrected : Theorem14Corrected := by
  intro R hL hR w hw hc r hr τ η hτ hη z z'
  let E := CompactPaths.environment hR hL hw hc
  have hew : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : GoodRadius (BoundedSpectralMeasure.measure E) r := by rwa [← hew]
  rw [hew]
  exact bounded_scalingLimit E τ η hτ hη z z' hr'

                                                                        
                                                  
theorem correctedKernel_eq_printed_of_no_atom (R : Rates) (w : Measure ℝ) (α : ℝ)
    (z z' : Point) (h : rowMeasure R w z.1 {α} = 0) :
    correctedKernel R w α z z' =
      ∫ s : ℝ, ((if z'.1.height ≤ z.1.height then 1 else 0) -
        (if α ≤ s then 1 else 0)) *
        barP R z.1 z.2 (s : ℂ) * (s : ℂ)^((z.1.second : ℤ) - z'.1.second) *
        tildeP R z'.1 z'.2 (s : ℂ) ∂rowMeasure R w z.1 := by
  unfold correctedKernel
  apply integral_congr_ae
  have hne : ∀ᵐ s ∂rowMeasure R w z.1, s ≠ α := by
    apply ae_iff.mpr
    simpa using h
  filter_upwards [hne] with s hs
  by_cases ht : α < s
  · simp [saddleWeight, ht, ht.le]
  · simp [saddleWeight, ht, hs, show ¬α ≤ s from fun hh => ht (lt_of_le_of_ne hh hs.symm)]

#print axioms theorem14_corrected
#print axioms correctedKernel_eq_printed_of_no_atom
end KM.ScalingLimit
