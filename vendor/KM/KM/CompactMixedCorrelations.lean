module

public import KM.PrefixKernelIdentification
public import KM.KernelGauge
public import KM.SourceCorrelationLimits
public import KM.CompactInfinite

                                                                           
                                                                            
                                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace KM.CompactMixedCorrelations

/-- All mixed source-point correlation functions of the actual infinite
packed process equal determinants of the literal paper kernel. The finite
prefix chosen in the proof disappears by the proved nonzero level gauge. -/
theorem bounded_correlations
    (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    Correlations (InfiniteAlternating.fixedTimeLaw E t)
      (kernel E.rates (BoundedSpectralMeasure.measure E) t r) := by
  intro k z hz
  obtain ⟨n, hd⟩ := SourceCorrelationLimits.exists_original_depth z
  let z' : Fin k → Fin (2*n+1) × ℕ := fun i =>
    SourceCorrelationLimits.finitePoint (z i) (hd i)
  have hz' : Function.Injective z' := SourceCorrelationLimits.finitePointList_injective z hz hd
  have hp := CountableExtendedKernel.original_process_correlations E t ht n z' hz'
  have hp' : ((InfiniteAlternating.fixedTimeLaw E t).real {a | ∀ i, Occupied a (z i)} : ℂ) =
      (Matrix.of fun i j =>
        (CountableExtendedKernel.prefixKernel E t n (2*n+1) (z' i) (z' j) : ℂ)).det := by
    change (InfiniteAlternating.fixedTimeLaw E t).real
      {a | ∀ i, Occupied a (CountableGibbsCorrelations.sourcePoint (z' i))} = _ at hp
    have hpoint (i : Fin k) : CountableGibbsCorrelations.sourcePoint (z' i) = z i :=
      SourceCorrelationLimits.sourcePoint_finitePoint (z i) (hd i)
    simp only [hpoint] at hp
    exact (congrArg (fun x : ℝ => (x : ℂ)) hp).trans (RingHom.map_det Complex.ofRealHom _)
  rw [hp']
  have hg (i : Fin k) : ((E.rates.birth 0 ^ ((z' i).1.val/2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (E.positive.1 0 (Or.inr le_rfl))))
  have hdet := KernelGauge.det_gauge
    (fun i => ((E.rates.birth 0 ^ ((z' i).1.val/2) : ℝ) : ℂ)) hg
    (Matrix.of fun i j => kernel E.rates (BoundedSpectralMeasure.measure E) t r (z i) (z j))
  have hentries : (Matrix.of fun i j =>
      (CountableExtendedKernel.prefixKernel E t n (2*n+1) (z' i) (z' j) : ℂ)) =
      (Matrix.of fun i j =>
        (((E.rates.birth 0 ^ ((z' i).1.val/2) : ℝ) : ℂ))⁻¹ *
          kernel E.rates (BoundedSpectralMeasure.measure E) t r (z i) (z j) *
          (((E.rates.birth 0 ^ ((z' j).1.val/2) : ℝ) : ℂ))) := by
    ext i j
    simpa only [Matrix.of_apply, z', SourceCorrelationLimits.sourcePoint_finitePoint,
      Complex.ofReal_pow] using
      PrefixKernelIdentification.prefixKernel_gauge E t ht n (2*n+1) le_rfl
        (by omega) (z' i) (z' j) hr
  rw [hentries]
  exact hdet

/-- Literal Theorem 1.3 correlations under the source compact spectral
hypotheses, for every actual packed law and every allowed contour radius. -/
theorem correlations
    {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : GoodRadius w r)
    {μ : Measure InfiniteState} (hμ : PackedLaw R t μ) :
    Correlations μ (kernel R w t r) := by
  let E := CompactPaths.environment hR hL hw hc
  have hew : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : GoodRadius (BoundedSpectralMeasure.measure E) r := by rwa [← hew]
  have h := bounded_correlations E t ht hr'
  rw [← hew] at h
  have heμ := CompactCorrelationLimits.packedLaw_eq_fixedTimeLaw hR hL hw hc t ht hμ
  rw [← heμ] at h
  exact h

                                                                             
                                                                            
                                                                      
theorem theorem13 : KM.Theorem13 := by
  intro R hL hA _hD w hw hc
  refine ⟨CompactInfinite.packedLawExistence hA.1 hL hw hc, ?_⟩
  intro t ht r hr μ hμ
  exact correlations hA.1 hL hw hc t ht hr hμ

end KM.CompactMixedCorrelations
