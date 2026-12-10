module

public import KM.CompactInfinite
public import KM.CountableGibbsCorrelations
public import KM.SameLevelKernel

                                                                      
                                                                          
                                                                        
                                                                      
                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology
namespace KM.CompactCorrelationLimits
open CountableGibbsCorrelations

theorem packedLaw_eq_fixedTimeLaw {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {μ : Measure InfiniteState} (hμ : PackedLaw R t μ) :
    μ = InfiniteAlternating.fixedTimeLaw (CompactPaths.environment hR hL hw hc) t :=
  InfiniteArrayUniqueness.packedLaw_unique hμ
    (InfiniteAlternating.fixedTimeLaw_packedLaw (CompactPaths.environment hR hL hw hc) t ht)

theorem original_correlations_limit {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) {μ : Measure InfiniteState} (hμ : PackedLaw R t μ)
    (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      originalCutoffKernel (CompactPaths.environment hR hL hw hc) t B Q n (z i) (z j)).det)
      atTop (𝓝 (μ.real (infiniteInclusionEvent z))) := by
  rw [packedLaw_eq_fixedTimeLaw hR hL hw hc t ht hμ]
  exact original_process_correlations _ n t ht Q hQ z hz

theorem dual_correlations_limit {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) {μ : Measure InfiniteState} (hμ : PackedLaw R t μ)
    (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      dualCutoffKernel (CompactPaths.environment hR hL hw hc) t B Q n (z i) (z j)).det)
      atTop (𝓝 (μ.real (infiniteInclusionEvent z))) := by
  rw [packedLaw_eq_fixedTimeLaw hR hL hw hc t ht hμ]
  exact dual_process_correlations _ n t ht Q hQ z hz

theorem sameLevel_kernel {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (l : Level) (t : ℝ) (x y : ℕ) {r : ℝ} (hr : GoodRadius w r) :
    kernel R w t r (l, x) (l, y) =
      (FiniteSpectralGram.limitingKernel (CompactPaths.environment hR hL hw hc)
        l.isDual t l.second x y : ℂ) := by
  let E := CompactPaths.environment hR hL hw hc
  have he : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : GoodRadius (BoundedSpectralMeasure.measure E) r := by rwa [← he]
  have h := SameLevelKernel.kernel_sameLevel_eq_limitingKernel E l t x y hr'
  rw [← he] at h
  change kernel R w t r (l, x) (l, y) = _ at h
  exact h

end KM.CompactCorrelationLimits
