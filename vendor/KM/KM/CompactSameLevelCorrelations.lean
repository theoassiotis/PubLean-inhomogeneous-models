module

public import KM.CompactCorrelationLimits
public import KM.SameLevelCorrelations

                                                                          
                                                                     
                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace KM.CompactSameLevelCorrelations

/-- Exact source formula when all distinct observation sites lie on one
source level. The numerical rate bound is derived from compactness. -/
theorem correlations {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (l : Level) (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : GoodRadius w r)
    {μ : Measure InfiniteState} (hμ : PackedLaw R t μ)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    (μ.real {a | ∀ j, Occupied a (l, z j)} : ℂ) =
      (Matrix.of fun i j : Fin k => kernel R w t r (l, z i) (l, z j)).det := by
  let E := CompactPaths.environment hR hL hw hc
  have hew : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : GoodRadius (BoundedSpectralMeasure.measure E) r := by rwa [← hew]
  have h := SameLevelCorrelations.same_level_process_correlations E l t ht hr' z hz
  rw [← hew] at h
  have heμ := CompactCorrelationLimits.packedLaw_eq_fixedTimeLaw hR hL hw hc t ht hμ
  rw [← heμ] at h
  change (μ.real {a | ∀ j, Occupied a (l, z j)} : ℂ) =
    (Matrix.of fun i j : Fin k => kernel R w t r (l, z i) (l, z j)).det at h
  exact h

end KM.CompactSameLevelCorrelations
