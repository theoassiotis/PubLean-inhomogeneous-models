module

public import KM.CompactPaths
public import KM.InfiniteAlternating

/-! The compact spectral setup supplies the common rate bound for the
constructed infinite process. Spectral existence and correlations are separate. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.CompactInfinite

def processMeasure {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : Measure InfiniteArraySpace.Space :=
  InfiniteAlternating.processMeasure (CompactPaths.environment hR hL hw hc)

instance processMeasure_probability {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : IsProbabilityMeasure (processMeasure hR hL hw hc) :=
  InfiniteAlternating.processMeasure_probability _

theorem processMeasure_processLaw {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) :
    InfiniteArraySpace.ProcessLaw (CompactPaths.environment hR hL hw hc)
      (processMeasure hR hL hw hc) :=
  InfiniteAlternating.processMeasure_processLaw _

                                                                            
                                                                     
theorem packedLawExistence {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : PackedLawExistence R :=
  InfiniteAlternating.packedLawExistence (CompactPaths.environment hR hL hw hc)

end KM.CompactInfinite
