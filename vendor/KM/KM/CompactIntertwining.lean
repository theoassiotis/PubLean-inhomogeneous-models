module

public import KM.CompactPaths
public import KM.UpIntertwining

/-! Both intertwinings in the compact spectral setup. The numerical clock
bound is derived from orthogonality and compactness, not assumed separately. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.CompactIntertwining

theorem intertwinings {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : IntertwiningUp R ∧ IntertwiningSame R :=
  UpIntertwining.bounded_intertwinings (CompactPaths.environment hR hL hw hc)

end KM.CompactIntertwining
