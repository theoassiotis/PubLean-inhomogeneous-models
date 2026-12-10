module

public import KM.ScalingOccupationLaw

/-! Source-level compact spectral statements for the limiting occupation
process. The bound used by the construction is derived from compact support.
Existence and uniqueness concern actual probability measures on all sites. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology
namespace KM.ScalingLimit

theorem bounded_goodRadius (E : BoundedPaths.Environment) :
    GoodRadius (BoundedSpectralMeasure.measure E) (3*E.clock+1) := by
  refine ⟨by linarith [E.clock_pos], ?_⟩
  intro x hx
  have h := BoundedSpectralMeasure.support_subset E hx
  rw [abs_of_nonneg h.1]
  linarith [h.2]

/-- The probability law constructed from the actual scaled packed process,
with the rate bound derived from the source compactness hypothesis. -/
def compactOccupationLaw {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (τ η : ℝ) : ProbabilityMeasure Configuration :=
  limitingOccupationLaw (CompactPaths.environment hR hL hw hc) τ η

theorem compactOccupationLaw_correlations {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    OccupationCorrelations (compactOccupationLaw hR hL hw hc τ η : Measure Configuration)
      (correctedKernel R w (η/τ)) := by
  let E := CompactPaths.environment hR hL hw hc
  have hew : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have h := limitingOccupationLaw_correlations E (bounded_goodRadius E) hτ hη
  simpa only [compactOccupationLaw, E, ← hew, CompactPaths.environment_rates] using h

                                                                     
                                                     
theorem existsUnique_occupationLaw {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∃! μ : Measure Configuration, IsProbabilityMeasure μ ∧
      OccupationCorrelations μ (correctedKernel R w (η/τ)) := by
  refine ⟨compactOccupationLaw hR hL hw hc τ η,
    ⟨inferInstance, compactOccupationLaw_correlations hR hL hw hc hτ hη⟩, ?_⟩
  intro ν hν
  let : IsProbabilityMeasure ν := hν.1
  exact occupationCorrelations_unique hν.2
    (compactOccupationLaw_correlations hR hL hw hc hτ hη)

/-- The limiting law depends on the ratio of the positive scaling parameters. -/
theorem compactOccupationLaw_eq_of_ratio {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    {τ η τ' η' : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hτ' : 0 < τ') (hη' : 0 < η')
    (hratio : η/τ = η'/τ') :
    compactOccupationLaw hR hL hw hc τ η = compactOccupationLaw hR hL hw hc τ' η' := by
  apply Subtype.ext
  apply occupationCorrelations_unique
    (μ := (compactOccupationLaw hR hL hw hc τ η : Measure Configuration))
    (ν := (compactOccupationLaw hR hL hw hc τ' η' : Measure Configuration))
    (compactOccupationLaw_correlations hR hL hw hc hτ hη)
  rw [hratio]
  exact compactOccupationLaw_correlations hR hL hw hc hτ' hη'

end KM.ScalingLimit
