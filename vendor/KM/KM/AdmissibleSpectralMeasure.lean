module

public import KM.SpectralConstruction
public import KM.Statements
public import KM.StieltjesMeasureUniqueness
public import KM.StieltjesResolventRecurrence

/-! The actual orthogonality probability of §6 is uniquely determined on
the entire natural half-line domain, including unbounded positive rates. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.AdmissibleSpectralMeasure

theorem measure_unique (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {μ ν : Measure ℝ}
    (hμ : SpectralMeasureSpec R μ) (hν : SpectralMeasureSpec R ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  exact StieltjesMeasureUniqueness.eq_of_resolvent_eq μ ν
    (StieltjesResolventRecurrence.ae_nonnegative hμ)
    (StieltjesResolventRecurrence.ae_nonnegative hν)
    (StieltjesResolventRecurrence.resolvent_eq R hA.1 hL
      (by simpa only [hL] using hA.2) hμ hν)

/-- The source's literal existence-and-determinacy target. -/
theorem spectralExistence : SpectralExistence := by
  intro R hL hA
  obtain ⟨w,hw⟩ := SpectralConstruction.exists_spectralMeasure hA.1 hL
  exact ⟨w, hw, fun _ hν => measure_unique R hL hA hν hw⟩

#print axioms spectralExistence
end KM.AdmissibleSpectralMeasure
