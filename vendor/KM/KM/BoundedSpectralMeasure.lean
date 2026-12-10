module

public import KM.JacobiSpectral
public import KM.CompactSpectralLimit
public import KM.CompactSpectralDeterminacy
public import KM.DualSpectralMeasure
public import KM.SpectralTransition

/-! Constructed spectral measures for the actual bounded reflecting half-line
chain. Finite Jacobi quadrature supplies every compact-limit premise. The
existence proof precedes the choice of a measure; compact determinacy then
proves uniqueness among all specified measures. The full unbounded source
`SpectralExistence` target remains separate. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KM.BoundedSpectralMeasure

def approximation (E : BoundedPaths.Environment) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨JacobiSpectral.measure E.rates N, inferInstance⟩

theorem exists_measure (E : BoundedPaths.Environment) :
    ∃ w : Measure ℝ, SpectralMeasureSpec E.rates w ∧ IsCompact w.support ∧
      w.support ⊆ Set.Icc 0 (3 * E.clock) := by
  apply CompactSpectralLimit.exists_spectralMeasure_of_approximations E.rates
    (3 * E.clock) (mul_nonneg (by norm_num) E.clock_pos.le) (approximation E)
  · intro N
    exact JacobiSpectral.measure_compl_Icc_eq_zero E N
  · intro i j
    filter_upwards [eventually_ge_atTop (max i j)] with N hN
    exact JacobiSpectral.integral_Q_product E.positive E.halfLine N i j
      ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)

/-- Selected only from the preceding proved existence theorem. -/
def measure (E : BoundedPaths.Environment) : Measure ℝ := (exists_measure E).choose

theorem specification (E : BoundedPaths.Environment) : SpectralMeasureSpec E.rates (measure E) :=
  (exists_measure E).choose_spec.1

instance measure_probability (E : BoundedPaths.Environment) : IsProbabilityMeasure (measure E) :=
  (specification E).1

theorem isCompact_support (E : BoundedPaths.Environment) : IsCompact (measure E).support :=
  (exists_measure E).choose_spec.2.1

theorem support_subset (E : BoundedPaths.Environment) :
    (measure E).support ⊆ Set.Icc 0 (3 * E.clock) := (exists_measure E).choose_spec.2.2

/-- Uniqueness is against all actual specified measures; the competitor's
compactness is derived by the checked moment determinacy theorem. -/
theorem unique (E : BoundedPaths.Environment) {w : Measure ℝ}
    (hw : SpectralMeasureSpec E.rates w) : w = measure E :=
  (spectralMeasure_eq_of_isCompact_support_left E.positive (specification E) hw
    (isCompact_support E)).symm

theorem existsUnique_measure (E : BoundedPaths.Environment) :
    ∃! w : Measure ℝ, SpectralMeasureSpec E.rates w :=
  ⟨measure E, specification E, fun _ hw => unique E hw⟩

theorem measure_eq_of_rates_eq (E F : BoundedPaths.Environment) (h : E.rates = F.rates) :
    measure E = measure F := by
  apply unique F
  rw [← h]
  exact specification E

def dualMeasure (E : BoundedPaths.Environment) : Measure ℝ :=
  dualSpectralMeasure E.rates (measure E)

theorem dual_specification (E : BoundedPaths.Environment) :
    SpectralMeasureSpec (dualRates E.rates) (dualMeasure E) :=
  spectralMeasureSpec_dualSpectralMeasure E.positive E.halfLine (specification E)

instance dualMeasure_probability (E : BoundedPaths.Environment) :
    IsProbabilityMeasure (dualMeasure E) := (dual_specification E).1

theorem isCompact_support_dualMeasure (E : BoundedPaths.Environment) :
    IsCompact (dualMeasure E).support :=
  isCompact_support_dualSpectralMeasure E.rates (measure E) (isCompact_support E)

def activeMeasure (E : BoundedPaths.Environment) (dual : Bool) : Measure ℝ :=
  if dual then dualMeasure E else measure E

theorem active_specification (E : BoundedPaths.Environment) (dual : Bool) :
    SpectralMeasureSpec (activeRates E.rates dual) (activeMeasure E dual) := by
  cases dual
  · exact specification E
  · exact dual_specification E

theorem isCompact_support_activeMeasure (E : BoundedPaths.Environment) (dual : Bool) :
    IsCompact (activeMeasure E dual).support := by
  cases dual
  · exact isCompact_support E
  · exact isCompact_support_dualMeasure E

/-- The source spectral representation, now with an actually constructed
measure and with no external orthogonality-measure premise. -/
theorem transition_eq_integral (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    transition E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m) =
      weight (activeRates E.rates dual) m *
        ∫ u, Real.exp (-t * u) * (Q E.rates dual n).eval u * (Q E.rates dual m).eval u
          ∂activeMeasure E dual :=
  SpectralTransition.transition_eq_integral E dual (active_specification E dual)
    (isCompact_support_activeMeasure E dual) t ht n m

end KM.BoundedSpectralMeasure
