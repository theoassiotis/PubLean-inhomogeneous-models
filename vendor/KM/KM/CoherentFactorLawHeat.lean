module

public import KM.CoherentFactorLawSource
public import KM.MultilevelCanonicalGibbs
public import KM.BoundedAdmissibility

/-! With an empty factor list the coherent array law is the fixed-time
law of the actual compact packed alternating process. Its two families of
finite cylinders agree through the actual heat top Gibbs laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ENNReal
namespace KM.CoherentFactorLaw

/-- The no-factor case of the same parameter carrier. -/
def heatParameters (R : Rates) (t : ℝ) (ht : 0 ≤ t) : Parameters R where
  time := t
  time_nonneg := ht
  factors := []
  factor_nonneg := fun _ ha => (List.not_mem_nil ha).elim
  factor_dominates := fun _ ha => (List.not_mem_nil ha).elim

theorem heat_multiplier (R : Rates) (t : ℝ) (ht : 0 ≤ t) :
    multiplier (heatParameters R t ht) = fun x => Real.exp (-t*x) := by
  funext x
  simp [multiplier_apply, heatParameters]

theorem heat_top_eq_canonical (E : BoundedPaths.Environment)
    {w : Measure ℝ} (hw : SpectralMeasureSpec E.rates w)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    top E.halfLine E.admissibleRates hw (heatParameters E.rates t ht) dual n =
      CanonicalGibbsLaw.top E dual n t ht := by
  apply PMF.ext
  intro y
  rw [top_apply, heat_multiplier,
    CoherentSpectralMass.heatMass_eq_doobKernel E.admissibleRates E.halfLine hw dual n t ht,
    CanonicalGibbsLaw.top_apply]
  rfl

/-- The factor-law heat specialization agrees with the constructed
bounded packed alternating fixed-time law, for any actual spectral
specification of the same rates. -/
theorem heat_arrayMeasure_eq_fixedTimeLaw (E : BoundedPaths.Environment)
    {w : Measure ℝ} (hw : SpectralMeasureSpec E.rates w) (t : ℝ) (ht : 0 ≤ t) :
    arrayMeasure E.halfLine E.admissibleRates hw (heatParameters E.rates t ht) =
      InfiniteAlternating.fixedTimeLaw E t := by
  let P := heatParameters E.rates t ht
  symm
  change InfiniteAlternating.fixedTimeLaw E t =
    arrayMeasure E.halfLine E.admissibleRates hw P
  apply lawSpec_unique E.halfLine E.admissibleRates hw P
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [ae_iff]
    exact InfiniteAlternating.fixedTimeLaw_admissible E t
  · intro n x
    rw [MultilevelCanonicalGibbs.infinite_original_marginal E n t ht]
    have h : original E.halfLine E.admissibleRates hw P n =
        CanonicalGibbsLaw.original E n t ht := by
      rw [original, CanonicalGibbsLaw.original, heat_top_eq_canonical E hw false n t ht]
    rw [← h, original_apply]
  · intro n x
    rw [MultilevelCanonicalGibbs.infinite_dual_marginal E n t ht]
    have h : dual E.halfLine E.admissibleRates hw P n =
        CanonicalGibbsLaw.dual E n t ht := by
      rw [dual, CanonicalGibbsLaw.dual, heat_top_eq_canonical E hw true n t ht]
    rw [← h, dual_apply]

theorem arrayMeasure_eq_fixedTimeLaw_of_no_factors (E : BoundedPaths.Environment)
    {w : Measure ℝ} (hw : SpectralMeasureSpec E.rates w)
    (P : Parameters E.rates) (hP : P.factors = []) :
    arrayMeasure E.halfLine E.admissibleRates hw P =
      InfiniteAlternating.fixedTimeLaw E P.time := by
  cases P with
  | mk t ht factors hnonneg hdom =>
    change factors = [] at hP
    subst factors
    exact heat_arrayMeasure_eq_fixedTimeLaw E hw t ht

/-- The compact spectral specialization through the actual process used
in Theorem 1.3. -/
theorem compactHeat_eq_fixedTimeLaw {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t) :
    arrayMeasure hL hA hw (heatParameters R t ht) =
      InfiniteAlternating.fixedTimeLaw (CompactPaths.environment hA.1 hL hw hc) t :=
  heat_arrayMeasure_eq_fixedTimeLaw (CompactPaths.environment hA.1 hL hw hc) hw t ht

#print axioms heat_top_eq_canonical
#print axioms heat_arrayMeasure_eq_fixedTimeLaw
#print axioms arrayMeasure_eq_fixedTimeLaw_of_no_factors
#print axioms compactHeat_eq_fixedTimeLaw
end KM.CoherentFactorLaw
