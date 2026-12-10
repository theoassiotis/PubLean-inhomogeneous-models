module
public import KM.Graphical.NaturalDualFiniteLaw
public import KM.Graphical.DualBirthDeathLaw
/-! Direct forward graphical law of the bounded source killed dual,
including its cemetery. The dual is not assumed to be reflecting. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BoundedDualGraphicalLaw
open InfiniteFlow NaturalDualComparison NaturalDualFiniteLaw DualBirthDeathLaw

/-- Bounded source-dual channels have actual barriers even though their
positive wall death prevents `PositiveRates (dualRates E.rates)`. -/
theorem ae_good (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law (dualRates E.rates), Good (dualRates E.rates) ω := by
  filter_upwards [ae_noSimultaneous (dualRates E.rates),
    ae_hasBarriers (dualRates E.rates) (DualInfiniteFlow.dual_samplingRate_le E)] with ω hn hb
  exact ⟨hn,hb⟩

theorem flow_live_minimal (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law (dualRates E.rates) {ω | flow (dualRates E.rates) 0 t n ω=(m : ℤ)} =
      KM.transitionMass E.rates true t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m) := by
  let A : Set Sample := {ω | flow (dualRates E.rates) 0 t n ω=(m : ℤ)}
  let As : ℕ → Set Sample := fun B => {ω | finite (dualRates E.rates) (box B) 0 t n ω=(m : ℤ)}
  have hA : MeasurableSet A := (flow_measurable (dualRates E.rates) 0 t n) (measurableSet_singleton (m : ℤ))
  have hAs (B : ℕ) : MeasurableSet (As B) :=
    (finite_measurable (dualRates E.rates) (box B) 0 t n) (measurableSet_singleton (m : ℤ))
  have hae : ∀ᵐ ω ∂law (dualRates E.rates), ∀ᶠ B : ℕ in atTop, ω ∈ As B ↔ ω ∈ A := by
    filter_upwards [ae_good E] with ω hω
    filter_upwards [eventually_box_eq_flow hω 0 t n] with B hB
    change finite (dualRates E.rates) (box B) 0 t n ω=(m : ℤ) ↔ flow (dualRates E.rates) 0 t n ω=(m : ℤ)
    rw [hB]
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAs hae
  have he : (fun B : ℕ => ENNReal.ofReal (KM.finiteTransition E.rates true B t n m)) =ᶠ[atTop]
      (fun B => law (dualRates E.rates) (As B)) := by
    filter_upwards [eventually_ge_atTop (max n m)] with B hB
    exact finiteTransition_endpoint_mass E.rates E.positive E.halfLine B t ht n m
      ((le_max_left n m).trans hB) ((le_max_right n m).trans hB)
  have hsource := tendsto_atTop_iSup
    (BoundedRateLocalization.finiteTransition_mass_monotone E.positive E.halfLine true t ht n m)
  exact tendsto_nhds_unique (hlim.congr' he.symm) hsource

theorem transition_live_singleton (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    SiegmundFlow.transition (dualRates E.rates) 0 t n {(m : ℤ)} =
      endpointLaw E true t n {(m : ℤ)} := by
  rw [SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _),
    endpointLaw_live_singleton E true t ht n m]
  simp only [mem_singleton_iff]
  rw [flow_live_minimal E t ht n m]
  exact (FiniteBoxComparison.kernel_matches_minimal E true t ht n m).symm

theorem ae_flow_ge_cemetery (E : BoundedPaths.Environment) (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂law (dualRates E.rates), -1 ≤ flow (dualRates E.rates) 0 t n ω := by
  filter_upwards [ae_good E] with ω hω
  obtain ⟨B,hB⟩ := (eventually_box_eq_flow hω 0 t n).exists
  rw [← hB]
  exact finite_dual_ge_cemetery E.rates E.halfLine ω (box B) 0 t n (by omega)

theorem transition_Ici_below (E : BoundedPaths.Environment) (t : ℝ) (n : ℕ)
    (x : ℤ) (hx : x ≤ -1) :
    SiegmundFlow.transition (dualRates E.rates) 0 t n (Ici x)=1 := by
  rw [SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici]
  have hm : MeasurableSet {ω | flow (dualRates E.rates) 0 t n ω ∈ Ici x} :=
    (flow_measurable _ _ _ _) measurableSet_Ici
  have ha : ∀ᵐ ω ∂law (dualRates E.rates), flow (dualRates E.rates) 0 t n ω ∈ Ici x := by
    filter_upwards [ae_flow_ge_cemetery E t n] with ω hω
    exact hx.trans hω
  exact ((ae_iff_measure_eq hm.nullMeasurableSet).mp ha).trans (measure_univ)

/-- The complete direct source killed-dual forward flow distribution is
the actual bounded birth--death endpoint distribution, including −1. -/
theorem transition_eq_endpointLaw (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    SiegmundFlow.transition (dualRates E.rates) 0 t n = endpointLaw E true t n := by
  apply Measure.ext_of_Ici
  intro x
  by_cases hx : 0 ≤ x
  · rw [← Measure.tsum_indicator_apply_singleton _ (Ici x) measurableSet_Ici,
      ← Measure.tsum_indicator_apply_singleton _ (Ici x) measurableSet_Ici]
    apply tsum_congr
    intro z
    by_cases hz : z ∈ Ici x
    · have hz0 : 0 ≤ z := hx.trans hz
      obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      simp only [Set.indicator_of_mem hz]
      exact transition_live_singleton E t ht n m
    · simp [Set.indicator_of_notMem hz]
  · have hx' : x ≤ -1 := by omega
    rw [transition_Ici_below E t n x hx',endpointLaw_Ici_below E true t n x hx']

#print axioms ae_good
#print axioms flow_live_minimal
#print axioms transition_eq_endpointLaw
end KM.Graphical.BoundedDualGraphicalLaw
