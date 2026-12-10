module
public import KM.Graphical.NaturalClockFactorization
public import KM.Graphical.NaturalNonnegativeFlow
public import KM.Graphical.NaturalDualNonnegativeFlow

/-! Deterministic-cut Markov event factorization against the entire actual
selected real-time flow history. Proofs use actual common-event composition
and actual clock-field past/future independence. No assumed Markov law or
endpoint-semigroup-only inference occurs. Natural positive-site starts are
nonnegative in time; negative-time selected history remains in the past field.

Port of the checked bounded event decomposition in FullPastFlowFactorization,
with its bounded inputs discharged by the new natural-flow constructions.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.NaturalFlowMarkov
open InfiniteFlow FullPastFlowFactorization

/-- The actual natural original flow has the Markov event factorization
against its complete selected flow history, not only finitely many past cuts. -/
theorem full_past_markov_event_of_good (R : Rates)
    (hae : ∀ᵐ ω ∂law R, NaturalNonnegativeFlow.NonnegativeGood R ω) (s t : ℝ≥0)
    (a : ℝ) (ha : 0 ≤ a) (has : a ≤ s) (x y : ℤ)
    (H : Set (FullPastSpace s)) (hH : MeasurableSet H) :
    law R {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law R {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a s x ω = z} *
        SiegmundFlow.transition R 0 t z {y} := by
  let B : ℤ → Set Sample := fun z =>
    {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a s x ω = z} ∩
      {ω | TransitionSemigroup.futureMap R s t ω z = y}
  have hm (z : ℤ) : MeasurableSet (B z) :=
    ((hH.preimage (fullPastFlowMap_measurable R s)).inter
      ((flow_measurable R a s x) (measurableSet_singleton z))).inter
        (((measurable_pi_apply z).comp (TransitionSemigroup.futureMap_measurable R s t))
          (measurableSet_singleton y))
  have hd : Pairwise (fun z w : ℤ => Disjoint (B z) (B w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (hz.1.2.symm.trans hw.1.2)
  have hunion : {ω | fullPastFlowMap R s ω ∈ H ∧
      TransitionSemigroup.futureMap R s t ω (flow R a s x ω) = y} = ⋃ z, B z := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,B,mem_inter_iff]
    constructor
    · rintro ⟨hH,hy⟩
      exact ⟨flow R a s x ω,⟨hH,rfl⟩,hy⟩
    · rintro ⟨z,⟨hH,hz⟩,hy⟩
      exact ⟨hH,hz ▸ hy⟩
  have he : {ω | fullPastFlowMap R s ω ∈ H ∧
      TransitionSemigroup.futureMap R s t ω (flow R a s x ω) = y}
      =ᵐ[law R] {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a ((s : ℝ)+t) x ω = y} := by
    filter_upwards [hae] with ω hg
    have hst : (s : ℝ) ≤ (s : ℝ)+(t : ℝ) := le_add_of_nonneg_right t.2
    have hc := NaturalNonnegativeFlow.flow_comp hg (s := a) (u := (s : ℝ)) (t := (s : ℝ)+(t : ℝ)) ha has hst x
    exact congrArg (fun z : ℤ => fullPastFlowMap R s ω ∈ H ∧ z = y) hc.symm
  rw [← measure_congr he,hunion,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  have hB : MeasurableSet {F : FullPastSpace s | F ∈ H ∧ F ⟨a,has⟩ ⟨s,le_rfl⟩ x = z} := by
    apply hH.inter
    exact measurableSet_eq_fun
      ((measurable_pi_apply x).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))) measurable_const
  have hC : MeasurableSet {G : ℤ → ℤ | G z = y} :=
    measurableSet_eq_fun (measurable_pi_apply z) measurable_const
  have hi := (NaturalClockFactorization.fullPastFlow_indep_futureMap R s t).measure_inter_preimage_eq_mul
    {F : FullPastSpace s | F ∈ H ∧ F ⟨a,has⟩ ⟨s,le_rfl⟩ x = z}
    {G : ℤ → ℤ | G z = y} hB hC
  simp only [preimage_ofPred_eq] at hi
  rw [show law R (B z) = _ from hi,NaturalClockFactorization.futureMap_mass R s t z y]
  rfl


/-- Actual original natural half-line flow, with its complete selected past. -/
theorem full_past_markov_event (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s t : ℝ≥0)
    (a : ℝ) (ha : 0 ≤ a) (has : a ≤ s) (x y : ℤ)
    (H : Set (FullPastSpace s)) (hH : MeasurableSet H) :
    law R {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law R {ω | fullPastFlowMap R s ω ∈ H ∧ flow R a s x ω = z} *
        SiegmundFlow.transition R 0 t z {y} :=
  full_past_markov_event_of_good R (NaturalNonnegativeFlow.ae_nonnegativeGood R hR hL hN)
    s t a ha has x y H hH

/-- Actual source killed dual, including its absorbing −1 endpoint. No
reflecting assumption or live conservation is imposed on the dual rates. -/
theorem full_past_dual_markov_event (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s t : ℝ≥0)
    (a : ℝ) (ha : 0 ≤ a) (has : a ≤ s) (x y : ℤ)
    (H : Set (FullPastSpace s)) (hH : MeasurableSet H) :
    law (dualRates R) {ω | fullPastFlowMap (dualRates R) s ω ∈ H ∧
      flow (dualRates R) a ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law (dualRates R) {ω | fullPastFlowMap (dualRates R) s ω ∈ H ∧
        flow (dualRates R) a s x ω = z} *
        SiegmundFlow.transition (dualRates R) 0 t z {y} :=
  full_past_markov_event_of_good (dualRates R)
    (NaturalDualNonnegativeFlow.ae_nonnegativeGood R hR hL hN) s t a ha has x y H hH

end KM.Graphical.NaturalFlowMarkov
