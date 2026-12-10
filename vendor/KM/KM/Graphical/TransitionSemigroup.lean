module

public import KM.Graphical.FutureFlowIndependence
public import KM.Graphical.RandomMapComposition
public import KM.Graphical.PastFlowFactorization

/-! Probability algebra for actual graphical transitions. Random initial
sites measurable from the complete sampled past are evolved by the actual
independent future flow. No birth--death law is an input. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.TransitionSemigroup
open ClockPastFuture FlowShift FutureFlowIndependence PastFlowFactorization FiniteFlow InfiniteFlow

abbrev PastFieldSpace (s : ℝ≥0) := Index → PastTime s → ℕ

/-- The actual random endpoint map supplied by the graphical future. -/
def futureMap (R : Rates) (s t : ℝ≥0) (ω : Sample) (x : ℤ) : ℤ :=
  flow R s ((s : ℝ)+t) x ω

theorem futureMap_measurable (R : Rates) (s t : ℝ≥0) : Measurable (futureMap R s t) :=
  Measurable.of_eval fun x => flow_measurable R s ((s : ℝ)+t) x

/-- The complete sampled past is independent of the actual future
endpoint map, simultaneously over all integer starting sites. -/
theorem pastField_indep_futureMap (E : BoundedPaths.Environment) (s t : ℝ≥0) :
    IndepFun (pastField s) (futureMap E.rates s t) (law E.rates) := by
  let evaluate : (ℝ≥0 → ℝ≥0 → ℤ → ℤ) → (ℤ → ℤ) := fun F => F 0 t
  have hm : Measurable evaluate :=
    (measurable_pi_apply t).comp (measurable_pi_apply (0 : ℝ≥0))
  have hi := (pastField_indep_futureFlow E s).comp measurable_id hm
  apply hi.congr Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ω => by
    funext x
    change flow E.rates ((s : ℝ)+0) ((s : ℝ)+t) x ω =
      flow E.rates s ((s : ℝ)+t) x ω
    rw [add_zero]

/-- A deterministic starting site has the stationary graphical endpoint
law in the actual shifted future. -/
theorem futureMap_mass (E : BoundedPaths.Environment) (s t : ℝ≥0) (x y : ℤ) :
    law E.rates {ω | futureMap E.rates s t ω x = y} =
      SiegmundFlow.transition E.rates 0 t x {y} := by
  have he := congrArg (fun μ : Measure ℤ => μ {y}) (transition_from_zero E s.2 (t : ℝ) x)
  rw [SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton y)] at he
  exact he

/-- Actual graphical evolution from any past-measurable random initial
site is the countable mixture of deterministic-start graphical laws. -/
theorem random_start_mass (E : BoundedPaths.Environment) (s t : ℝ≥0)
    (Y : PastFieldSpace s → ℤ) (hY : Measurable Y) (y : ℤ) :
    law E.rates {ω | futureMap E.rates s t ω (Y (pastField s ω)) = y} =
      ∑' z : ℤ, law E.rates {ω | Y (pastField s ω) = z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  have hi := (pastField_indep_futureMap E s t).comp hY measurable_id
  have he := RandomMapComposition.endpoint_mass (law E.rates)
    (Y ∘ pastField s) (futureMap E.rates s t)
    (hY.comp (pastField_measurable s)) (futureMap_measurable E.rates s t) hi y
  simpa only [Function.comp_def,futureMap_mass E s t] using he

/-- The same actual random-start mixture remains valid after intersecting
with any measurable event of the complete sampled past. -/
theorem past_event_random_start_mass (E : BoundedPaths.Environment) (s t : ℝ≥0)
    (Y : PastFieldSpace s → ℤ) (hY : Measurable Y)
    (A : Set (PastFieldSpace s)) (hA : MeasurableSet A) (y : ℤ) :
    law E.rates {ω | pastField s ω ∈ A ∧
      futureMap E.rates s t ω (Y (pastField s ω)) = y} =
      ∑' z : ℤ, law E.rates {ω | pastField s ω ∈ A ∧ Y (pastField s ω) = z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  let B : ℤ → Set Sample := fun z =>
    {ω | pastField s ω ∈ A ∧ Y (pastField s ω) = z} ∩
      {ω | futureMap E.rates s t ω z = y}
  have hm : ∀ z, MeasurableSet (B z) := fun z =>
    ((hA.preimage (pastField_measurable s)).inter
      ((hY.comp (pastField_measurable s)) (measurableSet_singleton z))).inter
        (((measurable_pi_apply z).comp (futureMap_measurable E.rates s t)) (measurableSet_singleton y))
  have hd : Pairwise (fun z w : ℤ => Disjoint (B z) (B w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (hz.1.2.symm.trans hw.1.2)
  have he : {ω | pastField s ω ∈ A ∧ futureMap E.rates s t ω (Y (pastField s ω)) = y} =
      ⋃ z, B z := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,B,mem_inter_iff]
    constructor
    · rintro ⟨hA,hy⟩
      exact ⟨Y (pastField s ω),⟨hA,rfl⟩,hy⟩
    · rintro ⟨z,⟨hA,hz⟩,hy⟩
      exact ⟨hA,hz ▸ hy⟩
  rw [he,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  have hB : MeasurableSet {p : PastFieldSpace s | p ∈ A ∧ Y p = z} :=
    hA.inter (hY (measurableSet_singleton z))
  have hC : MeasurableSet {F : ℤ → ℤ | F z = y} :=
    measurableSet_eq_fun (measurable_pi_apply z) measurable_const
  have hi := (pastField_indep_futureMap E s t).measure_inter_preimage_eq_mul
    {p : PastFieldSpace s | p ∈ A ∧ Y p = z} {F : ℤ → ℤ | F z = y} hB hC
  simp only [preimage_ofPred_eq] at hi
  rw [show law E.rates (B z) = _ from hi,futureMap_mass E s t z y]

/-- A zero-duration graphical transition is exactly the initial Dirac law. -/
@[simp] theorem transition_same_time (R : Rates) (s : ℝ) (x : ℤ) :
    SiegmundFlow.transition R s s x = Measure.dirac x := by
  unfold SiegmundFlow.transition
  have he : flow R s s x = fun _ : Sample => x := funext fun ω => flow_same_time R s x ω
  rw [he,Measure.map_const,measure_univ,one_smul]

/-- Outside the reflecting half-line, every actual primal arrow fixes the
initial site. Negative sites therefore remain fixed even on bad samples. -/
theorem flow_fixes_negative (E : BoundedPaths.Environment) {x : ℤ} (hx : x < 0)
    (s t : ℝ) (ω : Sample) : flow E.rates s t x ω = x := by
  unfold flow finite siteFlow eventFlow eventPath
  apply FiniteArrows.run_fixes_negative _ _ hx
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have he' := (List.mem_filter.mp (List.mem_filter.mp he).1).1
  exact (events_halfLine E.rates E.positive E.halfLine _ s t ω he').1

/-- Graphical transitions at negative sites are Dirac laws; no artificial
boundary transition is inserted into the all-integer construction. -/
theorem transition_negative (E : BoundedPaths.Environment) {x : ℤ} (hx : x < 0) (s t : ℝ) :
    SiegmundFlow.transition E.rates s t x = Measure.dirac x := by
  unfold SiegmundFlow.transition
  have he : flow E.rates s t x = fun _ : Sample => x :=
    funext fun ω => flow_fixes_negative E hx s t ω
  rw [he,Measure.map_const,measure_univ,one_smul]

/-- The concrete past endpoint factor has exactly the actual graphical
endpoint distribution. -/
theorem endpointFactor_mass (E : BoundedPaths.Environment) (s : ℝ≥0) (x z : ℤ) :
    law E.rates {ω | endpointFactor E.rates s x (pastField s ω) = z} =
      SiegmundFlow.transition E.rates 0 s x {z} := by
  rw [SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton z)]
  apply measure_congr
  filter_upwards [ae_endpointFactor E s x] with ω hω
  exact congrArg (fun w : ℤ => w = z) hω

/-- Chapman--Kolmogorov for the actual infinite graphical endpoint laws.
Both durations may be zero, and initial/final sites range over all integers. -/
theorem chapman_kolmogorov (E : BoundedPaths.Environment) (s t : ℝ≥0) (x y : ℤ) :
    SiegmundFlow.transition E.rates 0 ((s : ℝ)+t) x {y} =
      ∑' z : ℤ, SiegmundFlow.transition E.rates 0 s x {z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  have he : {ω | futureMap E.rates s t ω (endpointFactor E.rates s x (pastField s ω)) = y}
      =ᵐ[law E.rates] {ω | flow E.rates 0 ((s : ℝ)+t) x ω = y} := by
    filter_upwards [ae_endpointFactor E s x,InfiniteFlow.ae_good E] with ω hY hg
    change (flow E.rates s ((s : ℝ)+t) (endpointFactor E.rates s x (pastField s ω)) ω = y) = _
    rw [hY]
    have hst : (s : ℝ) ≤ (s : ℝ)+(t : ℝ) := le_add_of_nonneg_right t.2
    have hc := flow_comp hg (s := (0 : ℝ)) (u := (s : ℝ)) (t := (s : ℝ)+(t : ℝ)) s.2 hst x
    exact congrArg (fun z : ℤ => z = y) hc.symm
  rw [SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton y)]
  calc
    _ = law E.rates {ω | futureMap E.rates s t ω (endpointFactor E.rates s x (pastField s ω)) = y} :=
      measure_congr he.symm
    _ = _ := random_start_mass E s t (endpointFactor E.rates s x)
      (endpointFactor_measurable E.rates s x) y
    _ = _ := by simp_rw [endpointFactor_mass E s x]

/-- The actual graphical Markov event formula against every measurable
event of the complete sampled past count field. -/
theorem sampled_past_markov_event (E : BoundedPaths.Environment) (s t : ℝ≥0)
    (x y : ℤ) (A : Set (PastFieldSpace s)) (hA : MeasurableSet A) :
    law E.rates {ω | pastField s ω ∈ A ∧ flow E.rates 0 ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law E.rates {ω | pastField s ω ∈ A ∧ flow E.rates 0 s x ω = z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  have he : {ω | pastField s ω ∈ A ∧
      futureMap E.rates s t ω (endpointFactor E.rates s x (pastField s ω)) = y}
      =ᵐ[law E.rates] {ω | pastField s ω ∈ A ∧ flow E.rates 0 ((s : ℝ)+t) x ω = y} := by
    filter_upwards [ae_endpointFactor E s x,InfiniteFlow.ae_good E] with ω hY hg
    change (_ ∧ flow E.rates s ((s : ℝ)+t) (endpointFactor E.rates s x (pastField s ω)) ω = y) = _
    rw [hY]
    have hst : (s : ℝ) ≤ (s : ℝ)+(t : ℝ) := le_add_of_nonneg_right t.2
    have hc := flow_comp hg (s := (0 : ℝ)) (u := (s : ℝ)) (t := (s : ℝ)+(t : ℝ)) s.2 hst x
    exact congrArg (fun z : ℤ => pastField s ω ∈ A ∧ z = y) hc.symm
  calc
    _ = law E.rates {ω | pastField s ω ∈ A ∧
        futureMap E.rates s t ω (endpointFactor E.rates s x (pastField s ω)) = y} := measure_congr he.symm
    _ = _ := past_event_random_start_mass E s t (endpointFactor E.rates s x)
      (endpointFactor_measurable E.rates s x) A hA y
    _ = _ := by
      apply tsum_congr
      intro z
      congr 1
      apply measure_congr
      filter_upwards [ae_endpointFactor E s x] with ω hω
      exact congrArg (fun w : ℤ => pastField s ω ∈ A ∧ w = z) hω

abbrev PastFlowSpace (s : ℝ≥0) := PastTime s → PastTime s → ℤ → ℤ

/-- Markov event factorization against the entire actual past flow
history, including the shared evolution of every initial site and time. -/
theorem past_flow_markov_event (E : BoundedPaths.Environment) (s t : ℝ≥0)
    (x y : ℤ) (H : Set (PastFlowSpace s)) (hH : MeasurableSet H) :
    law E.rates {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law E.rates {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 s x ω = z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  let A := (pastFactor E.rates s) ⁻¹' H
  have hA : MeasurableSet A := hH.preimage (pastFactor_measurable E.rates s)
  have he (z : ℤ) : {ω | pastField s ω ∈ A ∧ flow E.rates 0 s x ω = z}
      =ᵐ[law E.rates] {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 s x ω = z} := by
    filter_upwards [ae_pastFactor E s] with ω hω
    change (_ ∈ H ∧ _) = _
    rw [hω]
  have he' : {ω | pastField s ω ∈ A ∧ flow E.rates 0 ((s : ℝ)+t) x ω = y}
      =ᵐ[law E.rates] {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 ((s : ℝ)+t) x ω = y} := by
    filter_upwards [ae_pastFactor E s] with ω hω
    change (_ ∈ H ∧ _) = _
    rw [hω]
  rw [← measure_congr he',sampled_past_markov_event E s t x y A hA]
  apply tsum_congr
  intro z
  rw [measure_congr (he z)]

end KM.Graphical.TransitionSemigroup
