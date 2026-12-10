module
public import KM.Graphical.BirthDeathPaths
public import KM.Graphical.FlowShift

                                                                            
                                                                         
                                                                           
                                                                    
                                                                               

                                                                          
                                                                            
                                                                          
                                                                           
                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.CoalescingBirthDeathFamily
open InfiniteFlow FlowShift PoissonSkeleton BirthDeathPaths

abbrev FlowSpace := ℝ → ℝ → ℤ → ℤ

/-- Read a relative nonnegative-time trajectory from the actual joint field. -/
def relativeProjection (s : ℝ≥0) (x : BoundedPaths.State) (F : FlowSpace)
    (t : ℝ≥0) : ℤ := F s ((s : ℝ) + t) (embed x)

theorem relativeProjection_measurable (s : ℝ≥0) (x : BoundedPaths.State) :
    Measurable (relativeProjection s x) := by
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply (embed x)).comp
    ((measurable_pi_apply ((s : ℝ) + t)).comp (measurable_pi_apply (s : ℝ)))

/-- The same trajectory read directly from the common sampled arrows. -/
def relativeTrajectory (R : Rates) (s : ℝ≥0) (x : BoundedPaths.State)
    (ω : Graphical.Sample) (t : ℝ≥0) : ℤ := flow R s ((s : ℝ) + t) (embed x) ω

theorem relativeTrajectory_measurable (R : Rates) (s : ℝ≥0) (x : BoundedPaths.State) :
    Measurable (relativeTrajectory R s x) :=
  Measurable.of_eval fun t => flow_measurable R s ((s : ℝ) + t) (embed x)

/-- Actual relative trajectory law under the shared driving probability. -/
def relativeTrajectoryLaw (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) : Measure PositivePath :=
  (law E.rates).map (relativeTrajectory E.rates s x)

instance relativeTrajectoryLaw_probability (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) : IsProbabilityMeasure (relativeTrajectoryLaw E s x) := by
  unfold relativeTrajectoryLaw
  infer_instance

/-- Every relative trajectory is a measurable coordinate of the actual
common joint flow law, with no new probability space inserted. -/
theorem relativeTrajectoryLaw_eq_flowLaw_map (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) :
    relativeTrajectoryLaw E s x = (flowLaw E.rates).map (relativeProjection s x) := by
  rw [flowLaw,Measure.map_map (relativeProjection_measurable s x) (flowMap_measurable E.rates)]
  rfl

private def positiveProjection (x : BoundedPaths.State)
    (F : ℝ≥0 → ℝ≥0 → ℤ → ℤ) (t : ℝ≥0) : ℤ := F 0 t (embed x)

private theorem positiveProjection_measurable (x : BoundedPaths.State) :
    Measurable (positiveProjection x) :=
  Measurable.of_eval fun t => (measurable_pi_apply (embed x)).comp
    ((measurable_pi_apply t).comp (measurable_pi_apply 0))

/-- Actual whole-field stationarity supplies whole relative-path stationarity,
not merely equality of one-time transition probabilities. -/
theorem relativeTrajectoryLaw_stationary (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) : relativeTrajectoryLaw E s x = graphLaw E x := by
  change (law E.rates).map (relativeTrajectory E.rates s x) = graphLaw E x
  calc
    _ = (law E.rates).map (positiveProjection x ∘ shiftedPositiveFlowMap E.rates s) := by
      congr 1
      funext ω t
      simp only [relativeTrajectory,Function.comp_def,positiveProjection,
        shiftedPositiveFlowMap,NNReal.coe_zero,add_zero]
    _ = ((law E.rates).map (shiftedPositiveFlowMap E.rates s)).map (positiveProjection x) :=
      (Measure.map_map (positiveProjection_measurable x)
        (shiftedPositiveFlowMap_measurable E.rates s)).symm
    _ = ((law E.rates).map (positiveFlowMap E.rates)).map (positiveProjection x) :=
      congrArg (fun μ : Measure (ℝ≥0 → ℝ≥0 → ℤ → ℤ) => μ.map (positiveProjection x))
        (positiveFlowMap_stationary E s.2)
    _ = (law E.rates).map (positiveProjection x ∘ positiveFlowMap E.rates) :=
      Measure.map_map (positiveProjection_measurable x) (positiveFlowMap_measurable E.rates)
    _ = _ := rfl

/-- The actual shared coalescing graphical family has the actual original
birth--death path law from every nonnegative deterministic start. -/
theorem relativeTrajectoryLaw_eq_birthDeath (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) :
    relativeTrajectoryLaw E s x = (BoundedPaths.pathLaw E false x).map embeddedProcess := by
  rw [relativeTrajectoryLaw_stationary,graphLaw_eq_restrict_pathLaw,pathLaw_eq]
  rfl

/-- The actual joint field's one-particle coordinate marginals are exactly
those of the constructed birth--death paths. -/
theorem flowLaw_relative_marginal (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) :
    (flowLaw E.rates).map (relativeProjection s x) =
      (BoundedPaths.pathLaw E false x).map embeddedProcess := by
  rw [← relativeTrajectoryLaw_eq_flowLaw_map]
  exact relativeTrajectoryLaw_eq_birthDeath E s x

/-- All finite observations of every nonnegative-start coordinate path have
the actual birth--death law, including arbitrary order, repeats and no points. -/
theorem relative_finiteObservationLaw (E : BoundedPaths.Environment) (s : ℝ≥0)
    (x : BoundedPaths.State) {n : ℕ} (times : Fin n → ℝ≥0) :
    (law E.rates).map (fun ω i => flow E.rates s ((s : ℝ) + times i) (embed x) ω) =
      (BoundedPaths.pathLaw E false x).map
        (fun ω i => embed (BoundedPaths.process (times i) ω)) := by
  have hm : Measurable (fun f : PositivePath => fun i : Fin n => f (times i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (times i)
  have h := congrArg (fun μ : Measure PositivePath => μ.map (fun f i => f (times i)))
    (relativeTrajectoryLaw_eq_birthDeath E s x)
  rw [relativeTrajectoryLaw,Measure.map_map hm (relativeTrajectory_measurable E.rates s x),
    Measure.map_map hm embeddedProcess_measurable] at h
  exact h

/-- All-real-time path regularity, order, flow composition and coalescence
hold on a single actual driving probability-one event. -/
theorem ae_coalescing_properties (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates,
      (∀ s x, IsCadlag (fun t => flow E.rates s t x ω)) ∧
      (∀ s t, Monotone (fun x => flow E.rates s t x ω)) ∧
      (∀ s x, flow E.rates s s x ω = x) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ x,
        flow E.rates s t x ω = flow E.rates u t (flow E.rates s u x ω) ω) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ x y,
        flow E.rates s u x ω = flow E.rates s u y ω →
          flow E.rates s t x ω = flow E.rates s t y ω) := by
  filter_upwards [InfiniteFlow.ae_good E] with ω hg
  exact ⟨flow_isCadlag hg,flow_monotone hg,fun s x => flow_same_time E.rates s x ω,
    fun s u t hsu hut x => flow_comp hg hsu hut x,
    fun s u t hsu hut x y hxy => flow_coalescence hg hsu hut hxy⟩

/-- Actual common coupling certificate. Every measure and process appearing
here has its constructed body; every property and marginal law is proved.
The family is coalescing, so no independence of its entire coordinates is
asserted. Birth--death path marginals are asserted only for starts s≥0. -/
theorem actual_coalescing_birthDeath_family (E : BoundedPaths.Environment) :
    IsProbabilityMeasure (law E.rates) ∧
    Measurable (flowMap E.rates) ∧
    IsProbabilityMeasure (flowLaw E.rates) ∧
    (∀ᵐ ω ∂law E.rates,
      (∀ s x, IsCadlag (fun t => flow E.rates s t x ω)) ∧
      (∀ s t, Monotone (fun x => flow E.rates s t x ω)) ∧
      (∀ s x, flow E.rates s s x ω = x) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ x,
        flow E.rates s t x ω = flow E.rates u t (flow E.rates s u x ω) ω) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ x y,
        flow E.rates s u x ω = flow E.rates s u y ω →
          flow E.rates s t x ω = flow E.rates s t y ω)) ∧
    (∀ (s : ℝ≥0) (x : BoundedPaths.State),
      (flowLaw E.rates).map (relativeProjection s x) =
        (BoundedPaths.pathLaw E false x).map embeddedProcess) :=
  ⟨inferInstance,flowMap_measurable E.rates,inferInstance,ae_coalescing_properties E,
    flowLaw_relative_marginal E⟩

#print axioms relativeTrajectoryLaw_eq_birthDeath
#print axioms flowLaw_relative_marginal
#print axioms ae_coalescing_properties
#print axioms actual_coalescing_birthDeath_family

end KM.Graphical.CoalescingBirthDeathFamily
