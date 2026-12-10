module
public import KM.Graphical.NaturalFlowStationarity
public import KM.Graphical.FullPastFlowFactorization

                                                                           
                                                                         
                                                                      
                                                                        
                                                                           
                                                                     

                                                       
                                                                              
                                                                            
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.NaturalClockFactorization
open InfiniteFlow FlowShift ClockRenewal FutureFlowIndependence ClockPastFuture
  TwoSidedClockPastFuture FullPastFlowFactorization NaturalFlowStationarity

/-- Positive-window total flows ignore negative half-clocks without any
boundedness or stabilization assumption. -/
theorem flow_positive_congr {R : Rates} {ω ν : Sample} (hn : NoSimultaneous R ω)
    (he : positivePart ω=positivePart ν) {a b : ℝ} (ha : 0 ≤ a) (x : ℤ) :
    flow R a b x ω=flow R a b x ν :=
  flow_congr_finite fun N => finite_positive_congr hn he (box N) ha x

theorem positiveFactor_eq {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω) :
    positiveFactor R (positivePart ω)=positiveFlowMap R ω := by
  funext a b x
  symm
  apply flow_positive_congr hn (a := (a : ℝ)) ?_ a.2 x
  funext k
  simp only [positivePart,completePositive,↓reduceIte]

/-- The future field factors through positive residual clocks only. The
retained negative clocks of futureSample are absent from the factor input. -/
theorem ae_shifted_positive_factor (R : Rates) (s : ℝ≥0) :
    ∀ᵐ ω ∂law R, positiveFactor R (positivePart (residualField s ω))=
      shiftedPositiveFlowMap R s ω := by
  have ha : ∀ᵐ ω ∂law R, NoSimultaneous R (futureSample s ω) := by
    apply ae_of_ae_map (futureSample_measurable s).aemeasurable
    rw [map_futureSample R (s := (s : ℝ)) s.2]
    exact ae_noSimultaneous R
  filter_upwards [ha,NaturalFlowStationarity.ae_flow_translation R] with ω hn he
  have hp : positivePart (residualField s ω)=positivePart (futureSample s ω) := by
    funext k
    simp only [positivePart,residualField,futureSample,↓reduceIte]
  rw [hp,positiveFactor_eq hn]
  funext a b x
  exact he s a b s.2 a.2 x

/-- This includes the entire negative half-clock field in the past input. -/
theorem pastInformation_indep_futureFlow (R : Rates) (s : ℝ≥0) :
    IndepFun (pastInformation s) (shiftedPositiveFlowMap R s) (law R) := by
  have hi := (pastInformation_indep_positiveResidual R s).comp measurable_id
    (positiveFactor_measurable R)
  exact hi.congr Filter.EventuallyEq.rfl (ae_shifted_positive_factor R s)

/-- The actual total selected flow on every past window is a function of
the retained past clocks alone, including arbitrary negative start times. -/
theorem flow_fullPastSample_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hn : NoSimultaneous R ω) (hg : ∀ k, DetStructures.Path.Clock.GoodClock (ω k))
    {a b : ℝ} (hb : b ≤ s) (x : ℤ) :
    flow R a b x ω=flow R a b x (fullPastSample s ω) := by
  apply flow_congr_finite
  intro N
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    siteEvents_fullPastSample_eq s hn hg (box N) hb]

theorem ae_fullPastFactor (R : Rates) (s : ℝ≥0) :
    ∀ᵐ ω ∂law R, fullPastFactor R s (pastInformation s ω)=fullPastFlowMap R s ω := by
  filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hg
  funext a b x
  change flow R a.1 b.1 x (pastCompletion s (pastInformation s ω))=_
  rw [pastCompletion_pastInformation s hg]
  exact (flow_fullPastSample_eq s hn hg b.2 x).symm

/-- Entire real-time selected history through s is independent of the
entire future selected field. No properness of that history is assumed. -/
theorem fullPastFlow_indep_futureFlow (R : Rates) (s : ℝ≥0) :
    IndepFun (fullPastFlowMap R s) (shiftedPositiveFlowMap R s) (law R) := by
  have hi := (pastInformation_indep_futureFlow R s).comp
    (fullPastFactor_measurable R s) measurable_id
  exact hi.congr (ae_fullPastFactor R s) Filter.EventuallyEq.rfl

theorem fullPastFlow_indep_futureMap (R : Rates) (s t : ℝ≥0) :
    IndepFun (fullPastFlowMap R s) (TransitionSemigroup.futureMap R s t) (law R) := by
  let evaluate : (ℝ≥0 → ℝ≥0 → ℤ → ℤ) → (ℤ → ℤ) := fun F => F 0 t
  have hm : Measurable evaluate :=
    (measurable_pi_apply t).comp (measurable_pi_apply (0 : ℝ≥0))
  have hi := (fullPastFlow_indep_futureFlow R s).comp measurable_id hm
  apply hi.congr Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ω => by
    funext x
    change flow R ((s : ℝ)+0) ((s : ℝ)+t) x ω=flow R s ((s : ℝ)+t) x ω
    rw [add_zero]

/-- Actual future endpoint distribution is the zero-start law, for every
rate array. This assertion alone does not identify a minimal source kernel. -/
theorem futureMap_mass (R : Rates) (s t : ℝ≥0) (x y : ℤ) :
    law R {ω | TransitionSemigroup.futureMap R s t ω x=y}=
      SiegmundFlow.transition R 0 t x {y} := by
  let f : Sample → ℤ := fun ω => TransitionSemigroup.futureMap R s t ω x
  have hm : Measurable f := flow_measurable R s ((s : ℝ)+t) x
  have he : (flow R 0 t x ∘ futureSample s) =ᵐ[law R] f := by
    filter_upwards [NaturalFlowStationarity.ae_flow_translation R] with ω hω
    simpa only [f,Function.comp_def,TransitionSemigroup.futureMap,add_zero] using
      hω s 0 t s.2 le_rfl x
  have hmeasure : (law R).map f=SiegmundFlow.transition R 0 t x := by
    calc
      _ = (law R).map (flow R 0 t x ∘ futureSample s) := Measure.map_congr he.symm
      _ = ((law R).map (futureSample s)).map (flow R 0 t x) :=
        (Measure.map_map (flow_measurable R 0 t x) (futureSample_measurable s)).symm
      _ = (law R).map (flow R 0 t x) :=
        congrArg (fun μ : Measure Sample => μ.map (flow R 0 t x)) (map_futureSample R s.2)
      _ = _ := rfl
  calc
    _ = ((law R).map f) {y} := (Measure.map_apply hm (measurableSet_singleton y)).symm
    _ = _ := congrArg (fun μ : Measure ℤ => μ {y}) hmeasure

end KM.Graphical.NaturalClockFactorization
