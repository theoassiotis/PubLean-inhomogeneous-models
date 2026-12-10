module

public import KM.Graphical.TwoSidedClockPastFuture

/-! The entire nonpositive-time flow field is a measurable function of
the negative half-clocks. Combined with the proved two-sided clock split,
this gives independence from the actual future after every nonnegative
deterministic time. The endpoint convention remains (a,b], with no arrow
at time zero. No birth--death identification is used.

Local reuse: the finite actual-event extensionality and reference-good
stabilization used in `FutureFlowIndependence.flow_positive_congr` are
applied here to the opposite time half-line. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.NegativeFlowFactorization
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift
open FiniteArrows FiniteFlow InfiniteFlow FutureFlowIndependence TwoSidedClockPastFuture

def negativePart (ω : Sample) : PositiveSample := fun k => ω (k.1,k.2,false)

def completeNegative (ξ : PositiveSample) (k : Index) : ClockSpace :=
  if k.2.2 then defaultClock else ξ (k.1,k.2.1)

theorem negativePart_measurable : Measurable negativePart :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem completeNegative_measurable : Measurable completeNegative := by
  apply Measurable.of_eval
  intro k
  unfold completeNegative
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

theorem negative_arrow_iff {R : Rates} {ω : Sample} {x : ℤ} {dir : Direction}
    {u : ℝ} (hu : u < 0) : ArrowAt R ω x dir u ↔
      0 < channelRate R x dir ∧ GoodClock (ω (x,dir,false)) ∧
        ∃ n : ℕ, -epoch (ω (x,dir,false)) (n+1) = u := by
  constructor
  · rintro ⟨b,n,hn⟩
    by_cases he : 0 < channelRate R x dir ∧ GoodClock (ω (x,dir,b))
    · rw [arrowTime,ite_eq_left he] at hn
      have ht := Option.some.inj hn
      cases b with
      | false => exact ⟨he.1,he.2,n,ht⟩
      | true =>
        have hp := epoch_pos he.2 n
        simp only [↓reduceIte] at ht
        linarith
    · simp [arrowTime,he] at hn
  · rintro ⟨hr,hg,n,hn⟩
    exact ⟨false,n,by simp only [arrowTime,hr,hg,and_self,Bool.false_eq_true,↓reduceIte,hn]⟩

theorem nonpositive_arrow_congr {R : Rates} {ω ν : Sample}
    (he : negativePart ω = negativePart ν) {x : ℤ} {dir : Direction}
    {u : ℝ} (hu : u ≤ 0) : ArrowAt R ω x dir u ↔ ArrowAt R ν x dir u := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp only [no_arrow_at_zero, iff_self]
  · have hk : ω (x,dir,false) = ν (x,dir,false) := congrFun he (x,dir)
    rw [negative_arrow_iff h, negative_arrow_iff h, hk]

theorem siteEvents_negative_congr {R : Rates} {ω ν : Sample}
    (hn : NoSimultaneous R ω) (he : negativePart ω = negativePart ν)
    (sites : Finset ℤ) {a b : ℝ} (hb : b ≤ 0) :
    siteEvents R sites a b ω = siteEvents R sites a b ν := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he'
    exact ((mem_siteEvents_iff R sites a b ω e).mp he').2.2.2
  · intro e he'
    have hw := (mem_siteEvents_iff R sites a b ν e).mp he'
    exact (nonpositive_arrow_congr he (hw.2.2.1.trans hb)).mpr hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor <;> rintro ⟨hs,hat,hbt,har⟩
    · exact ⟨hs,hat,hbt,(nonpositive_arrow_congr he (hbt.trans hb)).mp har⟩
    · exact ⟨hs,hat,hbt,(nonpositive_arrow_congr he (hbt.trans hb)).mpr har⟩

theorem finite_negative_congr {R : Rates} {ω ν : Sample}
    (hn : NoSimultaneous R ω) (he : negativePart ω = negativePart ν)
    (sites : Finset ℤ) {a b : ℝ} (hb : b ≤ 0) (x : ℤ) :
    finite R sites a b x ω = finite R sites a b x ν := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    siteEvents_negative_congr hn he sites hb]

theorem flow_negative_congr {R : Rates} {ω ν : Sample} (hg : Good R ω)
    (he : negativePart ω = negativePart ν) {a b : ℝ} (hb : b ≤ 0) (x : ℤ) :
    flow R a b x ω = flow R a b x ν := by
  symm
  apply flow_eq_of_eventually
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_box_eq_flow hg a b x)
  exact ⟨N,fun n hn => (finite_negative_congr hg.1 he (box n) hb x).symm.trans (hN n hn)⟩

def negativeFlowMap (R : Rates) (ω : Sample) : ℝ≥0 → ℝ≥0 → ℤ → ℤ :=
  fun a b x => flow R (-(a : ℝ)) (-(b : ℝ)) x ω

def negativeFactor (R : Rates) (ξ : PositiveSample) : ℝ≥0 → ℝ≥0 → ℤ → ℤ :=
  negativeFlowMap R (completeNegative ξ)

theorem negativeFlowMap_measurable (R : Rates) : Measurable (negativeFlowMap R) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    flow_measurable R _ _ _

theorem negativeFactor_measurable (R : Rates) : Measurable (negativeFactor R) :=
  (negativeFlowMap_measurable R).comp completeNegative_measurable

theorem negativeFactor_eq {R : Rates} {ω : Sample} (hg : Good R ω) :
    negativeFactor R (negativePart ω) = negativeFlowMap R ω := by
  funext a b x
  symm
  apply flow_negative_congr hg (b := -(b : ℝ)) ?_ (neg_nonpos.mpr b.2) x
  funext k
  simp [negativePart,completeNegative]

def negativeFromPast (s : ℝ≥0) (T : Index → PastDatum s) : PositiveSample :=
  fun k => (T (k.1,k.2,false)).2

theorem negativeFromPast_measurable (s : ℝ≥0) : Measurable (negativeFromPast s) :=
  Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _)

@[simp] theorem negativeFromPast_pastInformation (s : ℝ≥0) (ω : Sample) :
    negativeFromPast s (pastInformation s ω) = negativePart ω := by
  funext k
  simp [negativeFromPast,pastInformation,pastDatum,negativePart]

/-- Independence for the entire actual nonpositive-time path field and
the entire future flow field after any nonnegative deterministic cutoff. -/
theorem negativeHistory_indep_futureFlow (E : BoundedPaths.Environment) (s : ℝ≥0) :
    IndepFun (negativeFlowMap E.rates) (shiftedPositiveFlowMap E.rates s) (law E.rates) := by
  have hi := (pastInformation_indep_futureFlow E s).comp
    ((negativeFactor_measurable E.rates).comp (negativeFromPast_measurable s)) measurable_id
  apply hi.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [InfiniteFlow.ae_good E] with ω hg
  simpa only [Function.comp_def,negativeFromPast_pastInformation] using negativeFactor_eq hg

end KM.Graphical.NegativeFlowFactorization
