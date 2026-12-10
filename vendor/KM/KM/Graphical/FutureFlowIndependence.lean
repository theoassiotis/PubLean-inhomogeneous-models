module

public import KM.Graphical.ClockPastFuture
public import KM.Graphical.FlowShift

/-! Measurable separation of the actual positive-time flow from negative
half-clocks, and independence of its shifted future from the sampled
past count field. No birth--death marginal identification is assumed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.FutureFlowIndependence
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FiniteFlow InfiniteFlow

abbrev PositiveSample := (ℤ × Direction) → ClockSpace

/-- Retain exactly the positive-time channels. -/
def positivePart (ω : Sample) (k : ℤ × Direction) : ClockSpace := ω (k.1,k.2,true)

/-- An explicit measurable completion; unit-gap negative clocks add no
arrows at any nonnegative observation time. -/
def completePositive (ξ : PositiveSample) (k : Index) : ClockSpace :=
  if k.2.2 then ξ (k.1,k.2.1) else defaultClock

theorem positivePart_measurable : Measurable positivePart :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem completePositive_measurable : Measurable completePositive := by
  apply Measurable.of_eval
  intro k
  unfold completePositive
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Positive arrows depend only on the positive half-clock, including
its actual rate and good-clock erasure rule. -/
theorem positive_arrow_iff_general {R : Rates} {ω : Sample} {x : ℤ} {dir : Direction}
    {u : ℝ} (hu : 0 < u) : ArrowAt R ω x dir u ↔
      0 < channelRate R x dir ∧ GoodClock (ω (x,dir,true)) ∧
        ∃ n : ℕ, epoch (ω (x,dir,true)) (n+1) = u := by
  constructor
  · rintro ⟨b,n,hn⟩
    by_cases he : 0 < channelRate R x dir ∧ GoodClock (ω (x,dir,b))
    · rw [arrowTime,ite_eq_left he] at hn
      have ht := Option.some.inj hn
      cases b with
      | false =>
        have hp := epoch_pos he.2 n
        simp only [Bool.false_eq_true,↓reduceIte] at ht
        linarith
      | true => exact ⟨he.1,he.2,n,ht⟩
    · simp [arrowTime,he] at hn
  · rintro ⟨hr,hg,n,hn⟩
    exact ⟨true,n,by simp only [arrowTime,hr,hg,and_self,hn,↓reduceIte]⟩

theorem positive_arrow_congr {R : Rates} {ω ν : Sample} (he : positivePart ω = positivePart ν)
    {x : ℤ} {dir : Direction} {u : ℝ} (hu : 0 < u) :
    ArrowAt R ω x dir u ↔ ArrowAt R ν x dir u := by
  have hk : ω (x,dir,true) = ν (x,dir,true) := congrFun he (x,dir)
  rw [positive_arrow_iff_general hu,positive_arrow_iff_general hu,hk]

/-- Complete exhaustive finite drivers on a nonnegative-start window
ignore every negative half-clock. -/
theorem siteEvents_positive_congr {R : Rates} {ω ν : Sample} (hn : NoSimultaneous R ω)
    (he : positivePart ω = positivePart ν) (sites : Finset ℤ) {a b : ℝ} (ha : 0 ≤ a) :
    siteEvents R sites a b ω = siteEvents R sites a b ν := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he'
    exact ((mem_siteEvents_iff R sites a b ω e).mp he').2.2.2
  · intro e he'
    have hw := (mem_siteEvents_iff R sites a b ν e).mp he'
    exact (positive_arrow_congr he (ha.trans_lt hw.2.1)).mpr hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor <;> rintro ⟨hs,hat,hbt,har⟩
    · exact ⟨hs,hat,hbt,(positive_arrow_congr he (ha.trans_lt hat)).mp har⟩
    · exact ⟨hs,hat,hbt,(positive_arrow_congr he (ha.trans_lt hat)).mpr har⟩

theorem finite_positive_congr {R : Rates} {ω ν : Sample} (hn : NoSimultaneous R ω)
    (he : positivePart ω = positivePart ν) (sites : Finset ℤ) {a b : ℝ} (ha : 0 ≤ a) (x : ℤ) :
    finite R sites a b x ω = finite R sites a b x ν := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    siteEvents_positive_congr hn he sites ha]

/-- Every actual stabilized positive-window path ignores negative clocks;
only the reference sample needs the already-proved good graphical event. -/
theorem flow_positive_congr {R : Rates} {ω ν : Sample} (hg : InfiniteFlow.Good R ω)
    (he : positivePart ω = positivePart ν) {a b : ℝ} (ha : 0 ≤ a) (x : ℤ) :
    flow R a b x ω = flow R a b x ν := by
  symm
  apply flow_eq_of_eventually
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_box_eq_flow hg a b x)
  exact ⟨N,fun n hn => (finite_positive_congr hg.1 he (box n) ha x).symm.trans (hN n hn)⟩

/-- Explicit measurable future flow as a function of positive clocks only. -/
def positiveFactor (R : Rates) (ξ : PositiveSample) : ℝ≥0 → ℝ≥0 → ℤ → ℤ :=
  fun a b x => flow R a b x (completePositive ξ)

theorem positiveFactor_measurable (R : Rates) : Measurable (positiveFactor R) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun x =>
    (flow_measurable R a b x).comp completePositive_measurable

theorem positiveFactor_eq {R : Rates} {ω : Sample} (hg : InfiniteFlow.Good R ω) :
    positiveFactor R (positivePart ω) = positiveFlowMap R ω := by
  funext a b x
  symm
  apply flow_positive_congr hg (a := (a : ℝ)) ?_ a.2 x
  funext k
  simp only [positivePart,completePositive,↓reduceIte]

/-- Factor the shifted future through the actual positive residual clocks,
with no retained negative-clock coordinate in the factor's input. -/
theorem ae_shifted_positive_factor (E : BoundedPaths.Environment) (s : ℝ≥0) :
    ∀ᵐ ω ∂law E.rates,
      positiveFactor E.rates (positivePart (residualField s ω)) =
        shiftedPositiveFlowMap E.rates s ω := by
  have hg : ∀ᵐ ω ∂law E.rates, InfiniteFlow.Good E.rates (futureSample s ω) := by
    apply ae_of_ae_map (futureSample_measurable s).aemeasurable
    rw [map_futureSample E.rates (s := (s : ℝ)) s.2]
    exact InfiniteFlow.ae_good E
  filter_upwards [hg,ae_flow_translation E] with ω hω ht
  have he : positivePart (residualField s ω) = positivePart (futureSample s ω) := by
    funext k
    simp only [positivePart,residualField,futureSample,↓reduceIte]
  rw [he,positiveFactor_eq hω]
  funext a b x
  exact ht s a b s.2 a.2 x

/-- The complete actual future flow field after deterministic s is
independent of the full sampled past count field through s. -/
theorem pastField_indep_futureFlow (E : BoundedPaths.Environment) (s : ℝ≥0) :
    IndepFun (pastField s) (shiftedPositiveFlowMap E.rates s) (law E.rates) := by
  have hi := (pastField_indep_residualField E.rates s).comp measurable_id
    ((positiveFactor_measurable E.rates).comp positivePart_measurable)
  exact hi.congr Filter.EventuallyEq.rfl (ae_shifted_positive_factor E s)

end KM.Graphical.FutureFlowIndependence
