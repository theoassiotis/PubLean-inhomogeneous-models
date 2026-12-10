module

public import KM.Graphical.NegativeFlowFactorization
public import KM.Graphical.PastFlowFactorization
public import KM.Graphical.TransitionSemigroup

/-! Measurable factorization of the actual entire real-time flow history
through a nonnegative deterministic cutoff. Negative clocks are retained
in full, and positive clocks receive the explicit observed-prefix completion. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.FullPastFlowFactorization
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FiniteFlow InfiniteFlow
open FutureFlowIndependence PastFlowFactorization TwoSidedClockPastFuture NegativeFlowFactorization

/-- Measurable completion from the actual two-sided past information.
The complete negative holding-time sequences remain unchanged. -/
def pastCompletion (s : ℝ≥0) (T : Index → PastDatum s) (k : Index) : ClockSpace :=
  if k.2.2 then completedClock s (T k).1 else (T k).2

theorem pastCompletion_measurable (s : ℝ≥0) : Measurable (pastCompletion s) := by
  apply Measurable.of_eval
  intro k
  unfold pastCompletion
  split_ifs
  · exact (completedClock_measurable s).comp (measurable_fst.comp (measurable_pi_apply k))
  · exact measurable_snd.comp (measurable_pi_apply k)

/-- The corresponding completion applied directly to actual clock samples. -/
def fullPastSample (s : ℝ≥0) (ω : Sample) (k : Index) : ClockSpace :=
  if k.2.2 then prefixClock s (ω k) else ω k

theorem pastCompletion_pastInformation (s : ℝ≥0) {ω : Sample} (hω : ∀ k, GoodClock (ω k)) :
    pastCompletion s (pastInformation s ω) = fullPastSample s ω := by
  funext k
  cases hb : k.2.2
  · simp only [pastCompletion,pastInformation,pastDatum,fullPastSample,hb,Bool.false_eq_true,↓reduceIte]
  · simp only [pastCompletion,pastInformation,pastDatum,fullPastSample,hb,↓reduceIte]
    exact completedClock_pastPath s (hω k)

/-- The actual completion retains every arrow at or before the cutoff,
including all negative times and the endpoint conventions at zero and s. -/
theorem fullPastSample_arrow_iff {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hω : ∀ k, GoodClock (ω k)) {x : ℤ} {dir : Direction} {u : ℝ} (hu : u ≤ s) :
    ArrowAt R ω x dir u ↔ ArrowAt R (fullPastSample s ω) x dir u := by
  by_cases hp : 0 < u
  · have he : positivePart (prefixField s ω) = positivePart (fullPastSample s ω) := by
      funext k
      simp only [positivePart,prefixField,fullPastSample,↓reduceIte]
    exact (prefixField_arrow_iff s hω hp hu).trans (positive_arrow_congr he hp)
  · apply nonpositive_arrow_congr (u := u) ?_ (le_of_not_gt hp)
    funext k
    simp only [negativePart,fullPastSample,Bool.false_eq_true,↓reduceIte]

/-- Exhaustive finite drivers agree on every real past window, without
assuming the starting time is nonnegative. -/
theorem siteEvents_fullPastSample_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hn : NoSimultaneous R ω) (hω : ∀ k, GoodClock (ω k)) (sites : Finset ℤ)
    {a b : ℝ} (hb : b ≤ s) :
    siteEvents R sites a b ω = siteEvents R sites a b (fullPastSample s ω) := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he
    exact ((mem_siteEvents_iff R sites a b ω e).mp he).2.2.2
  · intro e he
    have hw := (mem_siteEvents_iff R sites a b (fullPastSample s ω) e).mp he
    exact (fullPastSample_arrow_iff s hω (hw.2.2.1.trans hb)).mpr hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor <;> rintro ⟨hs,hat,hbt,har⟩
    · exact ⟨hs,hat,hbt,(fullPastSample_arrow_iff s hω (hbt.trans hb)).mp har⟩
    · exact ⟨hs,hat,hbt,(fullPastSample_arrow_iff s hω (hbt.trans hb)).mpr har⟩

theorem flow_fullPastSample_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hg : InfiniteFlow.Good R ω) (hω : ∀ k, GoodClock (ω k))
    {a b : ℝ} (hb : b ≤ s) (x : ℤ) :
    flow R a b x ω = flow R a b x (fullPastSample s ω) := by
  symm
  apply flow_eq_of_eventually
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_box_eq_flow hg a b x)
  refine ⟨N,fun n hn => ?_⟩
  have he : finite R (box n) a b x ω = finite R (box n) a b x (fullPastSample s ω) := by
    rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
      siteEvents_fullPastSample_eq s hg.1 hω (box n) hb]
  exact he.symm.trans (hN n hn)

/-- All real observation times at or before the cutoff, unbounded below. -/
abbrev FullPastTime (s : ℝ≥0) := {t : ℝ // t ≤ s}
abbrev FullPastSpace (s : ℝ≥0) := FullPastTime s → FullPastTime s → ℤ → ℤ

def fullPastFlowMap (R : Rates) (s : ℝ≥0) (ω : Sample) (a b : FullPastTime s) (x : ℤ) : ℤ :=
  flow R a.1 b.1 x ω

def fullPastFactor (R : Rates) (s : ℝ≥0) (T : Index → PastDatum s)
    (a b : FullPastTime s) (x : ℤ) : ℤ := flow R a.1 b.1 x (pastCompletion s T)

theorem fullPastFlowMap_measurable (R : Rates) (s : ℝ≥0) : Measurable (fullPastFlowMap R s) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun x =>
    flow_measurable R a.1 b.1 x

theorem fullPastFactor_measurable (R : Rates) (s : ℝ≥0) : Measurable (fullPastFactor R s) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun x =>
    (flow_measurable R a.1 b.1 x).comp (pastCompletion_measurable s)

theorem ae_fullPastFactor (E : BoundedPaths.Environment) (s : ℝ≥0) :
    ∀ᵐ ω ∂law E.rates,
      fullPastFactor E.rates s (pastInformation s ω) = fullPastFlowMap E.rates s ω := by
  filter_upwards [InfiniteFlow.ae_good E,ae_all_good E.rates] with ω hg hω
  funext a b x
  change flow E.rates a.1 b.1 x (pastCompletion s (pastInformation s ω)) = _
  rw [pastCompletion_pastInformation s hω]
  exact (flow_fullPastSample_eq s hg hω b.2 x).symm

/-- The actual entire real-time history through s is independent of the
actual entire future flow after s. -/
theorem fullPastFlow_indep_futureFlow (E : BoundedPaths.Environment) (s : ℝ≥0) :
    IndepFun (fullPastFlowMap E.rates s) (shiftedPositiveFlowMap E.rates s) (law E.rates) := by
  have hi := (pastInformation_indep_futureFlow E s).comp
    (fullPastFactor_measurable E.rates s) measurable_id
  exact hi.congr (ae_fullPastFactor E s) Filter.EventuallyEq.rfl

/-- The same independence for the actual future endpoint map. -/
theorem fullPastFlow_indep_futureMap (E : BoundedPaths.Environment) (s t : ℝ≥0) :
    IndepFun (fullPastFlowMap E.rates s) (TransitionSemigroup.futureMap E.rates s t) (law E.rates) := by
  let evaluate : (ℝ≥0 → ℝ≥0 → ℤ → ℤ) → (ℤ → ℤ) := fun F => F 0 t
  have hm : Measurable evaluate :=
    (measurable_pi_apply t).comp (measurable_pi_apply (0 : ℝ≥0))
  have hi := (fullPastFlow_indep_futureFlow E s).comp measurable_id hm
  apply hi.congr Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ω => by
    funext x
    change flow E.rates ((s : ℝ)+0) ((s : ℝ)+t) x ω = flow E.rates s ((s : ℝ)+t) x ω
    rw [add_zero]

/-- Actual Markov event factorization against the entire real-time flow
history. The initial time a may be negative; the cutoff s is nonnegative.
All arrow endpoints and zero future durations retain their actual values. -/
theorem full_past_markov_event (E : BoundedPaths.Environment) (s t : ℝ≥0)
    (a : ℝ) (has : a ≤ s) (x y : ℤ) (H : Set (FullPastSpace s)) (hH : MeasurableSet H) :
    law E.rates {ω | fullPastFlowMap E.rates s ω ∈ H ∧ flow E.rates a ((s : ℝ)+t) x ω = y} =
      ∑' z : ℤ, law E.rates {ω | fullPastFlowMap E.rates s ω ∈ H ∧ flow E.rates a s x ω = z} *
        SiegmundFlow.transition E.rates 0 t z {y} := by
  let B : ℤ → Set Sample := fun z =>
    {ω | fullPastFlowMap E.rates s ω ∈ H ∧ flow E.rates a s x ω = z} ∩
      {ω | TransitionSemigroup.futureMap E.rates s t ω z = y}
  have hm (z : ℤ) : MeasurableSet (B z) :=
    ((hH.preimage (fullPastFlowMap_measurable E.rates s)).inter
      ((flow_measurable E.rates a s x) (measurableSet_singleton z))).inter
        (((measurable_pi_apply z).comp (TransitionSemigroup.futureMap_measurable E.rates s t))
          (measurableSet_singleton y))
  have hd : Pairwise (fun z w : ℤ => Disjoint (B z) (B w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (hz.1.2.symm.trans hw.1.2)
  have hunion : {ω | fullPastFlowMap E.rates s ω ∈ H ∧
      TransitionSemigroup.futureMap E.rates s t ω (flow E.rates a s x ω) = y} = ⋃ z, B z := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,B,mem_inter_iff]
    constructor
    · rintro ⟨hH,hy⟩
      exact ⟨flow E.rates a s x ω,⟨hH,rfl⟩,hy⟩
    · rintro ⟨z,⟨hH,hz⟩,hy⟩
      exact ⟨hH,hz ▸ hy⟩
  have he : {ω | fullPastFlowMap E.rates s ω ∈ H ∧
      TransitionSemigroup.futureMap E.rates s t ω (flow E.rates a s x ω) = y}
      =ᵐ[law E.rates] {ω | fullPastFlowMap E.rates s ω ∈ H ∧ flow E.rates a ((s : ℝ)+t) x ω = y} := by
    filter_upwards [InfiniteFlow.ae_good E] with ω hg
    have hst : (s : ℝ) ≤ (s : ℝ)+(t : ℝ) := le_add_of_nonneg_right t.2
    have hc := flow_comp hg (s := a) (u := (s : ℝ)) (t := (s : ℝ)+(t : ℝ)) has hst x
    exact congrArg (fun z : ℤ => fullPastFlowMap E.rates s ω ∈ H ∧ z = y) hc.symm
  rw [← measure_congr he,hunion,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  have hB : MeasurableSet {F : FullPastSpace s | F ∈ H ∧ F ⟨a,has⟩ ⟨s,le_rfl⟩ x = z} := by
    apply hH.inter
    exact measurableSet_eq_fun
      ((measurable_pi_apply x).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))) measurable_const
  have hC : MeasurableSet {G : ℤ → ℤ | G z = y} :=
    measurableSet_eq_fun (measurable_pi_apply z) measurable_const
  have hi := (fullPastFlow_indep_futureMap E s t).measure_inter_preimage_eq_mul
    {F : FullPastSpace s | F ∈ H ∧ F ⟨a,has⟩ ⟨s,le_rfl⟩ x = z}
    {G : ℤ → ℤ | G z = y} hB hC
  simp only [preimage_ofPred_eq] at hi
  rw [show law E.rates (B z) = _ from hi,TransitionSemigroup.futureMap_mass E s t z y]
  rfl

end KM.Graphical.FullPastFlowFactorization
