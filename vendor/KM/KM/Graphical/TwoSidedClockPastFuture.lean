module

public import KM.Graphical.FutureFlowIndependence

/-! Separation of the complete negative half-clock field and the positive
past count traces from the positive future residual clocks. This retains
the information needed for arbitrary negative starting times. The actual
future flow is independent of this larger past information.

Local reuse: `ClockPastFuture.pastField_indep_residualField` supplies the
positive-channel clock law. The coordinate grouping argument follows its
checked product-clock proof, adding entire negative clocks only on the
past side. No independence of `FlowShift.futureSample` is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.TwoSidedClockPastFuture
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FutureFlowIndependence FlowShift

abbrev PastDatum (s : ℝ≥0) := (PastTime s → ℕ) × ClockSpace

/-- Positive channels contribute their observed prefix; negative channels
contribute their entire holding-time sequence. -/
def pastDatum (s : ℝ≥0) (k : Index) (w : ClockSpace) : PastDatum s :=
  if k.2.2 then (pastPath s w,defaultClock) else ((fun _ => 0),w)

/-- Only positive channels contribute a residual clock to the future. -/
def futureDatum (s : ℝ≥0) (k : Index) (w : ClockSpace) : PastDatum s :=
  if k.2.2 then ((fun _ => 0),residual s w) else ((fun _ => 0),defaultClock)

def pastInformation (s : ℝ≥0) (ω : Sample) (k : Index) : PastDatum s := pastDatum s k (ω k)

def positiveResidual (s : ℝ≥0) (ω : Sample) : PositiveSample :=
  fun k => residual s (ω (k.1,k.2,true))

theorem pastDatum_measurable (s : ℝ≥0) (k : Index) : Measurable (pastDatum s k) := by
  unfold pastDatum
  split_ifs
  · exact (pastPath_measurable s).prodMk measurable_const
  · exact measurable_const.prodMk measurable_id

theorem futureDatum_measurable (s : ℝ≥0) (k : Index) : Measurable (futureDatum s k) := by
  unfold futureDatum
  split_ifs
  · exact measurable_const.prodMk (residual_measurable s)
  · exact measurable_const

theorem pastInformation_measurable (s : ℝ≥0) : Measurable (pastInformation s) :=
  Measurable.of_eval fun k => (pastDatum_measurable s k).comp (measurable_pi_apply k)

theorem positiveResidual_measurable (s : ℝ≥0) : Measurable (positiveResidual s) :=
  Measurable.of_eval fun _ => (residual_measurable s).comp (measurable_pi_apply _)

private theorem bool_independent {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Bool → Ω → B}
    (hi : IndepFun (X true) (X false) μ) : iIndepFun X μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro K sets hsets
  by_cases ht : true ∈ K <;> by_cases hf : false ∈ K
  · have hk : K = Finset.univ := by ext b; cases b <;> simp [ht,hf]
    subst K
    have he : (⋂ i : Bool, X i ⁻¹' sets i) = X true ⁻¹' sets true ∩ X false ⁻¹' sets false := by
      ext ω
      simp [and_comm]
    simpa only [Finset.mem_univ,iInter_true,Fintype.prod_bool,he] using
      hi.measure_inter_preimage_eq_mul (sets true) (sets false)
        (hsets true (Finset.mem_univ _)) (hsets false (Finset.mem_univ _))
  · have hk : K = {true} := by ext b; cases b <;> simp [ht,hf]
    simp [hk]
  · have hk : K = {false} := by ext b; cases b <;> simp [ht,hf]
    simp [hk]
  · have hk : K = ∅ := by ext b; cases b <;> simp [ht,hf]
    simp [hk]

/-- Entire negative clocks and all positive past observations are jointly
independent of every true-half future residual clock. -/
theorem pastInformation_indep_positiveResidual (R : Rates) (s : ℝ≥0) :
    IndepFun (pastInformation s) (positiveResidual s) (law R) := by
  let X : Index → Bool → Sample → PastDatum s := fun k b ω =>
    if b then pastDatum s k (ω k) else futureDatum s k (ω k)
  have hm : ∀ k b, Measurable (X k b) := by
    intro k b
    cases b
    · exact (futureDatum_measurable s k).comp (measurable_pi_apply k)
    · exact (pastDatum_measurable s k).comp (measurable_pi_apply k)
  have hpair (k : Index) : IndepFun (X k true) (X k false) (law R) := by
    by_cases hk : k.2.2 = true
    · have hi := (pastField_indep_residualField R s).comp
        (measurable_pi_apply k) (measurable_pi_apply k)
      have hp := hi.comp
        ((measurable_id.prodMk measurable_const) : Measurable
          (fun p : PastTime s → ℕ => (p,defaultClock)))
        ((measurable_const.prodMk measurable_id) : Measurable
          (fun w : Space => ((fun _ : PastTime s => 0),w)))
      simpa [X, pastDatum, futureDatum, hk, Function.comp_def,
        pastField, residualField] using hp
    · simpa [X, futureDatum, hk] using
        (indepFun_const_right (fun ω : Sample => pastDatum s k (ω k))
          (((fun _ : PastTime s => 0),defaultClock)))
  have hi : iIndepFun (fun p : Index × Bool => X p.1 p.2) (law R) := by
    apply iIndepFun_uncurry' hm
    · exact (independent_clocks R).comp
        (fun k w (b : Bool) => if b then pastDatum s k w else futureDatum s k w)
        (fun k => measurable_pi_iff.mpr fun b => by
          cases b
          · exact futureDatum_measurable s k
          · exact pastDatum_measurable s k)
    · intro k
      exact bool_independent (hpair k)
  let A : Set (Index × Bool) := {p | p.2 = true}
  let C : Set (Index × Bool) := {p | p.2 = false}
  have hd : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Bool.noConfusion (hp.symm.trans hq)
  let L : (A → PastDatum s) → (Index → PastDatum s) := fun d k => d ⟨(k,true),rfl⟩
  let U : (C → PastDatum s) → PositiveSample :=
    fun d k => (d ⟨((k.1,k.2,true),false),rfl⟩).2
  have hL : Measurable L := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_snd.comp (measurable_pi_apply _)
  exact (hi.indepFun_set A C hd (fun p => hm p.1 p.2)).comp hL hU

/-- The actual whole shifted future flow is independent of the larger
past information, including all negative half-clocks. -/
theorem pastInformation_indep_futureFlow (E : BoundedPaths.Environment) (s : ℝ≥0) :
    IndepFun (pastInformation s) (shiftedPositiveFlowMap E.rates s) (law E.rates) := by
  have hi := (pastInformation_indep_positiveResidual E.rates s).comp measurable_id
    (positiveFactor_measurable E.rates)
  exact hi.congr Filter.EventuallyEq.rfl (ae_shifted_positive_factor E s)

end KM.Graphical.TwoSidedClockPastFuture
