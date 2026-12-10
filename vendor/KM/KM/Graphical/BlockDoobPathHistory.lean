module

public import KM.Graphical.BlockFlowProbabilitySemigroup

/-! Mixed forward and backward observations of an actual joint clock
sample. A deterministic cut splits a prescribed closed history into past
and future tests of the independent clock fields. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobPathHistory

open InfiniteFlow NaturalProperFlow FullPastFlowFactorization
open BlockKernels BlockFlowProbability

/-- Observation maps for the two possible choices of direct clock law. -/
structure ClockSystem (α : Type*) (p q : ℕ) where
  rates : Rates
  backward : BackwardMap
  decode : Decoder
  x : α → Fin p → ℤ
  y : α → Fin q → ℤ

namespace ClockSystem

variable {α : Type*} {p q : ℕ} (C : ClockSystem α p q)

structure Good (ω : Sample) : Prop where
  decode_eq : ∀ s t : ℝ≥0, s ≤ t → ∀ y,
    C.decode (fun x => flow C.rates s t x ω) y = C.backward s t y ω
  forward_comp : ∀ s u t : ℝ≥0, s ≤ u → u ≤ t → ∀ x,
    flow C.rates s t x ω = flow C.rates u t (flow C.rates s u x ω) ω
  backward_comp : ∀ s u t : ℝ≥0, s ≤ u → u ≤ t → ∀ y,
    C.backward s t y ω = C.backward s u (C.backward u t y ω) ω

def interval (s t : ℝ≥0) (a b : α) : Set Sample :=
  event C.rates C.backward s t (C.x a) (C.x b) (C.y a) (C.y b)

theorem interval_measurable (hB : ∀ s t z, Measurable (C.backward s t z))
    (s t : ℝ≥0) (a b : α) : MeasurableSet (C.interval s t a b) :=
  event_measurable C.rates C.backward s t (hB s t) _ _ _ _

def cutMatches (T : ℝ≥0) (a b : α) (obs : ℝ≥0 × α) (ω : Sample) : Prop :=
  (∀ i, flow C.rates 0 obs.1 (C.x a i) ω = C.x obs.2 i) ∧
  ∀ j, C.backward obs.1 T (C.y b j) ω = C.y obs.2 j

def history (T : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) : Set Sample :=
  {ω | ω ∈ C.interval 0 T a b ∧ ∀ obs ∈ L, C.cutMatches T a b obs ω}

/-- The first entry is the latest specified physical observation. -/
def Valid : ℝ≥0 → List (ℝ≥0 × α) → Prop
  | _, [] => True
  | T, obs::L => obs.1 ≤ T ∧ Valid obs.1 L

theorem Valid.bounds (T : ℝ≥0) (L : List (ℝ≥0 × α)) (hL : Valid T L) :
    ∀ obs ∈ L, obs.1 ≤ T := by
  induction L generalizing T with
  | nil => simp
  | cons r L ih =>
    intro obs ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hL.1
    · exact (ih r.1 hL.2 obs ho).trans hL.1

private theorem measurable_set_list {Ω I : Type*} [MeasurableSpace Ω]
    (D : I → Set Ω) (hD : ∀ i, MeasurableSet (D i)) (L : List I) :
    MeasurableSet {ω | ∀ i ∈ L, ω ∈ D i} := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simpa only [List.forall_mem_cons, Set.ofPred_and, Set.ofPred_mem_eq] using (hD i).inter ih

theorem history_measurable (hB : ∀ s t z, Measurable (C.backward s t z))
    (T : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) : MeasurableSet (C.history T a b L) := by
  unfold history
  rw [Set.ofPred_and]
  apply (C.interval_measurable hB 0 T a b).inter
  apply measurable_set_list (fun obs => {ω | C.cutMatches T a b obs ω}) _ L
  intro obs
  simp only [cutMatches, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_eq_fun (flow_measurable _ _ _ _)
      measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_eq_fun (hB obs.1 T (C.y b j)) measurable_const)

private def pastTime (s r : ℝ≥0) : FullPastTime s := ⟨min (r : ℝ) s, min_le_right _ _⟩

private def pastIntervalTest (s : ℝ≥0) (a b : α) : Set (FullPastSpace s) :=
  {F | (∀ i, F (pastTime s 0) (pastTime s s) (C.x a i) = C.x b i) ∧
    ∀ j, C.decode (F (pastTime s 0) (pastTime s s)) (C.y b j) = C.y a j}

private def pastCutTest (s : ℝ≥0) (a b : α) (obs : ℝ≥0 × α) : Set (FullPastSpace s) :=
  {F | (∀ i, F (pastTime s 0) (pastTime s obs.1) (C.x a i) = C.x obs.2 i) ∧
    ∀ j, C.decode (F (pastTime s obs.1) (pastTime s s)) (C.y b j) = C.y obs.2 j}

private def pastHistoryTest (s : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) : Set (FullPastSpace s) :=
  C.pastIntervalTest s a b ∩ {F | ∀ obs ∈ L, F ∈ C.pastCutTest s a b obs}

private theorem pastEval_measurable (s r t : ℝ≥0) :
    Measurable (fun F : FullPastSpace s => F (pastTime s r) (pastTime s t)) :=
  (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem pastHistoryTest_measurable (hd : ∀ z, Measurable (fun F => C.decode F z))
    (s : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) : MeasurableSet (C.pastHistoryTest s a b L) := by
  refine MeasurableSet.inter ?_ (measurable_set_list (C.pastCutTest s a b) ?_ L)
  · simp only [pastIntervalTest, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply _).comp (pastEval_measurable s 0 s)) measurable_const).inter
        (MeasurableSet.iInter fun j => measurableSet_eq_fun
          ((hd (C.y b j)).comp (pastEval_measurable s 0 s)) measurable_const)
  · intro obs
    simp only [pastCutTest, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply _).comp (pastEval_measurable s 0 obs.1)) measurable_const).inter
        (MeasurableSet.iInter fun j => measurableSet_eq_fun
          ((hd (C.y b j)).comp (pastEval_measurable s obs.1 s)) measurable_const)

private theorem pastEval_eq (s r t : ℝ≥0) (hr : r ≤ s) (ht : t ≤ s) (ω : Sample) :
    fullPastFlowMap C.rates s ω (pastTime s r) (pastTime s t) =
      fun x => flow C.rates r t x ω := by
  funext x
  change flow C.rates (min (r : ℝ) s) (min (t : ℝ) s) x ω = _
  rw [min_eq_left (show (r : ℝ) ≤ s from hr), min_eq_left (show (t : ℝ) ≤ s from ht)]

private theorem pastHistoryTest_eq (s : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α))
    (hL : ∀ obs ∈ L, obs.1 ≤ s) {ω : Sample} (hg : C.Good ω) :
    fullPastFlowMap C.rates s ω ∈ C.pastHistoryTest s a b L ↔
      ω ∈ C.history s a b L := by
  simp only [pastHistoryTest, history, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr ?_ (forall_congr' fun obs => imp_congr_right fun hobs => ?_)
  · have hdec (y : ℤ) : C.decode (fun x => flow C.rates 0 s x ω) y = C.backward 0 s y ω := by
      simpa only [NNReal.coe_zero] using hg.decode_eq 0 s zero_le y
    simp only [pastIntervalTest, interval, event, Set.mem_ofPred_eq,
      C.pastEval_eq s 0 s zero_le le_rfl ω, NNReal.coe_zero,
      hdec]
  · simp only [pastCutTest, cutMatches, Set.mem_ofPred_eq,
      C.pastEval_eq s 0 obs.1 zero_le (hL obs hobs) ω,
      C.pastEval_eq s obs.1 s (hL obs hobs) le_rfl ω, NNReal.coe_zero,
      hg.decode_eq obs.1 s (hL obs hobs)]

private def futureIntervalTest (duration : ℝ≥0) (a b : α) :
    Set (ℝ≥0 → ℝ≥0 → ℤ → ℤ) :=
  {F | (∀ i, F 0 duration (C.x a i) = C.x b i) ∧
    ∀ j, C.decode (F 0 duration) (C.y b j) = C.y a j}

private theorem futureIntervalTest_measurable (hd : ∀ z, Measurable (fun F => C.decode F z))
    (duration : ℝ≥0) (a b : α) :
    MeasurableSet (C.futureIntervalTest duration a b) := by
  have he : Measurable (fun F : ℝ≥0 → ℝ≥0 → ℤ → ℤ => F 0 duration) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  simp only [futureIntervalTest, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_eq_fun ((measurable_pi_apply _).comp he)
      measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_eq_fun ((hd (C.y b j)).comp he) measurable_const)

private theorem futureIntervalTest_eq (s T : ℝ≥0) (hs : s ≤ T) (a b : α)
    {ω : Sample} (hg : C.Good ω) :
    FlowShift.shiftedPositiveFlowMap C.rates s ω ∈ C.futureIntervalTest (T-s) a b ↔
      ω ∈ C.interval s T a b := by
  have he : FlowShift.shiftedPositiveFlowMap C.rates s ω 0 (T-s) =
      fun x => flow C.rates s T x ω := by
    funext x
    change flow C.rates ((s : ℝ) + 0) ((s : ℝ)+(↑(T-s) : ℝ)) x ω = _
    rw [NNReal.coe_sub hs, add_zero, add_sub_cancel]
  simp only [futureIntervalTest, interval, event, Set.mem_ofPred_eq, he, hg.decode_eq s T hs]

/-- A fixed sequence of common-clock observations splits exactly at the
latest prescribed time. This is a pathwise equality on the good event. -/
theorem history_cons_iff {ω : Sample} (hg : C.Good ω) (T s : ℝ≥0) (hs : s ≤ T)
    (a b z : α) (L : List (ℝ≥0 × α)) (hL : ∀ obs ∈ L, obs.1 ≤ s) :
    ω ∈ C.history T a b ((s,z)::L) ↔ ω ∈ C.history s a z L ∩ C.interval s T z b := by
  have hf (x : ℤ) : flow C.rates 0 T x ω = flow C.rates s T (flow C.rates 0 s x ω) ω := by
    simpa only [NNReal.coe_zero] using hg.forward_comp 0 s T zero_le hs x
  have hb (y : ℤ) : C.backward 0 T y ω = C.backward 0 s (C.backward s T y ω) ω := by
    simpa only [NNReal.coe_zero] using hg.backward_comp 0 s T zero_le hs y
  simp only [history, interval, event, cutMatches, Set.mem_ofPred_eq, List.forall_mem_cons,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩, ⟨hxs,hys⟩, htail⟩
    refine ⟨⟨⟨hxs, fun j => ?_⟩, fun obs ho => ⟨(htail obs ho).1, fun j => ?_⟩⟩,
      ⟨fun i => ?_, hys⟩⟩
    · have h := hy j
      simpa only [NNReal.coe_zero, hb, hys j] using h
    · have h := (htail obs ho).2 j
      rwa [hg.backward_comp obs.1 s T (hL obs ho) hs, hys j] at h
    · have h := hx i
      simpa only [NNReal.coe_zero, hf, hxs i] using h
  · rintro ⟨⟨⟨hxs,hys⟩, htail⟩, ⟨hx,hy⟩⟩
    simp only [NNReal.coe_zero] at hxs hys
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ⟨hxs,hy⟩,
      fun obs ho => ⟨(htail obs ho).1, fun j => ?_⟩⟩
    · simp only [NNReal.coe_zero, hf, hxs i, hx i]
    · simp only [NNReal.coe_zero, hb, hy j, hys j]
    · rw [hg.backward_comp obs.1 s T (hL obs ho) hs, hy j]
      exact (htail obs ho).2 j

/-- Factorization of an actual mixed history and its final interval. -/
theorem history_step (hd : ∀ z, Measurable (fun F => C.decode F z))
    (hgood : ∀ᵐ ω ∂law C.rates, C.Good ω)
    (T s : ℝ≥0) (hs : s ≤ T) (a b z : α) (L : List (ℝ≥0 × α))
    (hL : ∀ obs ∈ L, obs.1 ≤ s) :
    law C.rates (C.history T a b ((s,z)::L)) =
      law C.rates (C.history s a z L) * law C.rates (C.interval s T z b) := by
  let P := C.pastHistoryTest s a z L
  let Q := C.futureIntervalTest (T-s) z b
  have hP : C.history s a z L =ᵐ[law C.rates] (fullPastFlowMap C.rates s) ⁻¹' P := by
    filter_upwards [hgood] with ω hg
    exact propext (C.pastHistoryTest_eq s a z L hL hg).symm
  have hQ : C.interval s T z b =ᵐ[law C.rates]
      (FlowShift.shiftedPositiveFlowMap C.rates s) ⁻¹' Q := by
    filter_upwards [hgood] with ω hg
    exact propext (C.futureIntervalTest_eq s T hs z b hg).symm
  have hfull : C.history T a b ((s,z)::L) =ᵐ[law C.rates]
      C.history s a z L ∩ C.interval s T z b := by
    filter_upwards [hgood] with ω hg
    exact propext (C.history_cons_iff hg T s hs a b z L hL)
  rw [measure_congr hfull, measure_congr (hP.inter hQ), measure_congr hP, measure_congr hQ]
  have hindep := NaturalClockFactorization.fullPastFlow_indep_futureFlow C.rates s
  exact hindep.measure_inter_preimage_eq_mul P Q (C.pastHistoryTest_measurable hd s a z L)
      (C.futureIntervalTest_measurable hd (T-s) z b)

def historyMass : ℝ≥0 → α → α → List (ℝ≥0 × α) → ℝ≥0∞
  | T, a, b, [] => law C.rates (C.interval 0 T a b)
  | T, a, b, (s,z)::L =>
    historyMass s a z L * law C.rates (C.interval s T z b)

theorem history_probability (hd : ∀ z, Measurable (fun F => C.decode F z))
    (hgood : ∀ᵐ ω ∂law C.rates, C.Good ω)
    (T : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) (hL : Valid T L) :
    law C.rates (C.history T a b L) = C.historyMass T a b L := by
  induction L generalizing T b with
  | nil => simp [history, historyMass]
  | cons obs L ih =>
    rcases obs with ⟨s,z⟩
    rw [C.history_step hd hgood T s hL.1 a b z L (Valid.bounds s L hL.2), ih s z hL.2]
    rfl

end ClockSystem

def upClock (R : Rates) (n : ℕ) : ClockSystem (UpState R n) (n+1) n :=
  ⟨R, DualInfiniteFlow.dualFlow R, NaturalDualBackwardFDD.thresholdCut,
    fun a => rowInt a.x, fun a => rowInt a.y⟩

def sameClock (R : Rates) (n : ℕ) : ClockSystem (SameState R n) n n :=
  ⟨dualRates R, DualInfimumInverse.backward R,
    fun F y => NaturalDualBackwardFDD.thresholdCut F (y-1)+1,
    fun a => rowInt a.x, fun a => rowInt a.y⟩

theorem upClock_measurable (R : Rates) (n : ℕ) (z : ℤ) :
    Measurable (fun F => (upClock R n).decode F z) :=
  NaturalDualBackwardFDD.thresholdCut_measurable z

theorem sameClock_measurable (R : Rates) (n : ℕ) (z : ℤ) :
    Measurable (fun F => (sameClock R n).decode F z) :=
  (NaturalDualBackwardFDD.thresholdCut_measurable (z-1)).add_const 1

theorem upClock_good (R : Rates) (hA : AdmissibleRates R) (n : ℕ) :
    ∀ᵐ ω ∂law R, (upClock R n).Good ω := by
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact ⟨fun s t hs => NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t s.2 hs,
    fun s _ _ hs ht => NaturalNonnegativeFlow.flow_comp hg.1 s.2 hs ht,
    fun s _ _ hs ht => NaturalInverseCut.dualFlow_comp hg s.2 hs ht⟩

theorem sameClock_good (R : Rates) (hA : AdmissibleRates R) (n : ℕ) :
    ∀ᵐ ω ∂law (dualRates R), (sameClock R n).Good ω := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
  exact ⟨fun s t hs y => congrArg (·+1)
      (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t s.2 hs (y-1)),
    fun s _ _ hs ht => NaturalNonnegativeFlow.flow_comp hg.1 s.2 hs ht,
    fun s _ _ hs ht => DualInfimumInverse.backward_comp hg s.2 hs ht⟩

#print axioms ClockSystem.history_step
#print axioms ClockSystem.history_probability
#print axioms upClock_good
#print axioms sameClock_good

end KM.Graphical.BlockDoobPathHistory
