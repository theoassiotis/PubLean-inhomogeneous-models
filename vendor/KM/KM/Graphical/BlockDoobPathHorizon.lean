module

public import KM.Graphical.BlockDoobPathGeometry
public import KM.Graphical.BlockDoobPathWeights
public import KM.DoobUnitPathChain

/-! The actual closed-horizon normalized two-level law. Each terminal pair
restricts the one shared clock sample to its joint event. Its finite
observations are evaluated on that same sample before the terminal
measure weights are summed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open AdmissibleDoobHorizon (Eigenfunction)

abbrev Segment (α : Type*) [TopologicalSpace (Option α)] := PathSpace.Space (Option α)

def listCylinder {α : Type*} [TopologicalSpace (Option α)] (L : List (ℝ≥0 × α)) :
    Set (Segment α) :=
  {f | ∀ obs ∈ L, PathSpace.eval (obs.1 : ℝ) f = some obs.2}

theorem listCylinder_measurable {α : Type*} [TopologicalSpace (Option α)]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    (L : List (ℝ≥0 × α)) : MeasurableSet (listCylinder L) := by
  induction L with
  | nil => simp [listCylinder]
  | cons o L ih =>
    simp only [listCylinder, List.forall_mem_cons, Set.ofPred_and]
    exact ((measurableSet_singleton (some o.2)).preimage (PathSpace.measurable_eval _)).inter ih

namespace ClockSystem

variable {α : Type*} {p q : ℕ} (C : ClockSystem α p q)
variable [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]

/-- A measure on genuine càdlàg paths obtained by summing the weighted
pushforwards of the individual terminal-event restrictions. -/
def horizon (w : α → ℝ) (c : ℝ) (T : ℝ≥0) (a : α)
    (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω)) :
    Measure (Segment α) :=
  Measure.sum fun b : α => durationWeight w c T a b •
    (((law C.rates).restrict (C.interval 0 T a b)).map (C.pathMap T a b (hc b)))

theorem horizon_apply (w : α → ℝ) (c : ℝ) (hB : ∀ s t y, Measurable (C.backward s t y))
    (T : ℝ≥0) (a : α)
    (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (D : Set (Segment α)) (hD : MeasurableSet D) :
    C.horizon w c T a hc D = ∑' b, durationWeight w c T a b *
      law C.rates ((C.pathMap T a b (hc b)) ⁻¹' D ∩ C.interval 0 T a b) := by
  rw [horizon, Measure.sum_apply _ hD]
  apply tsum_congr
  intro b
  have hm := C.pathMap_measurable hB T a b (hc b)
  rw [Measure.smul_apply, Measure.map_apply hm hD, Measure.restrict_apply (hm hD)]
  rfl

theorem horizon_history (w : α → ℝ) (c : ℝ) (hB : ∀ s t y, Measurable (C.backward s t y))
    [MeasurableSingletonClass (Option α)] (hinj : Function.Injective C.encode)
    (T : ℝ≥0) (a : α)
    (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (L : List (ℝ≥0 × α)) (hL : Valid T L) :
    C.horizon w c T a hc (listCylinder L) =
      ∑' b, durationWeight w c T a b * law C.rates (C.history T a b L) := by
  rw [C.horizon_apply w c hB T a hc _ (listCylinder_measurable L)]
  apply tsum_congr
  intro b
  congr 1
  apply measure_congr
  filter_upwards [C.pathMap_ae_eq T a b (hc b)] with ω he
  apply propext
  change (∀ obs ∈ L, PathSpace.eval (obs.1 : ℝ) (C.pathMap T a b (hc b) ω) = some obs.2) ∧
      ω ∈ C.interval 0 T a b ↔
    ω ∈ C.interval 0 T a b ∧ ∀ obs ∈ L, C.cutMatches T a b obs ω
  simp only [PathSpace.eval, he, and_comm (b := ω ∈ C.interval 0 T a b)]
  apply and_congr_right
  intro _
  apply forall_congr'
  rintro ⟨s,z⟩
  apply imp_congr_right
  intro hm
  exact C.observe_eq_some_iff hinj T s (Valid.bounds T L hL (s,z) hm) a b z ω

/-- The normalized horizon observation law is the product of stochastic
kernel steps on the finite ordered list, with the end state summed out. -/
theorem horizon_observations (w : α → ℝ) (hw : ∀ a, 0 < w a) (c : ℝ)
    (hB : ∀ s t y, Measurable (C.backward s t y))
    [MeasurableSingletonClass (Option α)] (hinj : Function.Injective C.encode)
    (hd : ∀ z, Measurable (fun F => C.decode F z)) (hgood : ∀ᵐ ω ∂law C.rates, C.Good ω)
    (K : ℝ≥0 → α → α → ℝ≥0∞) (hK : ∀ t x, ∑' y, K t x y = 1)
    (hInterval : ∀ s t : ℝ≥0, s ≤ t → ∀ a b,
      durationWeight w c (↑(t-s) : ℝ) a b * law C.rates (C.interval s t a b) = K (t-s) a b)
    (T : ℝ≥0) (a : α) (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (L : List (ℝ≥0 × α)) (hL : Valid T L) :
    C.horizon w c T a hc (listCylinder L) = observationMass K a L := by
  rw [C.horizon_history w c hB hinj T a hc L hL, ← terminalHistoryMass_tsum K hK T a L]
  apply tsum_congr
  intro b
  rw [C.history_probability hd hgood T a b L hL, C.weighted_history w hw c K hInterval T a b L hL]

/-- Transfer a path property from each restricted actual clock event. -/
theorem horizon_ae [Countable α] (w : α → ℝ) (c : ℝ)
    (hB : ∀ s t y, Measurable (C.backward s t y))
    (T : ℝ≥0) (a : α) (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    {P : Segment α → Prop} (hP : MeasurableSet {f | P f})
    (hTest : ∀ b, ∀ᵐ ω ∂law C.rates,
      ω ∈ C.interval 0 T a b → P (C.pathMap T a b (hc b) ω)) :
    ∀ᵐ f ∂C.horizon w c T a hc, P f := by
  rw [horizon, Measure.ae_sum_iff]
  intro b
  apply Measure.ae_smul_measure _ (durationWeight w c T a b)
  rw [ae_map_iff (C.pathMap_measurable hB T a b (hc b)).aemeasurable hP]
  filter_upwards [ae_restrict_of_ae (hTest b),
    ae_restrict_mem (μ := law C.rates) (C.interval_measurable hB 0 T a b)] with ω ht hm
  exact ht hm

theorem horizon_initial [Countable α] [MeasurableSingletonClass (Option α)]
    (w : α → ℝ) (c : ℝ) (hB : ∀ s t y, Measurable (C.backward s t y))
    (hinj : Function.Injective C.encode)
    (T : ℝ≥0) (a : α) (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (htime : ∀ ω y, C.backward T T y ω = y) :
    ∀ᵐ f ∂C.horizon w c T a hc, PathSpace.eval 0 f = some a := by
  apply C.horizon_ae w c hB T a hc (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)
  intro b
  filter_upwards [C.pathMap_ae_eq T a b (hc b)] with ω he hmem
  rw [PathSpace.eval, he]
  exact (C.observe_endpoint_values hinj T a b ω hmem (htime ω)).1

theorem horizon_live [Countable α] [MeasurableSingletonClass (Option α)] [DiscreteTopology (Option α)]
    (w : α → ℝ) (c : ℝ) (hB : ∀ s t y, Measurable (C.backward s t y))
    (T : ℝ≥0) (a : α) (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (hLive : ∀ b, ∀ᵐ ω ∂law C.rates, ω ∈ C.interval 0 T a b →
      ∀ u : ℝ≥0, u ≤ T → ∃ z, C.observe T a b ω u = some z) :
    ∀ᵐ f ∂C.horizon w c T a hc, DoobUnitPathChain.LiveThrough T f := by
  apply C.horizon_ae w c hB T a hc (DoobUnitPathChain.measurableSet_liveThrough T T.2)
  intro b
  filter_upwards [C.pathMap_ae_eq T a b (hc b), hLive b] with ω he hLiveω hmem u hu huT
  obtain ⟨z,hz⟩ := hLiveω hmem ⟨u,hu⟩ (show (⟨u,hu⟩ : ℝ≥0) ≤ T from huT)
  change (C.pathMap T a b (hc b) ω).val u ≠ none
  rw [he, show C.observe T a b ω u = some z from hz]
  exact Option.some_ne_none _

end ClockSystem

def upHorizonLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : UpState R n) :
    Measure (Segment (UpState R n)) :=
  (upClock R n).horizon (upHarmonicWeight R h) c T a (ae_upClock_observe_isCadlag R hA T a)

def sameHorizonLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : SameState R n) :
    Measure (Segment (SameState R n)) :=
  (sameClock R n).horizon (sameHarmonicWeight R h) c T a (ae_sameClock_observe_isCadlag R hA T a)

theorem upHorizonLaw_observations (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (T : ℝ≥0) (a : UpState R n) (L : List (ℝ≥0 × UpState R n)) (hL : ClockSystem.Valid T L) :
    upHorizonLaw R hA h c T a (listCylinder L) =
      observationMass (fun t x y => ENNReal.ofReal (upKernelH R h c t x y)) a L :=
  (upClock R n).horizon_observations (upHarmonicWeight R h) (upHarmonicWeight_pos R hA.1 h he.1) c
    (upClock_backward_measurable R n) (upClock_encode_injective R n)
    (upClock_measurable R n) (upClock_good R hA n) _
    (stochastic_mass_row _ (upKernelH_stochasticSemigroup R hA he))
    (upInterval_tilt R hA h he.1 c) T a (ae_upClock_observe_isCadlag R hA T a) L hL

theorem sameHorizonLaw_observations (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (T : ℝ≥0) (a : SameState R n) (L : List (ℝ≥0 × SameState R n)) (hL : ClockSystem.Valid T L) :
    sameHorizonLaw R hA h c T a (listCylinder L) =
      observationMass (fun t x y => ENNReal.ofReal (sameKernelH R h c t x y)) a L :=
  (sameClock R n).horizon_observations (sameHarmonicWeight R h) (sameHarmonicWeight_pos R hA.1 h he.1) c
    (sameClock_backward_measurable R n) (sameClock_encode_injective R n)
    (sameClock_measurable R n) (sameClock_good R hA n) _
    (stochastic_mass_row _ (sameKernelH_stochasticSemigroup R hA he))
    (sameInterval_tilt R hA h he.1 c) T a (ae_sameClock_observe_isCadlag R hA T a) L hL

theorem upHorizonLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (T : ℝ≥0) (a : UpState R n) : IsProbabilityMeasure (upHorizonLaw R hA h c T a) := by
  refine ⟨?_⟩
  simpa [listCylinder, observationMass] using upHorizonLaw_observations R hA he T a [] trivial

theorem sameHorizonLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (T : ℝ≥0) (a : SameState R n) : IsProbabilityMeasure (sameHorizonLaw R hA h c T a) := by
  refine ⟨?_⟩
  simpa [listCylinder, observationMass] using sameHorizonLaw_observations R hA he T a [] trivial

theorem upHorizonLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : UpState R n) :
    ∀ᵐ f ∂upHorizonLaw R hA h c T a, PathSpace.eval 0 f = some a :=
  (upClock R n).horizon_initial _ c (upClock_backward_measurable R n) (upClock_encode_injective R n)
    T a (ae_upClock_observe_isCadlag R hA T a) (upClock_backward_same_time R n T)

theorem sameHorizonLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : SameState R n) :
    ∀ᵐ f ∂sameHorizonLaw R hA h c T a, PathSpace.eval 0 f = some a :=
  (sameClock R n).horizon_initial _ c (sameClock_backward_measurable R n) (sameClock_encode_injective R n)
    T a (ae_sameClock_observe_isCadlag R hA T a) (sameClock_backward_same_time R n T)

theorem upHorizonLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : UpState R n) :
    ∀ᵐ f ∂upHorizonLaw R hA h c T a, DoobUnitPathChain.LiveThrough T f := by
  apply (upClock R n).horizon_live (upHarmonicWeight R h) c
    (upClock_backward_measurable R n) T a (ae_upClock_observe_isCadlag R hA T a)
  intro b
  filter_upwards [NaturalProperFlow.ae_admissible_properGood R hA] with ω hg he u hu
  exact upClock_cut_live R hA.1 hg T u hu a b he

theorem sameHorizonLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (a : SameState R n) :
    ∀ᵐ f ∂sameHorizonLaw R hA h c T a, DoobUnitPathChain.LiveThrough T f := by
  apply (sameClock R n).horizon_live (sameHarmonicWeight R h) c
    (sameClock_backward_measurable R n) T a (ae_sameClock_observe_isCadlag R hA T a)
  intro b
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg he u hu
  exact sameClock_cut_live R hg T u hu a b he

#print axioms upHorizonLaw_observations
#print axioms sameHorizonLaw_observations
#print axioms upHorizonLaw_probability
#print axioms sameHorizonLaw_probability
#print axioms upHorizonLaw_initial
#print axioms sameHorizonLaw_initial
#print axioms upHorizonLaw_live
#print axioms sameHorizonLaw_live

end KM.Graphical.BlockDoobPathHistory
