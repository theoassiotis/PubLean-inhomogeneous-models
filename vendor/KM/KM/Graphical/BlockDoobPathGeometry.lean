module

public import KM.Graphical.BlockDoobPathHistory
public import KM.Graphical.DualInfimumRegularityEndpoints
public import KM.NaturalAlternatingHorizon

/-! The actual mixed forward and backward trajectory over a fixed closed
horizon. Reflection converts the raw reversed left-continuous paths to
right-continuous physical paths, with both physical endpoints retained. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace KM.Graphical.BlockDoobPathHistory

open InfiniteFlow NaturalProperFlow BlockKernels BlockFlowProbability
open BlockDoobPathHistory
open NaturalAlternatingHorizon (clamp clamp_nonneg clamp_le clamp_eq isCadlag_clamp)
open DualInfimumRegularity

instance upStateTopology (R : Rates) (n : ℕ) : TopologicalSpace (Option (UpState R n)) := ⊥
instance upStateDiscrete (R : Rates) (n : ℕ) : DiscreteTopology (Option (UpState R n)) := ⟨rfl⟩
instance upStateMeasurable (R : Rates) (n : ℕ) : MeasurableSpace (Option (UpState R n)) := ⊤
instance upStateSingleton (R : Rates) (n : ℕ) :
    MeasurableSingletonClass (Option (UpState R n)) := ⟨fun _ => trivial⟩

instance sameStateTopology (R : Rates) (n : ℕ) : TopologicalSpace (Option (SameState R n)) := ⊥
instance sameStateDiscrete (R : Rates) (n : ℕ) : DiscreteTopology (Option (SameState R n)) := ⟨rfl⟩
instance sameStateMeasurable (R : Rates) (n : ℕ) : MeasurableSpace (Option (SameState R n)) := ⊤
instance sameStateSingleton (R : Rates) (n : ℕ) :
    MeasurableSingletonClass (Option (SameState R n)) := ⟨fun _ => trivial⟩

private theorem reflect_from_right (s : ℝ) : Tendsto (fun u : ℝ => -u) (𝓝[>] s) (𝓝[<] (-s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact neg_lt_neg (show s < u from hu)

private theorem reflect_from_left (s : ℝ) : Tendsto (fun u : ℝ => -u) (𝓝[<] s) (𝓝[>] (-s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact neg_lt_neg (show u < s from hu)

theorem reflected_isCadlag {α : Type*} [TopologicalSpace α] {f : ℝ → α} (hf : IsCaglad f) :
    IsCadlag (fun s : ℝ => f (-s)) := by
  constructor
  · intro s
    change Tendsto (fun u : ℝ => f (-u)) (𝓝[>] s) (𝓝 (f (-s)))
    exact (show Tendsto f (𝓝[<] (-s)) (𝓝 (f (-s))) from hf.isLeftContinuous (-s)).comp
      (reflect_from_right s)
  · intro s
    obtain ⟨a,ha⟩ := hf.tendsto_nhdsGT (-s)
    exact ⟨a,ha.comp (reflect_from_left s)⟩

private theorem pi_isCadlag {I : Type*} {f : ℝ → I → ℤ}
    (h : ∀ i, IsCadlag (fun t => f t i)) : IsCadlag f := by
  constructor
  · intro t
    exact continuousWithinAt_pi.mpr fun i => (h i).isRightContinuous t
  · intro t
    choose z hz using fun i => (h i).tendsto_nhdsLT t
    exact ⟨z,tendsto_pi_nhds.mpr hz⟩

namespace ClockSystem

variable {α : Type*} {p q : ℕ} (C : ClockSystem α p q)

abbrev RowPair (p q : ℕ) := (Fin p → ℤ) × (Fin q → ℤ)

def encode (a : α) : RowPair p q := (C.x a,C.y a)

def pack (v : RowPair p q) : Option α :=
  if h : ∃ a, C.encode a = v then some h.choose else none

theorem pack_eq_some_iff (hinj : Function.Injective C.encode) (v : RowPair p q) (a : α) :
    C.pack v = some a ↔ v = C.encode a := by
  by_cases h : ∃ b, C.encode b = v
  · rw [pack, dite_eq_left h, Option.some.injEq]
    constructor
    · intro he
      exact h.choose_spec.symm.trans (congrArg C.encode he)
    · intro he
      exact hinj (h.choose_spec.trans he)
  · rw [pack, dite_eq_right h]
    exact iff_of_false (by simp) (fun hv => h ⟨a,hv.symm⟩)

def raw (T : ℝ≥0) (a b : α) (ω : Sample) (t : ℝ) : RowPair p q :=
  (fun i => flow C.rates 0 (clamp T t) (C.x a i) ω,
    fun j => C.backward (clamp T t) T (C.y b j) ω)

/-- Assign an actual admissible pair whenever the integer rows encode one. -/
def observe (T : ℝ≥0) (a b : α) (ω : Sample) (t : ℝ) : Option α :=
  C.pack (C.raw T a b ω t)

theorem observe_measurable [MeasurableSpace (Option α)]
    (hB : ∀ s t z, Measurable (C.backward s t z))
    (T : ℝ≥0) (a b : α) (t : ℝ) : Measurable (fun ω => C.observe T a b ω t) := by
  apply (measurable_of_countable C.pack).comp
  exact (Measurable.of_eval (fun i => flow_measurable _ _ _ _)).prodMk
    (Measurable.of_eval (fun j => hB _ _ (C.y b j)))

theorem observe_eq_some_iff (hinj : Function.Injective C.encode)
    (T t : ℝ≥0) (ht : t ≤ T) (a b z : α) (ω : Sample) :
    C.observe T a b ω t = some z ↔ C.cutMatches T a b (t,z) ω := by
  have hc : clamp T (t : ℝ) = t := clamp_eq T t.2 (show (t : ℝ) ≤ T from ht)
  rw [observe, pack_eq_some_iff C hinj]
  simp only [raw, encode, hc, cutMatches, Prod.mk.injEq, funext_iff]

theorem observe_endpoint_values (hinj : Function.Injective C.encode)
    (T : ℝ≥0) (a b : α) (ω : Sample) (he : ω ∈ C.interval 0 T a b)
    (hB : ∀ y : ℤ, C.backward T T y ω = y) :
    C.observe T a b ω 0 = some a ∧ C.observe T a b ω T = some b := by
  constructor
  · rw [← NNReal.coe_zero, C.observe_eq_some_iff hinj T 0 zero_le]
    exact ⟨fun i => by simp only [NNReal.coe_zero, flow_same_time], he.2⟩
  · exact (C.observe_eq_some_iff hinj T T le_rfl a b b ω).mpr ⟨he.1, fun j => hB (C.y b j)⟩

theorem observe_isCadlag [TopologicalSpace (Option α)] (T : ℝ≥0) (a b : α) (ω : Sample)
    (hF : ∀ i, IsCadlag (fun t => flow C.rates 0 t (C.x a i) ω))
    (hB : ∀ j, IsCadlag (fun t : ℝ => C.backward (max 0 t) T (C.y b j) ω)) :
    IsCadlag (C.observe T a b ω) := by
  have hf := isCadlag_clamp (pi_isCadlag hF) T
  have hb := isCadlag_clamp (pi_isCadlag hB) T
  have hb' : IsCadlag (fun t j => C.backward (clamp T t) T (C.y b j) ω) := by
    have he : (fun t j => C.backward (clamp T t) T (C.y b j) ω) =
        (fun t j => C.backward (max 0 t) T (C.y b j) ω) ∘ clamp T := by
      funext t j
      simp only [Function.comp_apply, max_eq_right (clamp_nonneg T t)]
    rw [he]
    exact hb
  have hraw : IsCadlag (C.raw T a b ω) := hf.continuous_comp₂ hb'
    (continuous_fst.prodMk continuous_snd)
  exact hraw.continuous_comp continuous_of_discreteTopology

variable [TopologicalSpace (Option α)]

def cadlagSet (T : ℝ≥0) (a b : α)
    (hc : ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω)) : Set Sample :=
  (exists_measurable_full (law C.rates) hc).choose

theorem cadlagSet_spec (T : ℝ≥0) (a b : α)
    (hc : ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω)) :
    MeasurableSet (C.cadlagSet T a b hc) ∧ (∀ᵐ ω ∂law C.rates, ω ∈ C.cadlagSet T a b hc) ∧
      ∀ ω ∈ C.cadlagSet T a b hc, IsCadlag (C.observe T a b ω) :=
  (exists_measurable_full (law C.rates) hc).choose_spec

/-- Genuine càdlàg path map from each clock sample, using a constant path on
the complement of a measurable full event. -/
def pathMap (T : ℝ≥0) (a b : α)
    (hc : ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (ω : Sample) : PathSpace.Space (Option α) :=
  if hw : ω ∈ C.cadlagSet T a b hc then
    ⟨C.observe T a b ω, (C.cadlagSet_spec T a b hc).2.2 ω hw⟩
  else ⟨fun _ => none, IsCadlag.const⟩

theorem pathMap_measurable [MeasurableSpace (Option α)]
    (hB : ∀ s t z, Measurable (C.backward s t z))
    (T : ℝ≥0) (a b : α) (hc : ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω)) :
    Measurable (C.pathMap T a b hc) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  change Measurable (fun ω => (C.pathMap T a b hc ω).val t)
  have he : (fun ω => (C.pathMap T a b hc ω).val t) =
      (fun ω => if ω ∈ C.cadlagSet T a b hc then C.observe T a b ω t else none) := by
    funext ω
    by_cases h : ω ∈ C.cadlagSet T a b hc <;> simp [pathMap,h]
  rw [he]
  exact (C.observe_measurable hB T a b t).ite (C.cadlagSet_spec T a b hc).1 measurable_const

theorem pathMap_ae_eq (T : ℝ≥0) (a b : α)
    (hc : ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω)) :
    ∀ᵐ ω ∂law C.rates, (C.pathMap T a b hc ω).val = C.observe T a b ω := by
  filter_upwards [(C.cadlagSet_spec T a b hc).2.1] with ω hw
  simp [pathMap,hw]

end ClockSystem

theorem upClock_encode_injective (R : Rates) (n : ℕ) :
    Function.Injective (upClock R n).encode := by
  intro a b h
  exact upState_ext_int (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h))

theorem sameClock_encode_injective (R : Rates) (n : ℕ) :
    Function.Injective (sameClock R n).encode := by
  intro a b h
  exact sameState_ext_int (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h))

theorem upClock_backward_measurable (R : Rates) (n : ℕ) (s t : ℝ) (y : ℤ) :
    Measurable ((upClock R n).backward s t y) :=
  DualInfiniteFlow.dualFlow_measurable R s t y

theorem sameClock_backward_measurable (R : Rates) (n : ℕ) (s t : ℝ) (y : ℤ) :
    Measurable ((sameClock R n).backward s t y) :=
  DualInfimumInverse.backward_measurable R s t y

theorem ae_upClock_observe_isCadlag (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a b : UpState R n) :
    ∀ᵐ ω ∂law R, IsCadlag ((upClock R n).observe T a b ω) := by
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  apply (upClock R n).observe_isCadlag T a b ω
  · exact fun i => NaturalNonnegativeFlow.flow_isCadlag hg.1 0 le_rfl (rowInt a.x i)
  · intro j
    have he := reflected_isCadlag (supReversePath_isCaglad hg T T.2 (rowInt b.y j))
    simpa only [supReversePath, neg_neg, upClock] using he

theorem ae_sameClock_observe_isCadlag (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a b : SameState R n) :
    ∀ᵐ ω ∂law (dualRates R), IsCadlag ((sameClock R n).observe T a b ω) := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
  apply (sameClock R n).observe_isCadlag T a b ω
  · exact fun i => NaturalNonnegativeFlow.flow_isCadlag hg.1 0 le_rfl (rowInt a.x i)
  · intro j
    have he := reflected_isCadlag (infReversePath_isCaglad hg T T.2 (rowInt b.y j))
    simpa only [infReversePath, neg_neg, sameClock] using he

theorem upClock_backward_same_time (R : Rates) (n : ℕ) (T : ℝ≥0) (ω : Sample) (y : ℤ) :
    (upClock R n).backward T T y ω = y := by
  change DualInfiniteFlow.dualFlow R T T y ω = y
  rw [← supReversePath_physical R T T T.2 y ω]
  exact supReversePath_start R T T.2 y ω le_rfl

theorem sameClock_backward_same_time (R : Rates) (n : ℕ) (T : ℝ≥0) (ω : Sample) (y : ℤ) :
    (sameClock R n).backward T T y ω = y := by
  change DualInfimumInverse.backward R T T y ω = y
  rw [← infReversePath_physical R T T T.2 y ω]
  exact infReversePath_start R T T.2 y ω le_rfl

/-- On each genuine terminal interval event, every mixed intermediate
observation encodes a live upward pair. -/
theorem upClock_cut_live (R : Rates) (hR : PositiveRates R) {ω : Sample} (hg : ProperGood R ω)
    {n : ℕ} (T u : ℝ≥0) (hu : u ≤ T) (a b : UpState R n) (he : ω ∈ upEvent R 0 T a b) :
    ∃ z, (upClock R n).observe T a b ω u = some z := by
  obtain ⟨z,hz,hz'⟩ := up_intermediate hR hg (s := 0) (u := u) (t := T) le_rfl u.2 hu he
  exact ⟨z, ((upClock R n).observe_eq_some_iff (upClock_encode_injective R n) T u hu a b z ω).mpr
    ⟨hz.1,hz'.2⟩⟩

theorem sameClock_cut_live (R : Rates) {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {n : ℕ} (T u : ℝ≥0) (hu : u ≤ T) (a b : SameState R n) (he : ω ∈ sameEvent R 0 T a b) :
    ∃ z, (sameClock R n).observe T a b ω u = some z := by
  obtain ⟨z,hz,hz'⟩ := same_intermediate hg (s := 0) (u := u) (t := T) le_rfl u.2 hu he
  exact ⟨z, ((sameClock R n).observe_eq_some_iff (sameClock_encode_injective R n) T u hu a b z ω).mpr
    ⟨hz.1,hz'.2⟩⟩

#print axioms reflected_isCadlag
#print axioms ClockSystem.pathMap_ae_eq
#print axioms ae_upClock_observe_isCadlag
#print axioms ae_sameClock_observe_isCadlag

end KM.Graphical.BlockDoobPathHistory
