module

public import KM.NaturalAlternatingHorizonFiniteHistory
public import KM.DoobUnitPathChainFiniteHistory

/-! Actual global finite-depth alternating paths for natural half-line
rates. The construction samples each full unit path conditional on the
preceding endpoint and glues the actual càdlàg pieces. The finite history
identification proves agreement of measures on every complete closed
horizon, so in particular it preserves the original push-block kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.NaturalAlternatingHorizon

abbrev LiveState (d : ℕ) := {a : State d // Admissible a}

instance optionLive_topologicalSpace (d : ℕ) : TopologicalSpace (Option (LiveState d)) := ⊥
instance optionLive_discreteTopology (d : ℕ) : DiscreteTopology (Option (LiveState d)) := ⟨rfl⟩
instance optionLive_measurableSpace (d : ℕ) : MeasurableSpace (Option (LiveState d)) := ⊤
instance optionLive_measurableSingletonClass (d : ℕ) :
    MeasurableSingletonClass (Option (LiveState d)) := ⟨fun _ => trivial⟩

/-- A measurable state map between discrete spaces acts on actual paths. -/
def mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (g : α → β) (f : PathSpace.Space α) : PathSpace.Space β :=
  ⟨g ∘ f.val, f.property.continuous_comp continuous_of_discreteTopology⟩

theorem mapStates_measurable {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable (mapStates g) :=
  (Measurable.of_eval fun t => hg.comp (PathSpace.measurable_eval t)).subtype_mk

@[simp] theorem eval_mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (g : α → β) (f : PathSpace.Space α) (t : ℝ) :
    PathSpace.eval t (mapStates g f) = g (PathSpace.eval t f) := rfl

def encode {d : ℕ} (a : State d) : Option (LiveState d) :=
  if h : Admissible a then some ⟨a,h⟩ else none

def decode {d : ℕ} : Option (LiveState d) → State d
  | none => packed d
  | some a => a.val

@[simp] theorem encode_eq_some_iff {d : ℕ} (a : State d) (b : LiveState d) :
    encode a = some b ↔ a = b.val := by
  constructor
  · unfold encode
    split_ifs with h
    · intro he
      exact congrArg Subtype.val (Option.some.inj he)
    · simp
  · rintro rfl
    simp only [encode, dite_eq_left b.property]

theorem decode_admissible {d : ℕ} (a : Option (LiveState d)) : Admissible (decode a) := by
  cases a with
  | none => exact BoundedAlternating.packed_admissible d
  | some a => exact a.property

theorem decode_encode {d : ℕ} {a : State d} (ha : Admissible a) : decode (encode a) = a := by
  rw [show encode a = some ⟨a,ha⟩ from (encode_eq_some_iff _ _).mpr rfl]
  rfl

/-- The optional carrier supplies the generic segment kernel. Admissibility
of the actual horizon law ensures that its extra point is never visited. -/
def optionHorizon (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : LiveState d) : Measure (DoobUnitPathChain.Segment (LiveState d)) :=
  (law R hR hL T a.val).map (mapStates encode)

theorem optionHorizon_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (T : ℝ≥0) (a : LiveState d) : IsProbabilityMeasure (optionHorizon R hR hL T a) :=
  (Measure.isProbabilityMeasure_map_iff (mapStates_measurable
    (measurable_of_countable encode)).aemeasurable).mpr
    (law_isProbabilityMeasure R hR hL hN T a.val a.property)

theorem optionHorizon_ae_initial (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : LiveState d) :
    ∀ᵐ f ∂optionHorizon R hR hL T a, PathSpace.eval 0 f = some a := by
  rw [optionHorizon, ae_map_iff (mapStates_measurable (measurable_of_countable encode)).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [law_ae_initial R hR hL T a.val] with f hf
  simpa only [eval_mapStates, encode_eq_some_iff] using hf

theorem optionHorizon_ae_live (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : LiveState d) :
    ∀ᵐ f ∂optionHorizon R hR hL T a, DoobUnitPathChain.LiveThrough T f := by
  rw [optionHorizon, ae_map_iff (mapStates_measurable (measurable_of_countable encode)).aemeasurable
    (DoobUnitPathChain.measurableSet_liveThrough T T.2)]
  filter_upwards [law_ae_admissible_horizon R hR hL T a.val a.property] with f hf
  intro t ht0 htT
  simp only [eval_mapStates, encode, dite_eq_left (hf t ht0 htT)]
  intro h
  cases h

/-- Real stochastic entries on the literal admissible state space. -/
def kernel (R : Rates) {d : ℕ} (t : ℝ) (a b : LiveState d) : ℝ :=
  (pushBlockMass R t a.val b.val).toReal

theorem kernel_nonneg (R : Rates) {d : ℕ} (t : ℝ) (a b : LiveState d) :
    0 ≤ kernel R t a b :=
  ENNReal.toReal_nonneg

theorem ofReal_kernel (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (a b : LiveState d) :
    ENNReal.ofReal (kernel R t a b) = pushBlockMass R t a.val b.val :=
  ENNReal.ofReal_toReal (pushBlockMass_ne_top R hR hL ⟨t,ht⟩ a.val b.val)

theorem optionHorizon_fdd (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {d : ℕ} (T : ℝ≥0) (x : LiveState d) (m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (hT : times (Fin.last m) ≤ T)
    (a : Fin (m+1) → LiveState d) :
    optionHorizon R hR hL T x (DoobUnitPathChainFiniteHistory.cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd (kernel R) (DetStructures.delta x)
        (fun j => (times j : ℝ)) a) := by
  have he : mapStates encode ⁻¹' DoobUnitPathChainFiniteHistory.cylinder times a =
      cylinder times (fun j => (a j).val) := by
    ext f
    simp only [mem_preimage, DoobUnitPathChainFiniteHistory.cylinder, mem_ofPred_eq,
      eval_mapStates, encode_eq_some_iff, cylinder, funext_iff]
  rw [optionHorizon, Measure.map_apply (mapStates_measurable (measurable_of_countable encode))
    (DoobUnitPathChainFiniteHistory.measurableSet_cylinder times a), he,
    law_cylinder R hR hL hN T x.val x.property times hmono
      (fun j => (hmono (Fin.le_last j)).trans hT) _ (fun j => (a j).property),
    DetStructures.Path.fdd_delta, ENNReal.ofReal_mul (kernel_nonneg R _ _ _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => kernel_nonneg R _ _ _)]
  refine congrArg₂ (· * ·) (ofReal_kernel R hR hL (times 0).2 x (a 0)).symm ?_
  apply Finset.prod_congr rfl
  intro j _
  exact (ofReal_kernel R hR hL (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))) _ _).symm

/-- Actual whole-time law of the glued unit segments on admissibility
observed state values. -/
def globalLaw (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {d : ℕ} (x : LiveState d) : Measure (PathSpace.Space (State d)) :=
  (DoobUnitPathChain.pathLaw (optionHorizon R hR hL 1)
    (optionHorizon_probability R hR hL hN 1) x).map (mapStates decode)

instance globalLaw_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (x : LiveState d) : IsProbabilityMeasure (globalLaw R hR hL hN x) :=
  (Measure.isProbabilityMeasure_map_iff
    (mapStates_measurable (measurable_of_countable decode)).aemeasurable).mpr inferInstance

theorem globalLaw_ae_initial (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {d : ℕ} (x : LiveState d) :
    ∀ᵐ f ∂globalLaw R hR hL hN x, PathSpace.eval 0 f = x.val := by
  rw [globalLaw, ae_map_iff (mapStates_measurable (measurable_of_countable decode)).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [DoobUnitPathChain.ae_path_initial _ _
    (optionHorizon_ae_initial R hR hL 1) x] with f hf
  simp only [eval_mapStates, hf, decode]

theorem globalLaw_ae_optionLive (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {d : ℕ} (x : LiveState d) :
    ∀ᵐ f ∂DoobUnitPathChain.pathLaw (optionHorizon R hR hL 1)
      (optionHorizon_probability R hR hL hN 1) x,
      ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none :=
  DoobUnitPathChain.ae_path_live _ _ (optionHorizon_ae_initial R hR hL 1)
    (optionHorizon_ae_live R hR hL 1) x

theorem globalLaw_ae_admissible (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {d : ℕ} (x : LiveState d) :
    ∀ᵐ f ∂globalLaw R hR hL hN x, ∀ t : ℝ, 0 ≤ t → Admissible (PathSpace.eval t f) := by
  have h (T : ℕ) : ∀ᵐ f ∂globalLaw R hR hL hN x,
      ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) → Admissible (PathSpace.eval t f) := by
    have hm : MeasurableSet {f : PathSpace.Space (State d) |
        ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) → Admissible (PathSpace.eval t f)} :=
      RationalSafety.measurableSet_safety Admissible trivial _ (Nat.cast_nonneg T)
    rw [globalLaw, ae_map_iff (mapStates_measurable (measurable_of_countable decode)).aemeasurable hm]
    exact ae_of_all _ fun f t _ _ => decode_admissible (PathSpace.eval t f)
  filter_upwards [ae_all_iff.mpr h] with f hf t ht
  exact hf ⌈t⌉₊ t ht (Nat.le_ceil t)

/-- The actual global law has the closed-horizon evaluation distribution
of the process constructed by box exhaustion. -/
theorem globalLaw_map_evaluateHorizon (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (T : ℝ≥0) (x : LiveState d) :
    (globalLaw R hR hL hN x).map (evaluateHorizon T) =
      (law R hR hL T x.val).map (evaluateHorizon T) := by
  let post (v : Set.Icc (0 : ℝ) (T : ℝ) → Option (LiveState d)) (j : Set.Icc (0 : ℝ) (T : ℝ)) :=
    decode (v j)
  have hm : Measurable post :=
    Measurable.of_eval fun _ => (measurable_of_countable decode).comp (measurable_pi_apply _)
  have he := congrArg (fun μ => μ.map post)
    (DoobUnitPathChainFiniteHistory.pathLaw_restriction_eq_horizon
      (optionHorizon R hR hL) (optionHorizon_probability R hR hL hN)
      (optionHorizon_ae_initial R hR hL 1) (optionHorizon_ae_live R hR hL)
      (kernel R) (fun t _ => kernel_nonneg R t)
      (optionHorizon_fdd R hR hL hN) x T)
  rw [Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T),
    Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T)] at he
  rw [globalLaw, Measure.map_map (evaluateHorizon_measurable T)
    (mapStates_measurable (measurable_of_countable decode))]
  rw [show evaluateHorizon T ∘ mapStates decode = post ∘ DoobUnitPathChain.restrictPath T from rfl,
    he, optionHorizon, Measure.map_map (hm.comp (DoobUnitPathChain.restrictPath_measurable T))
      (mapStates_measurable (measurable_of_countable encode))]
  apply Measure.map_congr
  filter_upwards [law_ae_admissible_horizon R hR hL T x.val x.property] with f hf
  funext t
  exact decode_encode (hf t.val t.property.1 t.property.2)

theorem globalLaw_map_clampPath (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (T : ℝ≥0) (x : LiveState d) :
    (globalLaw R hR hL hN x).map (clampPath T) = law R hR hL T x.val := by
  rw [map_clampPath_eq_of_map_evaluateHorizon_eq T
    (globalLaw_map_evaluateHorizon R hR hL hN T x), law_map_clampPath_self]

theorem globalLaw_cylinder_eq_law (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (T : ℝ≥0) (x : LiveState d) (times : Fin m → ℝ≥0)
    (hT : ∀ j, times j ≤ T) (states : Fin m → State d) :
    globalLaw R hR hL hN x (cylinder times states) = law R hR hL T x.val (cylinder times states) := by
  have he : clampPath T ⁻¹' cylinder times states = cylinder times states := by
    ext f
    change (fun j => PathSpace.eval (clamp T (times j)) f) = states ↔ _
    have htclamp (j : Fin m) : clamp T (times j) = times j := clamp_eq T (times j).2 (hT j)
    simp only [htclamp, cylinder, mem_ofPred_eq]
  rw [← he, ← Measure.map_apply (clampPath_measurable T) (cylinder_measurable times states),
    globalLaw_map_clampPath, he]

theorem globalLaw_cylinder (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (x : LiveState d) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → State d) (hstates : ∀ j, Admissible (states j)) :
    globalLaw R hR hL hN x (cylinder times states) =
      pushBlockMass R (times 0) x.val (states 0) *
        ∏ j : Fin m, pushBlockMass R ((times j.succ : ℝ) - times j.castSucc)
          (states j.castSucc) (states j.succ) := by
  rw [globalLaw_cylinder_eq_law R hR hL hN (times (Fin.last m)) x times
    (fun j => hmono (Fin.le_last j)) states,
    law_cylinder R hR hL hN _ _ x.property times hmono (fun j => hmono (Fin.le_last j)) _ hstates]

theorem nonposEvent_measurable {d : ℕ} (a : State d) :
    MeasurableSet {f : PathSpace.Space (State d) | ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = a} := by
  have he : {f : PathSpace.Space (State d) | ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = a} =
      {f | PathSpace.eval 0 f = a} ∩
        ⋂ q : {q : ℚ // q < 0}, {f | PathSpace.eval (q.val : ℝ) f = a} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨h 0 le_rfl, fun q => h q.val (by exact_mod_cast q.property.le)⟩
    · rintro ⟨h0,hq⟩ t ht
      rcases ht.eq_or_lt with ht | ht
      · simpa only [ht] using h0
      · have hlocal : ∀ᶠ u in 𝓝[>] t, f.val u = f.val t := by
          have h := f.property.isRightContinuous t
          rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
          exact h
        obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlocal
        obtain ⟨q, htq, hqu⟩ := exists_rat_btwn (lt_min htu ht)
        have hq0 : (q : ℝ) < 0 := hqu.trans_le (min_le_right _ _)
        have heq := hq ⟨q, by exact_mod_cast hq0⟩
        have hv : f.val q = f.val t := hu ⟨htq, hqu.trans_le (min_le_left _ _)⟩
        change f.val q = a at heq
        exact hv.symm.trans heq
  rw [he]
  exact (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun
      (PathSpace.measurable_eval (q.val : ℝ)) measurable_const)

/-- The actual whole-real extension is constant on the nonpositive times. -/
theorem globalLaw_ae_nonpos (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (x : LiveState d) :
    ∀ᵐ f ∂globalLaw R hR hL hN x, ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = x.val := by
  have hm := mapStates_measurable (measurable_of_countable (decode (d := d)))
  rw [globalLaw, DoobUnitPathChain.pathLaw,
    Measure.map_map hm UnitSegmentGlue.pathMap_measurable,
    ae_map_iff (hm.comp UnitSegmentGlue.pathMap_measurable).aemeasurable
      (nonposEvent_measurable x.val)]
  filter_upwards [DoobUnitPathChain.ae_segment_initial (optionHorizon R hR hL 1)
    (optionHorizon_probability R hR hL hN 1) (optionHorizon_ae_initial R hR hL 1) x]
    with ω hω t ht
  change decode (UnitSegmentGlue.glue ω t) = x.val
  rcases ht.eq_or_lt with ht | ht
  · rw [ht, show UnitSegmentGlue.glue ω (0 : ℝ) = (ω 0).val 0 from by
      simpa only [Nat.cast_zero] using UnitSegmentGlue.glue_natCast ω 0]
    exact congrArg decode hω
  · rw [UnitSegmentGlue.glue_before ω t ht]
    exact congrArg decode hω

end KM.NaturalAlternatingHorizon
