module

public import KM.AlternatingGeneratorLocality
public import KM.BoundedRateLocalization
public import KM.PathSpace
public import Mathlib.MeasureTheory.Measure.Sub

/-! Actual finite-depth paths on a closed horizon for natural half-line
rates. The bounded samples give càdlàg paths before taking any limit.
Finite-box agreement identifies their restricted laws on the same
evaluation space. Increasing limits are then taken as measures on the
càdlàg subtype. Probability is supplied by box exhaustion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.NaturalAlternatingHorizon

open AlternatingGeneratorLocality AlternatingGeneratorLocality.BoundedHorizon
open AlternatingBoxComparison

/-- The time coordinate for the extension constant outside the horizon. -/
def clamp (T : ℝ≥0) (t : ℝ) : ℝ := min (max 0 t) T

theorem clamp_nonneg (T : ℝ≥0) (t : ℝ) : 0 ≤ clamp T t :=
  le_min (le_max_left _ _) T.2

theorem clamp_le (T : ℝ≥0) (t : ℝ) : clamp T t ≤ T :=
  min_le_right _ _

theorem clamp_eq (T : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    clamp T t = t := by
  rw [clamp, max_eq_right ht0, min_eq_left htT]

theorem clamp_of_nonpos (T : ℝ≥0) {t : ℝ} (ht : t ≤ 0) : clamp T t = 0 := by
  rw [clamp, max_eq_left ht]
  exact min_eq_left T.2

theorem clamp_of_le (T : ℝ≥0) {t : ℝ} (ht : (T : ℝ) ≤ t) : clamp T t = T := by
  rw [clamp, min_eq_right (ht.trans (le_max_right _ _))]

@[simp] theorem clamp_zero (T : ℝ≥0) : clamp T 0 = 0 :=
  clamp_of_nonpos T le_rfl

@[simp] theorem clamp_end (T : ℝ≥0) : clamp T T = T :=
  clamp_of_le T le_rfl

theorem isCadlag_clamp {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : IsCadlag f) (T : ℝ≥0) : IsCadlag (f ∘ clamp T) := by
  constructor
  · intro t
    by_cases ht0 : t < 0
    · have he : (f ∘ clamp T) =ᶠ[𝓝[>] t] (fun _ => f 0) := by
        filter_upwards [(show ∀ᶠ v in 𝓝 t, v < 0 from Iio_mem_nhds ht0).filter_mono
          nhdsWithin_le_nhds] with v hv
        simp only [Function.comp_apply, clamp_of_nonpos T hv.le]
      change Tendsto (f ∘ clamp T) (𝓝[>] t) (𝓝 (f (clamp T t)))
      rw [clamp_of_nonpos T ht0.le]
      exact tendsto_const_nhds.congr' he.symm
    · by_cases htT : (T : ℝ) ≤ t
      · have he : (f ∘ clamp T) =ᶠ[𝓝[>] t] (fun _ => f T) := by
          filter_upwards [self_mem_nhdsWithin] with v hv
          exact congrArg f (clamp_of_le T (htT.trans (show t < v from hv).le))
        change Tendsto (f ∘ clamp T) (𝓝[>] t) (𝓝 (f (clamp T t)))
        rw [clamp_of_le T htT]
        exact tendsto_const_nhds.congr' he.symm
      · have ht0' := not_lt.mp ht0
        have htT' := not_le.mp htT
        have he : (f ∘ clamp T) =ᶠ[𝓝[>] t] f := by
          filter_upwards [(show ∀ᶠ v in 𝓝 t, v < (T : ℝ) from Iio_mem_nhds htT').filter_mono
            nhdsWithin_le_nhds,
            self_mem_nhdsWithin] with v hvT htv
          exact congrArg f (clamp_eq T
            (ht0'.trans (show t < v from htv).le) hvT.le)
        change Tendsto (f ∘ clamp T) (𝓝[>] t) (𝓝 (f (clamp T t)))
        rw [clamp_eq T ht0' htT'.le]
        exact (hf.isRightContinuous t).congr' he.symm
  · intro t
    by_cases ht0 : t ≤ 0
    · refine ⟨f 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (congrArg f (clamp_of_nonpos T ((show v < t from hv).le.trans ht0))).symm
    · by_cases htT : (T : ℝ) < t
      · refine ⟨f T, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [(show ∀ᶠ v in 𝓝 t, (T : ℝ) < v from Ioi_mem_nhds htT).filter_mono
          nhdsWithin_le_nhds] with v hv
        exact (congrArg f (clamp_of_le T hv.le)).symm
      · obtain ⟨x, hx⟩ := hf.tendsto_nhdsLT t
        refine ⟨x, hx.congr' ?_⟩
        filter_upwards [(show ∀ᶠ v in 𝓝 t, 0 < v from Ioi_mem_nhds (not_le.mp ht0)).filter_mono
            nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with v hv0 hvt
        exact (congrArg f (clamp_eq T hv0.le
          ((show v < t from hvt).le.trans (not_lt.mp htT)))).symm

/-- Keep the path on [0,T] and extend it constantly before and after. -/
def clampPath {α : Type*} [TopologicalSpace α] (T : ℝ≥0) (f : PathSpace.Space α) :
    PathSpace.Space α :=
  ⟨f.val ∘ clamp T, isCadlag_clamp f.property T⟩

theorem clampPath_measurable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (T : ℝ≥0) : Measurable (clampPath (α := α) T) :=
  (Measurable.of_eval fun t => PathSpace.measurable_eval (clamp T t)).subtype_mk

@[simp] theorem eval_clampPath {α : Type*} [TopologicalSpace α] (T : ℝ≥0)
    (f : PathSpace.Space α) (t : ℝ) :
    PathSpace.eval t (clampPath T f) = PathSpace.eval (clamp T t) f := rfl

theorem clampPath_clampPath {α : Type*} [TopologicalSpace α] {S T : ℝ≥0} (hST : S ≤ T)
    (f : PathSpace.Space α) : clampPath S (clampPath T f) = clampPath S f := by
  apply Subtype.ext
  funext t
  change f.val (clamp T (clamp S t)) = f.val (clamp S t)
  rw [clamp_eq T (clamp_nonneg S t) ((clamp_le S t).trans hST)]

def clampSample {d : ℕ} (T : ℝ≥0) (ω : BoundedAlternating.Sample d) :
    PathSpace.Space (State d) :=
  PathSpace.pathMap (fun t => BoundedAlternating.process (clamp T t))
    (fun ω => isCadlag_clamp (BoundedAlternating.process_cadlag ω) T) ω

theorem clampSample_measurable {d : ℕ} (T : ℝ≥0) :
    Measurable (clampSample (d := d) T) :=
  PathSpace.measurable_pathMap _ _ (fun t => BoundedAlternating.process_measurable (clamp T t))

theorem clampPath_clampSample {d : ℕ} {S T : ℝ≥0} (hST : S ≤ T)
    (ω : BoundedAlternating.Sample d) :
    clampPath S (clampSample T ω) = clampSample S ω := by
  apply Subtype.ext
  funext t
  change BoundedAlternating.process (clamp T (clamp S t)) ω =
    BoundedAlternating.process (clamp S t) ω
  rw [clamp_eq T (clamp_nonneg S t) ((clamp_le S t).trans hST)]

def extendEval {α : Type*} (T : ℝ≥0)
    (f : Set.Icc (0 : ℝ) (T : ℝ) → α) (t : ℝ) : α :=
  f ⟨clamp T t, clamp_nonneg T t, clamp_le T t⟩

theorem extendEval_measurable {α : Type*} [MeasurableSpace α] (T : ℝ≥0) :
    Measurable (extendEval (α := α) T) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Survival of the actual bounded process throughout [0,T]. -/
def boxEvent {d : ℕ} (B : ℕ) (T : ℝ≥0) : Set (BoundedAlternating.Sample d) :=
  DetStructures.Path.SurvivalEvent (boxSafe B) T

theorem boxEvent_measurable {d : ℕ} (B : ℕ) (T : ℝ≥0) :
    MeasurableSet (boxEvent (d := d) B T) := by
  rw [boxEvent, ← evalPath_preimage_horizonSafe (boxSafe (d := d) B) T]
  exact (measurableSet_horizonSafe _ _).preimage (evalPath_measurable _)

theorem boxEvent_mono {d B C : ℕ} (hBC : B ≤ C) {S T : ℝ≥0} (hST : S ≤ T) :
    boxEvent (d := d) B T ⊆ boxEvent C S := by
  intro ω hω t ht0 htS l i
  exact (hω t ht0 (htS.trans hST) l i).trans hBC

/-- Actual bounded càdlàg law restricted to box survival on [0,T]. -/
def boundedBoxLaw (E : BoundedPaths.Environment) {d : ℕ} (B : ℕ) (T : ℝ≥0)
    (a : State d) : Measure (PathSpace.Space (State d)) :=
  ((BoundedAlternating.pathLaw E a).restrict (boxEvent B T)).map (clampSample T)

theorem boundedBoxLaw_le (E : BoundedPaths.Environment) {d B C : ℕ}
    (hBC : B ≤ C) (T : ℝ≥0) (a : State d) :
    boundedBoxLaw E B T a ≤ boundedBoxLaw E C T a :=
  Measure.map_mono (Measure.restrict_mono (boxEvent_mono hBC le_rfl) le_rfl)
    (clampSample_measurable T)

theorem boundedBoxLaw_map_clampPath_le (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) {S T : ℝ≥0} (hST : S ≤ T) (a : State d) :
    (boundedBoxLaw E B T a).map (clampPath S) ≤ boundedBoxLaw E B S a := by
  rw [boundedBoxLaw, Measure.map_map (clampPath_measurable S) (clampSample_measurable T)]
  have hf : clampPath S ∘ clampSample T = clampSample (d := d) S := by
    funext ω
    exact clampPath_clampSample hST ω
  rw [hf]
  exact Measure.map_mono (Measure.restrict_mono (boxEvent_mono le_rfl hST) le_rfl)
    (clampSample_measurable S)

theorem boundedBoxLaw_apply (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (T : ℝ≥0) (a : State d) {A : Set (PathSpace.Space (State d))}
    (hA : MeasurableSet A) :
    boundedBoxLaw E B T a A =
      BoundedAlternating.pathLaw E a (clampSample T ⁻¹' A ∩ boxEvent B T) := by
  rw [boundedBoxLaw, Measure.map_apply (clampSample_measurable T) hA,
    Measure.restrict_apply (hA.preimage (clampSample_measurable T))]

theorem boundedBoxLaw_univ_le (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (T : ℝ≥0) (a : State d) : boundedBoxLaw E B T a univ ≤ 1 := by
  rw [boundedBoxLaw_apply E B T a MeasurableSet.univ]
  exact prob_le_one

instance boundedBoxLaw_finite (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (T : ℝ≥0) (a : State d) : IsFiniteMeasure (boundedBoxLaw E B T a) :=
  ⟨(boundedBoxLaw_univ_le E B T a).trans_lt ENNReal.one_lt_top⟩

private theorem boundedBoxLaw_map_coe (E : BoundedPaths.Environment) {d : ℕ} (B : ℕ)
    (T : ℝ≥0) (a : State d) :
    (boundedBoxLaw E B T a).map (Subtype.val : PathSpace.Space (State d) → ℝ → State d) =
      (safePathLaw E B T a).map (extendEval T) := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    boundedBoxLaw_apply E B T a (hA.preimage measurable_subtype_coe),
    Measure.map_apply (extendEval_measurable T) hA,
    safePathLaw_apply E B T a _ (hA.preimage (extendEval_measurable T))]
  rfl

theorem boundedBoxLaw_univ (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (T : ℝ≥0) (a : State d) :
    boundedBoxLaw E B T a univ = safePathLaw E B T a univ := by
  rw [boundedBoxLaw_apply E B T a MeasurableSet.univ,
    safePathLaw_apply E B T a _ MeasurableSet.univ]
  rfl

/-- Transfer the locality of bounded safe eval laws to actual càdlàg paths. -/
theorem boundedBoxLaw_eq (E F : BoundedPaths.Environment) {d : ℕ} (B : ℕ)
    (h : LocalRates E.rates F.rates B) (T : ℝ≥0) (a : State d) :
    boundedBoxLaw E B T a = boundedBoxLaw F B T a := by
  ext A hA
  obtain ⟨A', hA', rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hA',
    ← Measure.map_apply measurable_subtype_coe hA',
    boundedBoxLaw_map_coe, boundedBoxLaw_map_coe, safePathLaw_eq E F B h]

private def increment {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α) :
    ℕ → Measure α
  | 0 => μ 0
  | n + 1 => μ (n + 1) - μ n

private def increasingLimit {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α) : Measure α :=
  Measure.sum (increment μ)

private theorem sum_increment_apply {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α)
    (hμ : Monotone μ) [∀ n, IsFiniteMeasure (μ n)] {A : Set α} (hA : MeasurableSet A)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), increment μ j A = μ n A := by
  induction n with
  | zero => simp [increment]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, increment, Measure.sub_apply hA (hμ (Nat.le_succ n))]
      exact add_tsub_cancel_of_le (hμ (Nat.le_succ n) A)

private theorem increasingLimit_apply {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (hμ : Monotone μ) [∀ n, IsFiniteMeasure (μ n)] {A : Set α}
    (hA : MeasurableSet A) :
    increasingLimit μ A = ⨆ n, μ n A := by
  rw [increasingLimit, Measure.sum_apply _ hA,
    ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  simp only [sum_increment_apply μ hμ hA]

private theorem iSup_eq_increasingLimit {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (hμ : Monotone μ) [∀ n, IsFiniteMeasure (μ n)] :
    (⨆ B, μ B) = increasingLimit μ := by
  apply le_antisymm
  · apply iSup_le
    intro B
    apply Measure.le_iff.mpr
    intro V hV
    rw [increasingLimit_apply μ hμ hV]
    exact le_iSup (fun C => μ C V) B
  · apply Measure.le_iff.mpr
    intro V hV
    rw [increasingLimit_apply μ hμ hV]
    exact iSup_le fun C => (le_iSup μ C) V

/-- Evaluation commutes with an increasing supremum of finite measures
on measurable sets. -/
theorem iSup_measure_apply_of_monotone {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (hμ : Monotone μ) [∀ n, IsFiniteMeasure (μ n)] {S : Set α}
    (hS : MeasurableSet S) : (⨆ B, μ B) S = ⨆ B, μ B S := by
  rw [iSup_eq_increasingLimit μ hμ]
  exact increasingLimit_apply μ hμ hS

theorem localized_localRates (R : Rates) (B N : ℕ) (hBN : B + 1 ≤ N) :
    LocalRates R (BoundedRateLocalization.localizedRates R N) B := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact (BoundedRateLocalization.localizedRates_birth R N j (by positivity)
      (by exact_mod_cast (hj.trans ((Nat.le_succ B).trans hBN)))).symm
  · exact (BoundedRateLocalization.localizedRates_death R N j (by positivity)
      (by exact_mod_cast (hj.trans hBN))).symm

theorem localized_environments_localRates (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {B C : ℕ} (hBC : B ≤ C) :
    LocalRates (BoundedRateLocalization.environment R hR hL (B+1)).rates
      (BoundedRateLocalization.environment R hR hL (C+1)).rates B := by
  have hB := localized_localRates R B (B+1) le_rfl
  have hC := localized_localRates R B (C+1) (Nat.succ_le_succ hBC)
  exact ⟨fun j hj => (hB.1 j hj).symm.trans (hC.1 j hj),
    fun j hj => (hB.2 j hj).symm.trans (hC.2 j hj)⟩

/-- Each box uses original rates through the highest shifted dual rate it
can query. The original reflecting wall is preserved. -/
def boxLaw (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (B : ℕ) (T : ℝ≥0) (a : State d) :
    Measure (PathSpace.Space (State d)) :=
  boundedBoxLaw (BoundedRateLocalization.environment R hR hL (B+1)) B T a

instance boxLaw_finite (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (B : ℕ) (T : ℝ≥0) (a : State d) : IsFiniteMeasure (boxLaw R hR hL B T a) :=
  boundedBoxLaw_finite _ _ _ _

theorem boxLaw_mono (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) : Monotone (fun B => boxLaw R hR hL B T a) := by
  intro B C hBC
  dsimp only [boxLaw]
  rw [boundedBoxLaw_eq _ _ B (localized_environments_localRates R hR hL hBC)]
  exact boundedBoxLaw_le _ hBC T a

/-- The finite-depth closed-horizon path law on the càdlàg subtype. This
definition is a subprobability and exists before proving nonexplosion. -/
def law (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) : Measure (PathSpace.Space (State d)) :=
  ⨆ B, boxLaw R hR hL B T a

theorem law_apply (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) {A : Set (PathSpace.Space (State d))}
    (hA : MeasurableSet A) :
    law R hR hL T a A = ⨆ B, boxLaw R hR hL B T a A := by
  rw [law, iSup_eq_increasingLimit _ (boxLaw_mono R hR hL T a)]
  exact increasingLimit_apply _ (boxLaw_mono R hR hL T a) hA

theorem boxLaw_tendsto (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) {A : Set (PathSpace.Space (State d))}
    (hA : MeasurableSet A) :
    Tendsto (fun B => boxLaw R hR hL B T a A) atTop (𝓝 (law R hR hL T a A)) := by
  rw [law_apply R hR hL T a hA]
  exact tendsto_atTop_iSup fun _ _ h => boxLaw_mono R hR hL T a h A

theorem law_univ_le (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) : law R hR hL T a univ ≤ 1 := by
  rw [law_apply R hR hL T a MeasurableSet.univ]
  exact iSup_le fun _ => boundedBoxLaw_univ_le _ _ _ _

instance law_finite (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) : IsFiniteMeasure (law R hR hL T a) :=
  ⟨(law_univ_le R hR hL T a).trans_lt ENNReal.one_lt_top⟩

/-- Exact exhaustion premise on the already constructed bounded path laws. -/
def Exhausts (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) : Prop :=
  Tendsto (fun B => safePathLaw
    (BoundedRateLocalization.environment R hR hL (B+1)) B T a univ) atTop (𝓝 1)

theorem law_probability (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) (escape : Exhausts R hR hL T a) :
    IsProbabilityMeasure (law R hR hL T a) := by
  refine ⟨tendsto_nhds_unique (boxLaw_tendsto R hR hL T a MeasurableSet.univ) ?_⟩
  rw [Exhausts] at escape
  simpa only [boxLaw, boundedBoxLaw_univ] using escape

theorem law_ae_of_boxLaw_ae (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : State d)
    {P : PathSpace.Space (State d) → Prop}
    (hP : ∀ B, ∀ᵐ f ∂boxLaw R hR hL B T a, P f) :
    ∀ᵐ f ∂law R hR hL T a, P f := by
  rw [law, iSup_eq_increasingLimit _ (boxLaw_mono R hR hL T a), increasingLimit]
  apply Measure.ae_sum_iff.mpr
  intro B
  cases B with
  | zero => exact hP 0
  | succ B => exact (ae_mono Measure.sub_le) (hP (B+1))

/-- Matches the arbitrary admissible starting array as an actual value at time zero. -/
theorem law_ae_initial (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a : State d) :
    ∀ᵐ f ∂law R hR hL T a, PathSpace.eval 0 f = a := by
  apply law_ae_of_boxLaw_ae
  intro B
  rw [boxLaw, boundedBoxLaw, ae_map_iff (clampSample_measurable T).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  apply ae_restrict_of_ae
  simpa only [clampSample, PathSpace.pathMap, PathSpace.eval, clamp_zero] using
    (BoundedAlternating.pathLaw_ae_start
      (BoundedRateLocalization.environment R hR hL (B+1)) a)

theorem law_ae_admissible_horizon (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : State d) (ha : Admissible a) :
    ∀ᵐ f ∂law R hR hL T a, ∀ t : ℝ, 0 ≤ t → t ≤ T → Admissible (PathSpace.eval t f) := by
  apply law_ae_of_boxLaw_ae
  intro B
  have hA : MeasurableSet {f : PathSpace.Space (State d) | ∀ t : ℝ,
      0 ≤ t → t ≤ T → Admissible (PathSpace.eval t f)} :=
    RationalSafety.measurableSet_safety Admissible trivial T T.2
  rw [boxLaw, boundedBoxLaw, ae_map_iff (clampSample_measurable T).aemeasurable hA]
  apply ae_restrict_of_ae
  filter_upwards [BoundedAlternating.pathLaw_ae_admissible
    (BoundedRateLocalization.environment R hR hL (B+1)) a ha] with ω hω
  intro t _ _
  exact hω (clamp T t)

/-- Restricting the longer law to an earlier closed horizon gives a sublaw,
with equality whenever exhaustion supplies mass one at both horizons. -/
theorem law_map_clampPath_le (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} {S T : ℝ≥0} (hST : S ≤ T) (a : State d) :
    (law R hR hL T a).map (clampPath S) ≤ law R hR hL S a := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply (clampPath_measurable S) hA,
    law_apply R hR hL T a (hA.preimage (clampPath_measurable S)),
    law_apply R hR hL S a hA]
  apply iSup_le
  intro B
  rw [← Measure.map_apply (clampPath_measurable S) hA]
  exact ((boundedBoxLaw_map_clampPath_le
    (BoundedRateLocalization.environment R hR hL (B+1)) B hST a) A).trans
    (le_iSup (fun C => boxLaw R hR hL C S a A) B)

theorem law_restrict_consistent (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} {S T : ℝ≥0}
    (hST : S ≤ T) (a : State d) (escapeS : Exhausts R hR hL S a)
    (escapeT : Exhausts R hR hL T a) :
    (law R hR hL T a).map (clampPath S) = law R hR hL S a := by
  have hS := law_probability R hR hL S a escapeS
  have hT := law_probability R hR hL T a escapeT
  apply Measure.eq_of_le_of_measure_univ_eq (law_map_clampPath_le R hR hL hST a)
  rw [Measure.map_apply (clampPath_measurable S) MeasurableSet.univ,
    preimage_univ, hT.measure_univ, hS.measure_univ]

theorem law_map_clampPath_self (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : State d) :
    (law R hR hL T a).map (clampPath T) = law R hR hL T a := by
  apply Measure.eq_of_le_of_measure_univ_eq (law_map_clampPath_le R hR hL le_rfl a)
  rw [Measure.map_apply (clampPath_measurable T) MeasurableSet.univ, preimage_univ]

theorem boxLaw_endpoint (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (B : ℕ) (T : ℝ≥0) (a b : State d) :
    boxLaw R hR hL B T a {f | PathSpace.eval T f = b} =
      ENNReal.ofReal (finitePushBlock R B T a b) := by
  let E := BoundedRateLocalization.environment R hR hL (B+1)
  rw [boxLaw, boundedBoxLaw_apply E B T a
    (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)]
  rw [finitePushBlock_eq R E.rates B (localized_localRates R B (B+1) le_rfl),
    ofReal_finitePushBlock_eq_pathLaw_box E B T T.2 a b]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, boxEvent,
    DetStructures.Path.JointEvent, PathSpace.eval, clampSample, PathSpace.pathMap, clamp_end]
  rfl

/-- The endpoint is the literal minimal push-block mass from the finite
killed generator exhaustion. No stochasticity premise is used here. -/
theorem law_endpoint (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {d : ℕ} (T : ℝ≥0) (a b : State d) :
    law R hR hL T a {f | PathSpace.eval T f = b} = pushBlockMass R T a b := by
  rw [law_apply R hR hL T a
    (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const), pushBlockMass]
  simp only [boxLaw_endpoint]

/-- Evaluation on the closed real horizon, including its endpoint. -/
def evaluateHorizon {d : ℕ} (T : ℝ≥0) (f : PathSpace.Space (State d))
    (t : Set.Icc (0 : ℝ) (T : ℝ)) : State d :=
  PathSpace.eval t f

theorem evaluateHorizon_measurable {d : ℕ} (T : ℝ≥0) :
    Measurable (evaluateHorizon (d := d) T) :=
  Measurable.of_eval fun t => PathSpace.measurable_eval t

theorem boundedBoxLaw_map_evaluateHorizon (E : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (T : ℝ≥0) (a : State d) :
    (boundedBoxLaw E B T a).map (evaluateHorizon T) = safePathLaw E B T a := by
  ext A hA
  rw [Measure.map_apply (evaluateHorizon_measurable T) hA, boundedBoxLaw_apply E B T a
    (hA.preimage (evaluateHorizon_measurable T)), safePathLaw_apply E B T a A hA]
  have he : (fun ω => evaluateHorizon T (clampSample T ω)) = evalPath (α := State d) T := by
    funext ω t
    change DetStructures.Path.timeState (clamp T t) ω =
      DetStructures.Path.timeState (t : ℝ) ω
    rw [clamp_eq T t.property.1 t.property.2]
  rw [preimage_preimage, he]
  rfl

theorem law_map_evaluateHorizon_apply (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : State d)
    {A : Set (Set.Icc (0 : ℝ) (T : ℝ) → State d)} (hA : MeasurableSet A) :
    (law R hR hL T a).map (evaluateHorizon T) A = ⨆ B,
      safePathLaw (BoundedRateLocalization.environment R hR hL (B+1)) B T a A := by
  rw [Measure.map_apply (evaluateHorizon_measurable T) hA,
    law_apply R hR hL T a (hA.preimage (evaluateHorizon_measurable T))]
  congr 1
  funext B
  rw [boxLaw, ← Measure.map_apply (evaluateHorizon_measurable T) hA,
    boundedBoxLaw_map_evaluateHorizon]

theorem measure_eq_of_map_val_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ ν : Measure (PathSpace.Space α)}
    (h : μ.map (Subtype.val : PathSpace.Space α → ℝ → α) = ν.map Subtype.val) :
    μ = ν := by
  ext A hA
  obtain ⟨V, hV, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hV, h,
    Measure.map_apply measurable_subtype_coe hV]

/-- The entire extended typed path law is determined by its closed-horizon
evaluations once both measures are clamped. -/
theorem map_clampPath_eq_of_map_evaluateHorizon_eq {d : ℕ}
    (T : ℝ≥0) {μ ν : Measure (PathSpace.Space (State d))}
    (h : μ.map (evaluateHorizon T) = ν.map (evaluateHorizon T)) :
    μ.map (clampPath T) = ν.map (clampPath T) := by
  apply measure_eq_of_map_val_eq
  have he := congrArg (fun μ => μ.map (extendEval T)) h
  rw [Measure.map_map (extendEval_measurable T) (evaluateHorizon_measurable T),
    Measure.map_map (extendEval_measurable T) (evaluateHorizon_measurable T)] at he
  rw [Measure.map_map measurable_subtype_coe (clampPath_measurable T),
    Measure.map_map measurable_subtype_coe (clampPath_measurable T)]
  exact he

end KM.NaturalAlternatingHorizon
