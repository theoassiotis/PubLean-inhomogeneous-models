module
public import KM.Graphical.UnboundedKilledPaths

/-! An actual cemetery-valued killed process for the original independent
natural half-line graphical paths. An explicit measurable null exceptional
set is replaced by the constant initial trajectory. The resulting row paths
are genuinely càdlàg on every sample; they agree with the original independent
paths simultaneously at every real time almost surely. Whole-path measures
use the evaluation sigma algebra, with no Skorokhod Borel assertion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.NaturalKilledProcess

abbrev Row (n : ℕ) := Fin n → ℤ

def Safe {n : ℕ} (a : Row n) : Prop := StrictMono a ∧ ∀ i, 0 ≤ a i

abbrev Live (n : ℕ) := {a : Row n // Safe a}
abbrev State (n : ℕ) := Option (Live n)

instance (n : ℕ) : TopologicalSpace (State n) := ⊥
instance (n : ℕ) : DiscreteTopology (State n) := ⟨rfl⟩
instance (n : ℕ) : MeasurableSpace (State n) := ⊤
instance (n : ℕ) : MeasurableSingletonClass (State n) := ⟨fun _ => trivial⟩

/-- The actual property whose exceptional set is removed. -/
def Regular (R : Rates) {n : ℕ} (a : Fin n → ℕ) (ω : NaturalIndependentPaths.Sample n) : Prop :=
  ∀ i, IsCadlag (fun t : ℝ => NaturalIndependentPaths.process R a t ω i) ∧
    ∀ t : ℝ, 0 ≤ NaturalIndependentPaths.process R a t ω i

/-- Complement of an actual measurable hull of the actual bad-path set. -/
def regularSet (R : Rates) {n : ℕ} (a : Fin n → ℕ) : Set (NaturalIndependentPaths.Sample n) :=
  (toMeasurable (NaturalIndependentPaths.law R n) {ω | ¬ Regular R a ω})ᶜ

theorem measurableSet_regularSet (R : Rates) {n : ℕ} (a : Fin n → ℕ) :
    MeasurableSet (regularSet R a) := (measurableSet_toMeasurable _ _).compl

theorem regular_of_mem {R : Rates} {n : ℕ} {a : Fin n → ℕ} {ω : NaturalIndependentPaths.Sample n}
    (hω : ω ∈ regularSet R a) : Regular R a ω := by
  by_contra hn
  exact hω (subset_toMeasurable _ _ hn)

theorem ae_regularSet (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ω ∈ regularSet R a := by
  have hr : ∀ᵐ ω ∂NaturalIndependentPaths.law R n, Regular R a ω := by
    filter_upwards [NaturalIndependentPaths.ae_path_properties R hR hL hN a] with ω hω i
    exact ⟨(hω i).2.2, (hω i).2.1⟩
  rw [ae_iff] at hr ⊢
  have he : {ω | ω ∉ regularSet R a} =
      toMeasurable (NaturalIndependentPaths.law R n) {ω | ¬ Regular R a ω} := by
    ext ω
    simp only [regularSet, Set.mem_compl_iff, not_not, Set.mem_ofPred_eq]
  rw [he, measure_toMeasurable]
  exact hr

/-- The original independent row, with the explicit null-set modification. -/
def underlying (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) : Row n :=
  if ω ∈ regularSet R a then NaturalIndependentPaths.process R a t ω else fun i => (a i : ℤ)

theorem underlying_measurable (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    Measurable (underlying R a t) :=
  (NaturalIndependentPaths.process_measurable R a t).ite (measurableSet_regularSet R a) measurable_const

theorem ae_underlying_eq (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ t : ℝ,
      underlying R a t ω = NaturalIndependentPaths.process R a t ω := by
  filter_upwards [ae_regularSet R hR hL hN a] with ω hω t
  simp only [underlying, hω, ite_true]

theorem underlying_nonneg (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) (i : Fin n) : 0 ≤ underlying R a t ω i := by
  by_cases hω : ω ∈ regularSet R a
  · simpa only [underlying, hω, ite_true] using (regular_of_mem hω i).2 t
  · simp only [underlying, hω, ite_false, Nat.cast_nonneg]

theorem underlying_before (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) (ht : t ≤ 0)
    (ω : NaturalIndependentPaths.Sample n) : underlying R a t ω = fun i => (a i : ℤ) := by
  by_cases hω : ω ∈ regularSet R a
  · simp only [underlying, hω, ite_true]
    funext i
    exact NaturalGraphicalStabilization.flow_before R 0 t ht (a i) (ω i)
  · simp only [underlying, hω, ite_false]

theorem underlying_cadlag (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (ω : NaturalIndependentPaths.Sample n) : IsCadlag (fun t : ℝ => underlying R a t ω) := by
  by_cases hω : ω ∈ regularSet R a
  · simp only [underlying, hω, ite_true]
    constructor
    · intro t
      exact continuousWithinAt_pi.mpr fun i => (regular_of_mem hω i).1.isRightContinuous t
    · intro t
      choose z hz using fun i => (regular_of_mem hω i).1.tendsto_nhdsLT t
      exact ⟨z, tendsto_pi_nhds.mpr hz⟩
  · simpa only [underlying, hω, ite_false] using
      (IsCadlag.const : IsCadlag (fun _ : ℝ => fun i => (a i : ℤ)))

/-- Closed-time survival: killing occurs at the first unsafe time, including
at time zero. Negative times use the zero-horizon convention. -/
def survival (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    Set (NaturalIndependentPaths.Sample n) :=
  {ω | ∀ s : ℝ, 0 ≤ s → s ≤ max t 0 → Safe (underlying R a s ω)}

theorem measurableSet_survival (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    MeasurableSet (survival R a t) := by
  have he : survival R a t =
      {ω | Safe (underlying R a (max t 0) ω)} ∩
        ⋂ q : ℚ, {ω | 0 ≤ q → (q : ℝ) < max t 0 → Safe (underlying R a q ω)} := by
    ext ω
    simp only [survival, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact RationalSafety.safety_iff_rat (fun s => underlying R a s ω)
      (underlying_cadlag R a ω).isRightContinuous Safe (max t 0) (le_max_right _ _)
  rw [he]
  have hsafe : MeasurableSet {v : Row n | Safe v} := (Set.to_countable _).measurableSet
  apply MeasurableSet.inter (hsafe.preimage (underlying_measurable R a _))
  apply MeasurableSet.iInter
  intro q
  by_cases hq : 0 ≤ q ∧ (q : ℝ) < max t 0
  · simp only [hq.1,hq.2,true_implies]
    convert (underlying_measurable R a (q : ℝ)) hsafe using 1
    rfl
  · simp only [← and_imp,hq,false_implies,Set.ofPred_true,MeasurableSet.univ]

theorem survival_antitone (R : Rates) {n : ℕ} (a : Fin n → ℕ) :
    Antitone (survival R a) := by
  intro s t hst ω hω u hu hut
  exact hω u hu (hut.trans (max_le_max_right 0 hst))

/-- An explicit live-row inclusion, returning the cemetery for unsafe rows. -/
def pack {n : ℕ} (a : Row n) : State n := if h : Safe a then some ⟨a,h⟩ else none

theorem pack_eq_some_iff {n : ℕ} (a : Row n) (y : Live n) : pack a = some y ↔ a = y.val := by
  by_cases ha : Safe a
  · simp [pack,ha,Subtype.ext_iff]
  · have he : a ≠ y.val := fun he => ha (he ▸ y.property)
    simp [pack,ha,he]

/-- Actual killed process on the independent complete clock fields. -/
def process (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) : State n :=
  if ω ∈ survival R a t then pack (underlying R a t ω) else none

theorem process_measurable (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    Measurable (process R a t) :=
  ((measurable_of_countable pack).comp (underlying_measurable R a t)).ite
    (measurableSet_survival R a t) measurable_const

theorem process_eq_some_iff (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) (y : Live n) :
    process R a t ω = some y ↔ underlying R a t ω = y.val ∧ ω ∈ survival R a t := by
  by_cases hs : ω ∈ survival R a t <;> simp [process,hs,pack_eq_some_iff]

theorem safe_of_survival (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) (hs : ω ∈ survival R a t) :
    Safe (underlying R a t ω) := by
  by_cases ht : 0 ≤ t
  · exact hs t ht (le_max_left _ _)
  · rw [underlying_before R a t (not_le.mp ht).le ω]
    have h0 := hs 0 le_rfl (le_max_right _ _)
    simpa only [underlying_before R a 0 le_rfl ω] using h0

theorem process_eq_none_iff (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample n) :
    process R a t ω = none ↔ ω ∉ survival R a t := by
  by_cases hs : ω ∈ survival R a t
  · simp [process,hs,pack,safe_of_survival R a t ω hs]
  · simp [process,hs]

theorem process_absorbing (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (ω : NaturalIndependentPaths.Sample n) {s t : ℝ} (hst : s ≤ t)
    (hs : process R a s ω = none) : process R a t ω = none := by
  rw [process_eq_none_iff] at hs ⊢
  exact fun ht => hs (survival_antitone R a hst ht)


/-- All negative times and zero have the explicit initial-state convention. -/
theorem process_before (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) (ht : t ≤ 0)
    (ω : NaturalIndependentPaths.Sample n) : process R a t ω = pack (fun i => (a i : ℤ)) := by
  have hs : ω ∈ survival R a t ↔ Safe (fun i => (a i : ℤ)) := by
    constructor
    · intro h
      simpa only [underlying_before R a 0 le_rfl ω] using h 0 le_rfl (le_max_right _ _)
    · intro h u hu hut
      have hu0 : u = 0 := by rw [max_eq_right ht] at hut; exact le_antisymm hut hu
      simpa only [hu0,underlying_before R a 0 le_rfl ω] using h
  by_cases ha : Safe (fun i => (a i : ℤ))
  · simp only [process,hs.mpr ha,ite_true,underlying_before R a t ht ω]
  · have hn : ω ∉ survival R a t := fun h => ha (hs.mp h)
    simp only [process,hn,ite_false,pack,dite_eq_right ha]

/-- An increasing natural row is a literal live state. -/
def initial {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) : Live n :=
  ⟨fun i => (a i : ℤ), (by
    constructor
    · intro i j hij
      change (a i : ℤ) < (a j : ℤ)
      exact_mod_cast ha hij
    · exact fun i => Nat.cast_nonneg _)⟩

theorem process_initial (R : Rates) {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (ω : NaturalIndependentPaths.Sample n) : process R a 0 ω = some (initial a ha) := by
  rw [process_before R a 0 le_rfl ω,pack_eq_some_iff]
  rfl

/-- The new closed-real-time survival is the original measurable survival,
simultaneously for all nonnegative horizons on the same probability-one set. -/
theorem ae_survival_eq_original (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ t : ℝ, 0 ≤ t →
      (ω ∈ survival R a t ↔ ω ∈ NaturalIndependentPaths.survival R a t) := by
  filter_upwards [ae_underlying_eq R hR hL hN a,
    NaturalIndependentPaths.ae_path_properties R hR hL hN a] with ω he hp t ht
  rw [NaturalIndependentPaths.survival_iff_of_cadlag R a t ht ω (fun i => (hp i).2.2)]
  change (∀ u, 0 ≤ u → u ≤ max t 0 → Safe (underlying R a u ω)) ↔ _
  simp only [max_eq_left ht]
  constructor
  · intro hs u hu hut
    simpa only [he u] using (hs u hu hut).1
  · intro hs u hu hut
    rw [he u]
    exact ⟨hs u hu hut, fun i => (hp i).2.1 u⟩

/-- Actual whole real-time evaluation-path map, including the cemetery. -/
def pathMap (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (ω : NaturalIndependentPaths.Sample n) (t : ℝ) : State n := process R a t ω

theorem pathMap_measurable (R : Rates) {n : ℕ} (a : Fin n → ℕ) : Measurable (pathMap R a) :=
  Measurable.of_eval fun t => process_measurable R a t

/-- A probability measure on whole cemetery-valued evaluation paths. -/
def pathLaw (R : Rates) {n : ℕ} (a : Fin n → ℕ) : Measure (ℝ → State n) :=
  (NaturalIndependentPaths.law R n).map (pathMap R a)

instance pathLaw_probability (R : Rates) {n : ℕ} (a : Fin n → ℕ) :
    IsProbabilityMeasure (pathLaw R a) := by
  unfold pathLaw
  exact (Measure.isProbabilityMeasure_map_iff (pathMap_measurable R a).aemeasurable).mpr inferInstance

/-- The actual killed paths are càdlàg on every sample, including the
explicit exceptional-sample convention. -/
theorem process_cadlag (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (ω : NaturalIndependentPaths.Sample n) : IsCadlag (fun t : ℝ => process R a t ω) := by
  constructor
  · intro t
    rw [ContinuousWithinAt,nhds_discrete,tendsto_pure]
    by_cases ht0 : t < 0
    · filter_upwards [(show ∀ᶠ u : ℝ in 𝓝 t, u < 0 from Iio_mem_nhds ht0).filter_mono nhdsWithin_le_nhds] with u hu
      rw [process_before R a u hu.le ω,process_before R a t ht0.le ω]
    · have ht : 0 ≤ t := le_of_not_gt ht0
      by_cases hs : ω ∈ survival R a t
      · have hf := (underlying_cadlag R a ω).isRightContinuous t
        rw [ContinuousWithinAt,nhds_discrete,tendsto_pure] at hf
        obtain ⟨v,htv,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
        filter_upwards [Ioo_mem_nhdsGT htv] with u hu
        have hu0 : 0 ≤ u := ht.trans hu.1.le
        have hsu : ω ∈ survival R a u := by
          intro s hs0 hsu
          rw [max_eq_left hu0] at hsu
          by_cases hst : s ≤ t
          · exact hs s hs0 (hst.trans (le_max_left _ _))
          · have he := hv ⟨lt_of_not_ge hst,hsu.trans_lt hu.2⟩
            rw [he]
            exact safe_of_survival R a t ω hs
        have he : underlying R a u ω = underlying R a t ω := hv hu
        simp only [process,hs,hsu,ite_true,he]
      · have hnone := (process_eq_none_iff R a t ω).mpr hs
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [process_absorbing R a ω (show t ≤ u from hu.le) hnone,hnone]
  · intro t
    by_cases hd : ∃ s : ℝ, s < t ∧ process R a s ω = none
    · obtain ⟨s,hst,hs⟩ := hd
      refine ⟨none, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hst] with u hu
      exact (process_absorbing R a ω hu.1.le hs).symm
    · obtain ⟨z,hz⟩ := (underlying_cadlag R a ω).tendsto_nhdsLT t
      have hpack : Tendsto (fun u => pack (underlying R a u ω)) (𝓝[<] t) (𝓝 (pack z)) :=
        (continuous_of_discreteTopology : Continuous (@pack n)).tendsto z |>.comp hz
      refine ⟨pack z,hpack.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hs : ω ∈ survival R a u := by
        by_contra hn
        exact hd ⟨u,hu,(process_eq_none_iff R a u ω).mpr hn⟩
      simp only [process,hs,ite_true]

/-- Actual probability law on càdlàg paths with the inherited evaluation
sigma algebra. This is stronger than merely having measurable endpoints. -/
def cadlagLaw (R : Rates) {n : ℕ} (a : Fin n → ℕ) : Measure (PathSpace.Space (State n)) :=
  PathSpace.processLaw (NaturalIndependentPaths.law R n) (process R a) (process_cadlag R a)

instance cadlagLaw_probability (R : Rates) {n : ℕ} (a : Fin n → ℕ) :
    IsProbabilityMeasure (cadlagLaw R a) :=
  PathSpace.processLaw_probability _ _ _ (process_measurable R a)

theorem cadlagLaw_map_eval (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    (cadlagLaw R a).map (PathSpace.eval t) =
      (NaturalIndependentPaths.law R n).map (process R a t) :=
  PathSpace.processLaw_map_eval _ _ _ (process_measurable R a) t

                                                                        
def chamberLive {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) : Live n :=
  ⟨UnboundedKilledPaths.chamberIntegers x, (by
    constructor
    · intro i j hij
      exact x.property hij
    · intro i
      change 0 ≤ (x.val i).val
      simpa [InLattice,hL] using (x.val i).property)⟩

/-- The live endpoint probability is `UnboundedKilledPaths.killedPathLaw_eq_kmDet`;
the comparison retains complete closed-time survival. -/
theorem pathLaw_live_endpoint {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    pathLaw R (UnboundedKilledPaths.chamberNaturals x)
      {f | f t = some (chamberLive hL y)} = ENNReal.ofReal (kmDet R false t x y) := by
  rw [pathLaw,Measure.map_apply (pathMap_measurable R _)
    (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
  rw [← UnboundedKilledPaths.killedPathLaw_eq_kmDet hR hL hN n t ht x y]
  rw [NaturalIndependentPaths.killedPathLaw_apply R _ t _
    (measurableSet_eq_fun (measurable_pi_apply t.toNNReal) measurable_const)]
  apply measure_congr
  filter_upwards [ae_underlying_eq R hR hL hN (UnboundedKilledPaths.chamberNaturals x),
    ae_survival_eq_original R hR hL hN (UnboundedKilledPaths.chamberNaturals x)] with ω he hs
  apply propext
  change process R _ t ω = some (chamberLive hL y) ↔ _
  rw [process_eq_some_iff, he t,hs t ht]
  simp only [NaturalIndependentPaths.pathMap,Real.coe_toNNReal t ht,chamberLive,
    Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq]

/-- Live probability is the complete survival mass, not just a particular endpoint. -/
theorem pathLaw_live_mass (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    pathLaw R a {f | f t ≠ none} = NaturalIndependentPaths.law R n (survival R a t) := by
  have heq : MeasurableSet {f : ℝ → State n | f t = none} :=
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  have hm : MeasurableSet {f : ℝ → State n | f t ≠ none} := by
    convert heq.compl using 1
    rfl
  rw [pathLaw,Measure.map_apply (pathMap_measurable R a) hm]
  congr 1
  ext ω
  change process R a t ω ≠ none ↔ ω ∈ survival R a t
  exact (not_congr (process_eq_none_iff R a t ω)).trans not_not

/-- Cemetery and live probabilities partition one. -/
theorem pathLaw_cemetery_add_live (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    pathLaw R a {f | f t = none} + pathLaw R a {f | f t ≠ none} = 1 := by
  convert (measure_add_measure_compl (μ := pathLaw R a)
    (measurableSet_eq_fun (measurable_pi_apply t) (measurable_const (a := (none : State n))))) using 1
  · rfl
  · exact measure_univ.symm

/-- ENNReal subtraction is justified by a finite probability measure. -/
theorem pathLaw_cemetery_mass (R : Rates) {n : ℕ} (a : Fin n → ℕ) (t : ℝ) :
    pathLaw R a {f | f t = none} = 1 - NaturalIndependentPaths.law R n (survival R a t) := by
  rw [← pathLaw_live_mass R a t]
  have heq : MeasurableSet {f : ℝ → State n | f t = none} :=
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  have hm : MeasurableSet {f : ℝ → State n | f t ≠ none} := by
    convert heq.compl using 1
    rfl
  have h := measure_compl (μ := pathLaw R a) hm (measure_ne_top _ _)
  convert h using 1
  · congr 1
    ext f
    simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_not]
  · rw [measure_univ]


/-- Closed-time collision detection includes a collision at the terminal
endpoint. Nonnegativity is already enforced by the actual underlying paths. -/
theorem process_cemetery_iff_collision (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (t : ℝ) (ht : 0 ≤ t) (ω : NaturalIndependentPaths.Sample n) :
    process R a t ω = none ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ ¬ StrictMono (underlying R a s ω) := by
  rw [process_eq_none_iff]
  change (¬ ∀ s, 0 ≤ s → s ≤ max t 0 → Safe (underlying R a s ω)) ↔ _
  simp only [max_eq_left ht,not_forall,exists_prop]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have hn : ∀ i, 0 ≤ underlying R a s ω i := underlying_nonneg R a s ω
  simp [Safe,hn]

/-- This is literal killing of the original independent paths, on one
common event for every real collision time and every nonnegative horizon. -/
theorem ae_cemetery_iff_original_collision (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ t : ℝ, 0 ≤ t →
      (process R a t ω = none ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
        ¬ StrictMono (NaturalIndependentPaths.process R a s ω)) := by
  filter_upwards [ae_underlying_eq R hR hL hN a] with ω he t ht
  rw [process_cemetery_iff_collision R a t ht ω]
  simp only [he]

theorem process_initial_chamber {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) (ω : NaturalIndependentPaths.Sample n) :
    process R (UnboundedKilledPaths.chamberNaturals x) 0 ω = some (chamberLive hL x) := by
  rw [process_before R _ 0 le_rfl ω,pack_eq_some_iff]
  exact UnboundedKilledPaths.chamberNaturals_cast hL x

/-- With zero particles no collision occurs and the cemetery is never reached. -/
theorem process_empty (R : Rates) (a : Fin 0 → ℕ) (t : ℝ)
    (ω : NaturalIndependentPaths.Sample 0) (y : Live 0) : process R a t ω = some y := by
  rw [process_eq_some_iff]
  refine ⟨Subsingleton.elim _ _, ?_⟩
  intro s _ _
  constructor
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

/-- Literal inverse conversion of a live state to the source chamber. -/
def liveChamber {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (y : Live n) :
    Chamber R.lattice n :=
  ⟨fun i => ⟨y.val i, by simp only [InLattice,hL]; exact Or.inr (y.property.2 i)⟩,
    fun i j hij => y.property.1 hij⟩

theorem chamberLive_injective {R : Rates} (hL : R.lattice = .halfLine) (n : ℕ) :
    Function.Injective (@chamberLive R hL n) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) i

@[simp] theorem chamberLive_liveChamber {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (y : Live n) : chamberLive hL (liveChamber hL y) = y := by
  apply Subtype.ext
  rfl

/-- The complete live mass is the sum over all live chamber endpoints. -/
theorem pathLaw_live_mass_eq_tsum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    pathLaw R (UnboundedKilledPaths.chamberNaturals x) {f | f t ≠ none} =
      ∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R false t x y) := by
  let A := fun y : Chamber R.lattice n => {f : ℝ → State n | f t = some (chamberLive hL y)}
  have hm (y : Chamber R.lattice n) : MeasurableSet (A y) :=
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  have hd : Pairwise (fun y z : Chamber R.lattice n => Disjoint (A y) (A z)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro f hy hz
    exact hyz (chamberLive_injective hL n (Option.some.inj (hy.symm.trans hz)))
  have hu : (⋃ y, A y) = {f : ℝ → State n | f t ≠ none} := by
    ext f
    constructor
    · intro h
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp h
      change f t ≠ none
      change f t = some (chamberLive hL y) at hy
      rw [hy]
      exact Option.some_ne_none _
    · intro h
      cases he : f t with
      | none => exact (h he).elim
      | some y =>
        apply Set.mem_iUnion.mpr
        exact ⟨liveChamber hL y, by simp only [A,Set.mem_ofPred_eq,chamberLive_liveChamber,he]⟩
  rw [← hu,measure_iUnion hd hm]
  exact tsum_congr (fun y => pathLaw_live_endpoint hR hL hN n t ht x y)

/-- Cemetery probability is one minus the total KM live endpoint mass.
The ENNReal formula follows from the already proved probability partition. -/
theorem pathLaw_cemetery_eq_one_sub_tsum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    pathLaw R (UnboundedKilledPaths.chamberNaturals x) {f | f t = none} =
      1 - ∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R false t x y) := by
  rw [← pathLaw_live_mass_eq_tsum hR hL hN n t ht x]
  rw [pathLaw_live_mass,pathLaw_cemetery_mass]

/-- Forgetting the càdlàg proof gives exactly the complete evaluation-path law. -/
theorem cadlagLaw_map_coe (R : Rates) {n : ℕ} (a : Fin n → ℕ) :
    (cadlagLaw R a).map Subtype.val = pathLaw R a := by
  rw [cadlagLaw,PathSpace.processLaw,
    Measure.map_map measurable_subtype_coe (PathSpace.measurable_pathMap _ _ (process_measurable R a))]
  rfl

/-- The genuine càdlàg path-space law has the same literal KM endpoint mass. -/
theorem cadlagLaw_live_endpoint {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)
      {f | PathSpace.eval t f = some (chamberLive hL y)} = ENNReal.ofReal (kmDet R false t x y) := by
  rw [← pathLaw_live_endpoint hR hL hN n t ht x y,← cadlagLaw_map_coe]
  rw [Measure.map_apply measurable_subtype_coe
    (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
  rfl

#print axioms ae_underlying_eq
#print axioms process_absorbing
#print axioms process_cadlag
#print axioms pathLaw_live_endpoint
#print axioms pathLaw_cemetery_eq_one_sub_tsum
#print axioms cadlagLaw_probability
#print axioms cadlagLaw_live_endpoint
end KM.Graphical.NaturalKilledProcess
