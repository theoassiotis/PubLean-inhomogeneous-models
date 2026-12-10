module

public import KM.Graphical.AdmissibleKilledLocalization

/-! A càdlàg cemetery-valued process from the genuine independent row laws.
Its survival predicate requires live, strictly increasing integer coordinates
at every real time in the closed horizon. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace KM.Graphical.AdmissibleKilledProcess
open UnboundedKilledPaths (observation observation_iff chamberIntegers)
open AdmissibleKilledLocalization (chamber_valid liveEndpointEvent)

abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Live (R : Rates) (n : ℕ) := {a : Row n // validConfig R a}
abbrev State (R : Rates) (n : ℕ) := Option (Live R n)

instance (R : Rates) (n : ℕ) : TopologicalSpace (State R n) := ⊥
instance (R : Rates) (n : ℕ) : DiscreteTopology (State R n) := ⟨rfl⟩
instance (R : Rates) (n : ℕ) : MeasurableSpace (State R n) := ⊤
instance (R : Rates) (n : ℕ) : MeasurableSingletonClass (State R n) := ⟨fun _ => trivial⟩

def chamberLive {R : Rates} {n : ℕ} (x : Chamber R.lattice n) : Live R n :=
  ⟨chamberIntegers x, chamber_valid x⟩

def liveChamber {R : Rates} {n : ℕ} (z : Live R n) : Chamber R.lattice n :=
  ⟨fun i => ⟨z.val i, z.property.2 i⟩, z.property.1⟩

@[simp] theorem chamberLive_liveChamber {R : Rates} {n : ℕ} (z : Live R n) :
    chamberLive (R := R) (liveChamber z) = z := rfl

@[simp] theorem liveChamber_chamberLive {R : Rates} {n : ℕ} (x : Chamber R.lattice n) :
    liveChamber (R := R) (chamberLive x) = x := rfl

def survival (R : Rates) {n : ℕ} (t : ℝ) : Set (PathSpace.Space (Row n)) :=
  {f | ∀ s : ℝ, 0 ≤ s → s ≤ max t 0 → validConfig R (PathSpace.eval s f)}

theorem measurableSet_survival (R : Rates) (n : ℕ) (t : ℝ) :
    MeasurableSet (survival R (n := n) t) :=
  RationalSafety.measurableSet_safety (validConfig R) (Set.to_countable _).measurableSet
    (max t 0) (le_max_right _ _)

theorem survival_antitone (R : Rates) (n : ℕ) : Antitone (survival R (n := n)) := by
  intro s t hst f hf u hu hus
  exact hf u hu (hus.trans (max_le_max_right 0 hst))

def pack (R : Rates) {n : ℕ} (a : Row n) : State R n := by
  classical
  exact if h : validConfig R a then some ⟨a,h⟩ else none

theorem pack_eq_some_iff {R : Rates} {n : ℕ} (a : Row n) (y : Live R n) :
    pack R a = some y ↔ a = y.val := by
  classical
  by_cases ha : validConfig R a
  · simp [pack, ha, Subtype.ext_iff]
  · have he : a ≠ y.val := fun he => ha (he ▸ y.property)
    simp [pack, ha, he]

/-- Negative observation times use the killed process's time-zero value. -/
def process (R : Rates) {n : ℕ} (t : ℝ) (f : PathSpace.Space (Row n)) : State R n := by
  classical
  exact if f ∈ survival R t then pack R (PathSpace.eval (max t 0) f) else none

theorem process_measurable (R : Rates) {n : ℕ} (t : ℝ) :
    Measurable (process R (n := n) t) :=
  ((measurable_of_countable (pack R)).comp (PathSpace.measurable_eval _)).ite
    (measurableSet_survival R n t) measurable_const

theorem process_eq_some_iff {R : Rates} {n : ℕ} (t : ℝ)
    (f : PathSpace.Space (Row n)) (y : Live R n) :
    process R t f = some y ↔ PathSpace.eval (max t 0) f = y.val ∧ f ∈ survival R t := by
  classical
  by_cases hs : f ∈ survival R t <;> simp [process, hs, pack_eq_some_iff]

theorem process_eq_none_iff {R : Rates} {n : ℕ} (t : ℝ)
    (f : PathSpace.Space (Row n)) :
    process R t f = none ↔ f ∉ survival R t := by
  classical
  by_cases hs : f ∈ survival R t
  · have hv := hs (max t 0) (le_max_right _ _) le_rfl
    simp [process, hs, pack, hv]
  · simp [process, hs]

theorem process_absorbing {R : Rates} {n : ℕ} (f : PathSpace.Space (Row n))
    {s t : ℝ} (hst : s ≤ t) (hs : process R s f = none) : process R t f = none :=
  (process_eq_none_iff t f).mpr fun ht =>
    (process_eq_none_iff s f).mp hs (survival_antitone R n hst ht)

theorem process_before {R : Rates} {n : ℕ} (f : PathSpace.Space (Row n))
    {t : ℝ} (ht : t ≤ 0) : process R t f = process R 0 f := by
  classical
  simp [process, survival, max_eq_right ht]

theorem process_cadlag (R : Rates) {n : ℕ} (f : PathSpace.Space (Row n)) :
    IsCadlag (fun t : ℝ => process R t f) := by
  classical
  constructor
  · intro t
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    by_cases ht0 : t < 0
    · filter_upwards [(show ∀ᶠ u : ℝ in 𝓝 t, u < 0 from Iio_mem_nhds ht0).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)] with u hu
      exact (process_before f hu.le).trans (process_before f ht0.le).symm
    · have ht : 0 ≤ t := le_of_not_gt ht0
      by_cases hs : f ∈ survival R t
      · have hf := f.property.isRightContinuous t
        rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hf
        obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
        filter_upwards [Ioo_mem_nhdsGT htv] with u hu
        have hu0 : 0 ≤ u := ht.trans hu.1.le
        have hsu : f ∈ survival R u := by
          intro s hs0 hsu
          rw [max_eq_left hu0] at hsu
          by_cases hst : s ≤ t
          · exact hs s hs0 (hst.trans (le_max_left _ _))
          · have he : PathSpace.eval s f = PathSpace.eval t f :=
              hv ⟨lt_of_not_ge hst, hsu.trans_lt hu.2⟩
            rw [he]
            exact hs t ht (le_max_left _ _)
        have he : PathSpace.eval u f = PathSpace.eval t f := hv hu
        simp [process, hs, hsu, max_eq_left ht, max_eq_left hu0, he]
      · have hnone := (process_eq_none_iff t f).mpr hs
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (process_absorbing f (show t ≤ u from hu.le) hnone).trans hnone.symm
  · intro t
    by_cases ht : t ≤ 0
    · refine ⟨process R 0 f, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (process_before f ((show u < t from hu).le.trans ht)).symm
    · have ht0 := lt_of_not_ge ht
      by_cases hd : ∃ s : ℝ, s < t ∧ process R s f = none
      · obtain ⟨s, hst, hs⟩ := hd
        refine ⟨none, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hst] with u hu
        exact (process_absorbing f hu.1.le hs).symm
      · obtain ⟨z, hz⟩ := f.property.tendsto_nhdsLT t
        have hpack : Tendsto (fun u => pack R (PathSpace.eval u f)) (𝓝[<] t) (𝓝 (pack R z)) :=
          (continuous_of_discreteTopology : Continuous (pack R)).tendsto z |>.comp hz
        refine ⟨pack R z, hpack.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT ht0] with u hu
        have hs : f ∈ survival R u := by
          by_contra hn
          exact hd ⟨u,hu.2,(process_eq_none_iff u f).mpr hn⟩
        simp [process, hs, max_eq_left hu.1.le]

/-- The actual killed law is the pushforward of the independent càdlàg row
law under the measurable all-horizon killing map. -/
def cadlagLaw (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    Measure (PathSpace.Space (State R n)) :=
  PathSpace.processLaw (AdmissibleIndependentPaths.cadlagPathLaw R dual (chamberIntegers x))
    (process R) (process_cadlag R)

instance cadlagLaw_probability (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    IsProbabilityMeasure (cadlagLaw R dual x) :=
  PathSpace.processLaw_probability _ _ _ (process_measurable R)

theorem cadlagLaw_liveEndpoint (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    cadlagLaw R dual x {f | PathSpace.eval t f = some (chamberLive y)} =
      AdmissibleIndependentPaths.clockLaw R dual n (liveEndpointEvent R dual x y t) := by
  rw [cadlagLaw, PathSpace.processLaw,
    Measure.map_apply (PathSpace.measurable_pathMap _ _ (process_measurable R))
      (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const),
    AdmissibleIndependentPaths.cadlagPathLaw,
    Measure.map_apply (AdmissibleIndependentPaths.cadlagPathMap_measurable R dual _)
      ((PathSpace.measurable_pathMap _ _ (process_measurable R))
        (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const))]
  apply measure_congr
  filter_upwards [AdmissibleIndependentPaths.ae_joint_agreement R hA dual (chamberIntegers x),
    AdmissibleKilledLocalization.ae_liveEndpointEvent_iff R hA dual x y t ht] with ω hω he
  apply propext
  change (process R t (AdmissibleIndependentPaths.cadlagPathMap R dual (chamberIntegers x) ω) =
    some (chamberLive y)) ↔ ω ∈ liveEndpointEvent R dual x y t
  rw [process_eq_some_iff, max_eq_left ht, he]
  simp only [chamberLive, survival, mem_ofPred_eq, max_eq_left ht, hω]

#print axioms process_cadlag
#print axioms cadlagLaw_liveEndpoint

end KM.Graphical.AdmissibleKilledProcess
