module

public import KM.Graphical.DualInfimumRegularity
public import KM.Graphical.DualInfimumLaw

/-! Literal reversed timed drivers, endpoint values and càglàd path
probabilities. The continuous start at a deterministic terminal time is
an almost-sure statement. The samplewise paths retain the strict reversed
observation cutoff even at random arrow times. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped NNReal Topology
namespace KM.Graphical.DualInfimumRegularity
open InfiniteFlow NaturalProperFlow FiniteFlow FiniteArrows

theorem primalRun_eq_dualRun_add_one (A : List Arrow) (y : ℤ) :
    DualInfimumInverse.primalRun A y = dualRun A (y - 1) + 1 := by
  let u := DualInfimumInverse.primalRun A y
  let z := dualRun A (y - 1)
  have he (x : ℤ) : u ≤ x ↔ ¬ x ≤ z := by
    rw [← DualInfimumInverse.run_ge_iff, ← run_le_iff]
    omega
  have hlo := (he u).mp le_rfl
  have hhi := (he (z+1)).mpr (not_le.mpr (by omega))
  omega

/-- The infimum inverse runs the actual primal arrows strictly before
the reversed observation time. -/
def infBackwardPath (E : List TimedArrow) (y : ℤ) (v : ℝ) : ℤ :=
  DualInfimumInverse.primalRun ((E.filter fun a => decide (-a.1 < v)).map Prod.snd) y

theorem infBackwardPath_eq_add_one (E : List TimedArrow) (y : ℤ) (v : ℝ) :
    infBackwardPath E y v = DualInfiniteFlow.backwardPath E (y-1) v + 1 :=
  primalRun_eq_dualRun_add_one _ _

/-- A single actual dual-clock master list supplies the entire literal
backward primal path, with the strict reversed endpoint convention. -/
theorem infReversePath_eq_master {R : Rates} {ω : Sample}
    (hg : ProperGood (dualRates R) ω) (T : ℝ) (hT : 0 ≤ T) (y : ℤ) :
    ∃ N : ℕ, infReversePath R T y ω =
      infBackwardPath (siteEvents (dualRates R) (box N) 0 T ω) y := by
  obtain ⟨N,hN⟩ := supReversePath_eq_master hg T hT (y-1)
  refine ⟨N,funext fun v => ?_⟩
  rw [infBackwardPath_eq_add_one]
  exact congrArg (· + 1) (congrFun hN v)

theorem supReversePath_start (R : Rates) (T : ℝ) (_hT : 0 ≤ T)
    (y : ℤ) (ω : Sample) {v : ℝ} (hv : v ≤ -T) :
    supReversePath R T y ω v = y := by
  apply DualInfiniteFlow.dualFlow_eq_of_eventually
  refine ⟨0,fun N _ => ?_⟩
  have he : siteEvents R (box N) (max 0 (-v)) T ω = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hm := (mem_siteEvents_iff R (box N) (max 0 (-v)) T ω a).mp ha
    have hh : -v ≤ max 0 (-v) := le_max_right _ _
    linarith [hm.2.1,hm.2.2.1]
  simp [DualInfiniteFlow.finiteDual, he, dualRun]

theorem infReversePath_start (R : Rates) (T : ℝ) (hT : 0 ≤ T)
    (y : ℤ) (ω : Sample) {v : ℝ} (hv : v ≤ -T) :
    infReversePath R T y ω v = y := by
  change supReversePath (dualRates R) T (y-1) ω v + 1 = y
  rw [supReversePath_start (dualRates R) T hT (y-1) ω hv]
  omega

theorem supReversePath_physical (R : Rates) (T s : ℝ) (hs : 0 ≤ s)
    (y : ℤ) (ω : Sample) :
    supReversePath R T y ω (-s) = DualInfiniteFlow.dualFlow R s T y ω := by
  simp [supReversePath, hs]

theorem infReversePath_physical (R : Rates) (T s : ℝ) (hs : 0 ≤ s)
    (y : ℤ) (ω : Sample) :
    infReversePath R T y ω (-s) = DualInfimumInverse.backward R s T y ω := by
  simp [infReversePath, hs]

theorem supReversePath_after (R : Rates) (T : ℝ) (y : ℤ) (ω : Sample)
    {v : ℝ} (hv : 0 ≤ v) :
    supReversePath R T y ω v = DualInfiniteFlow.dualFlow R 0 T y ω := by
  simp only [supReversePath, max_eq_left (neg_nonpos.mpr hv)]

theorem infReversePath_after (R : Rates) (T : ℝ) (y : ℤ) (ω : Sample)
    {v : ℝ} (hv : 0 ≤ v) :
    infReversePath R T y ω v = DualInfimumInverse.backward R 0 T y ω := by
  simp only [infReversePath, max_eq_left (neg_nonpos.mpr hv)]

/-- No arrow at the fixed terminal time gives local constancy across the
reversed start. An arrow at a random terminal time is instead included
as soon as the reversed observation is strictly later. -/
theorem supReversePath_start_locallyConstant {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ)
    (hfree : ∀ x d, ¬ ArrowAt R ω x d T) :
    ∀ᶠ v in 𝓝 (-T), supReversePath R T y ω v = y := by
  obtain ⟨N,hN⟩ := supReversePath_eq_master hg T hT y
  let E := siteEvents R (box N) 0 T ω
  have hlt (a : TimedArrow) (ha : a ∈ E) : -T < -a.1 := by
    have hm := (mem_siteEvents_iff R (box N) 0 T ω a).mp ha
    have hne : a.1 ≠ T := fun he => hfree a.2.site a.2.direction (he ▸ hm.2.2.2)
    linarith [lt_of_le_of_ne hm.2.2.1 hne]
  have he : ∀ᶠ v in 𝓝 (-T), ∀ a ∈ E, v < -a.1 :=
    E.finite_toSet.eventually_all.mpr fun a ha => Iio_mem_nhds (hlt a ha)
  filter_upwards [he] with v hv
  rw [hN, DualInfiniteFlow.backwardPath]
  change dualRun ((E.filter fun a => decide (-a.1 < v)).map Prod.snd) y = y
  have hnil : (E.filter fun a => decide (-a.1 < v)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hm := List.mem_filter.mp ha
    exact not_lt_of_ge (hv a hm.1).le (of_decide_eq_true hm.2)
  simp [hnil, dualRun]

theorem ae_supReversePath_continuousAt_start (R : Rates) (hA : AdmissibleRates R)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂law R, ∀ y : ℤ, ContinuousAt (supReversePath R T y ω) (-T) := by
  filter_upwards [ae_admissible_properGood R hA, DualInfiniteFlow.ae_endpointFree R 0 T]
    with ω hg hf y
  have he : supReversePath R T y ω =ᶠ[𝓝 (-T)] fun _ => y :=
    supReversePath_start_locallyConstant hg T hT y fun x d => (hf x d).2
  rw [ContinuousAt, supReversePath_start R T hT y ω le_rfl]
  exact tendsto_const_nhds.congr' he.symm

/-- The actual backward càglàd path is continuous at its deterministic
start almost surely. The terminal physical observation remains included. -/
theorem ae_infReversePath_continuousAt_start (R : Rates) (hA : AdmissibleRates R)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂law (dualRates R), ∀ y : ℤ, ContinuousAt (infReversePath R T y ω) (-T) := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA,
    DualInfiniteFlow.ae_endpointFree (dualRates R) 0 T] with ω hg hf y
  have he : infReversePath R T y ω =ᶠ[𝓝 (-T)] fun _ => y :=
    (supReversePath_start_locallyConstant hg T hT (y-1) fun x d => (hf x d).2).mono
      fun v hv => show infReversePath R T y ω v = y from by
        change supReversePath (dualRates R) T (y-1) ω v + 1 = y
        rw [hv]
        omega
  rw [ContinuousAt, infReversePath_start R T hT y ω le_rfl]
  exact tendsto_const_nhds.congr' he.symm

abbrev CagladSpace := {f : ℝ → ℤ // IsCaglad f}

theorem exists_measurable_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂μ, ω ∈ E) ∧ ∀ ω ∈ E, p ω := by
  obtain ⟨E,hsub,hE,hnull⟩ := exists_measurable_superset_of_null ((ae_iff.mp hp))
  refine ⟨Eᶜ,hE.compl, ?_, ?_⟩
  · rw [ae_iff]
    simpa only [notMem_compl_iff, ofPred_mem_eq] using hnull
  · exact fun ω hω => not_not.mp (fun h => hω (hsub h))

def modifyCaglad {Ω : Type*} (X : Ω → ℝ → ℤ) (y : ℤ)
    (E : Set Ω) (hE : ∀ ω ∈ E, IsCaglad (X ω)) (ω : Ω) : CagladSpace :=
  ⟨E.piecewise X (fun _ _ => y) ω, by
    by_cases hω : ω ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]
      exact hE ω hω
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      exact ⟨fun _ => tendsto_const_nhds,fun _ => ⟨y,tendsto_const_nhds⟩⟩⟩

/-- Select a measurable full set on which the actual evaluation process
is càglàd, and use a constant path on its null complement. -/
def cagladPathMap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ → ℤ) (y : ℤ) (hX : ∀ᵐ ω ∂μ, IsCaglad (X ω)) : Ω → CagladSpace :=
  let H := exists_measurable_full μ hX
  modifyCaglad X y (Classical.choose H) (Classical.choose_spec H).2.2

theorem cagladPathMap_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ → ℤ) (y : ℤ) (hX : ∀ᵐ ω ∂μ, IsCaglad (X ω))
    (hm : ∀ v, Measurable (fun ω => X ω v)) : Measurable (cagladPathMap μ X y hX) := by
  let H := exists_measurable_full μ hX
  let E := Classical.choose H
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro v
  change Measurable (fun ω => (E.piecewise X (fun _ _ => y) ω) v)
  have he : (fun ω => (E.piecewise X (fun _ _ => y) ω) v) =
      E.piecewise (fun ω => X ω v) (fun _ => y) := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ hω, Set.piecewise_eq_of_mem _ _ _ hω]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω, Set.piecewise_eq_of_notMem _ _ _ hω]
  rw [he]
  exact (hm v).piecewise (Classical.choose_spec H).1 measurable_const

theorem cagladPathMap_ae_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ → ℤ) (y : ℤ) (hX : ∀ᵐ ω ∂μ, IsCaglad (X ω)) :
    (fun ω => (cagladPathMap μ X y hX ω).val) =ᵐ[μ] X := by
  let H := exists_measurable_full μ hX
  let E := Classical.choose H
  filter_upwards [(Classical.choose_spec H).2.1] with ω hω
  change E.piecewise X (fun _ _ => y) ω = X ω
  exact Set.piecewise_eq_of_mem _ _ _ hω

/-- The actual backward process as a map into the càglàd evaluation
space. The samplewise constant modification is confined to a null set. -/
def infPathMap (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Sample → CagladSpace :=
  cagladPathMap (law (dualRates R)) (infReversePath R T y) y
    ((ae_infReversePath_isCaglad R hA).mono fun _ h => h T T.2 y)

theorem infPathMap_measurable (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Measurable (infPathMap R hA T y) :=
  cagladPathMap_measurable _ _ _ _ fun v =>
    DualInfimumInverse.backward_measurable R (max 0 (-v)) T y

theorem infPathMap_ae_eq (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    (fun ω => (infPathMap R hA T y ω).val) =ᵐ[law (dualRates R)] infReversePath R T y :=
  cagladPathMap_ae_eq _ _ _ _

def infPathLaw (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Measure CagladSpace := (law (dualRates R)).map (infPathMap R hA T y)

instance infPathLaw_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    IsProbabilityMeasure (infPathLaw R hA T y) :=
  (Measure.isProbabilityMeasure_map_iff (infPathMap_measurable R hA T y).aemeasurable).mpr
    inferInstance

theorem infPathLaw_map_val (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    (infPathLaw R hA T y).map Subtype.val =
      (law (dualRates R)).map (infReversePath R T y) := by
  rw [infPathLaw, Measure.map_map measurable_subtype_coe (infPathMap_measurable R hA T y)]
  exact Measure.map_congr (infPathMap_ae_eq R hA T y)

/-- The original-clock supremum inverse on the same càglàd evaluation space. -/
def supPathMap (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Sample → CagladSpace :=
  cagladPathMap (law R) (supReversePath R T y) y
    ((ae_supReversePath_isCaglad R hA).mono fun _ h => h T T.2 y)

theorem supPathMap_measurable (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Measurable (supPathMap R hA T y) :=
  cagladPathMap_measurable _ _ _ _ fun v =>
    DualInfiniteFlow.dualFlow_measurable R (max 0 (-v)) T y

theorem supPathMap_ae_eq (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    (fun ω => (supPathMap R hA T y ω).val) =ᵐ[law R] supReversePath R T y :=
  cagladPathMap_ae_eq _ _ _ _

def supPathLaw (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    Measure CagladSpace := (law R).map (supPathMap R hA T y)

instance supPathLaw_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    IsProbabilityMeasure (supPathLaw R hA T y) :=
  (Measure.isProbabilityMeasure_map_iff (supPathMap_measurable R hA T y).aemeasurable).mpr
    inferInstance

theorem supPathLaw_map_val (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ) :
    (supPathLaw R hA T y).map Subtype.val = (law R).map (supReversePath R T y) := by
  rw [supPathLaw, Measure.map_map measurable_subtype_coe (supPathMap_measurable R hA T y)]
  exact Measure.map_congr (supPathMap_ae_eq R hA T y)

abbrev CagladFamilySpace := ℤ → CagladSpace

/-- The countable family is sampled on the same actual dual clock field,
so this law retains the joint histories of all signed labels. -/
def infFamilyPathLaw (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    Measure CagladFamilySpace := (law (dualRates R)).map (fun ω y => infPathMap R hA T y ω)

/-- The countable original-clock supremum family shares one clock sample. -/
def supFamilyPathLaw (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    Measure CagladFamilySpace := (law R).map (fun ω y => supPathMap R hA T y ω)

instance infFamilyPathLaw_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    IsProbabilityMeasure (infFamilyPathLaw R hA T) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun y => infPathMap_measurable R hA T y).aemeasurable).mpr inferInstance

instance supFamilyPathLaw_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    IsProbabilityMeasure (supFamilyPathLaw R hA T) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun y => supPathMap_measurable R hA T y).aemeasurable).mpr inferInstance

/-- Whole path and all labels jointly agree with the unmodified infimum
inverse. The measurable projection carries the entire evaluation law. -/
theorem infFamilyPathLaw_map_val (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    (infFamilyPathLaw R hA T).map (fun f y => (f y).val) =
      (law (dualRates R)).map (fun ω y => infReversePath R T y ω) := by
  have hv : Measurable (fun (f : CagladFamilySpace) y => (f y).val) :=
    Measurable.of_eval fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
  rw [infFamilyPathLaw, Measure.map_map hv (Measurable.of_eval fun y => infPathMap_measurable R hA T y)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun y : ℤ => infPathMap_ae_eq R hA T y)] with ω hω
  exact funext hω

theorem supFamilyPathLaw_map_val (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) :
    (supFamilyPathLaw R hA T).map (fun f y => (f y).val) =
      (law R).map (fun ω y => supReversePath R T y ω) := by
  have hv : Measurable (fun (f : CagladFamilySpace) y => (f y).val) :=
    Measurable.of_eval fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
  rw [supFamilyPathLaw, Measure.map_map hv (Measurable.of_eval fun y => supPathMap_measurable R hA T y)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun y : ℤ => supPathMap_ae_eq R hA T y)] with ω hω
  exact funext hω

#print axioms infReversePath_eq_master
#print axioms ae_supReversePath_continuousAt_start
#print axioms ae_infReversePath_continuousAt_start
#print axioms infPathLaw_map_val
#print axioms supPathLaw_map_val
#print axioms infFamilyPathLaw_map_val
#print axioms supFamilyPathLaw_map_val
end KM.Graphical.DualInfimumRegularity
