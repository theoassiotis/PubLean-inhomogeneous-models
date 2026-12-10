module

public import KM.CoalescingProjectivity
public import KM.ProjectiveTrace
public import KM.DiscreteCadlagOscillation
public import Mathlib.Data.Finset.Sort

/-! A countable family of bounded-rate coalescing birth--death paths started
at time zero.  Finite whole rational-time traces are encoded diagonally in the
checked projective trace tower.  This module does not assert an all-starting-
time graphical flow. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.InfiniteCoalescing

abbrev Site := BoundedPaths.State
abbrev RawRow (d : ℕ) := Fin d → Site
abbrev RawTrace (d : ℕ) := ℚ → RawRow d

def code : Site → ℕ
  | none => 0
  | some n => n + 1

def decode : ℕ → Site
  | 0 => none
  | n + 1 => some n

@[simp] theorem decode_code (x : Site) : decode (code x) = x := by
  cases x <;> rfl

def diagonal {d : ℕ} (x : RawRow d) : KM.State d :=
  fun l i => if l = i then code (x l) else 0

def rawProject (d : ℕ) (v : RawTrace (d + 1)) : RawTrace d :=
  fun q i => v q (i.castLE (Nat.le_succ d))

theorem diagonal_project {m n : ℕ} (h : m ≤ n) (x : RawRow n) :
    ProjectiveTrace.projectState m (diagonal x) =
      diagonal (fun i : Fin m => x (i.castLE h)) := by
  funext l i
  have hl : l.val < n := lt_of_lt_of_le l.isLt h
  have hi : i.val < n := lt_of_lt_of_le i.isLt h
  simp [ProjectiveTrace.projectState, KM.entry, diagonal, hl, hi,
    Fin.ext_iff, Fin.castLE]

def traceCode (d : ℕ) (v : RawTrace d) : ProjectiveTrace.Trace d :=
  fun q => diagonal (v q)

theorem traceProject_traceCode (d : ℕ) (v : RawTrace (d + 1)) :
    ProjectiveTrace.traceProject d (traceCode (d + 1) v) =
      traceCode d (rawProject d v) := by
  funext q
  exact diagonal_project (Nat.le_succ d) (v q)

theorem measurable_traceCode (d : ℕ) : Measurable (traceCode d) := by
  apply Measurable.of_eval
  intro q
  exact (measurable_of_countable (diagonal : RawRow d → KM.State d)).comp
    (measurable_pi_apply q)

theorem measurable_rawProject (d : ℕ) : Measurable (rawProject d) := by
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem rawTraceMeasure_ext {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α]
    {μ ν : Measure (ℚ → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (times : Fin (k + 1) → ℚ), Monotone times →
      ∀ a : Fin (k + 1) → α,
        μ {v | (fun j => v (times j)) = a} =
          ν {v | (fun j => v (times j)) = a}) :
    μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℚ => ν.map I.restrict) ?_
    (fun _ => rfl)
  intro I
  by_cases hI : I.Nonempty
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (k + 1) ≃o I := I.orderIsoOfFin hk
    let times : Fin (k + 1) → ℚ := fun j => (e j).val
    have hmono : Monotone times := fun _ _ hij => e.monotone hij
    let obs : (ℚ → α) → (Fin (k + 1) → α) := fun v j => v (times j)
    have hobs : Measurable obs := Measurable.of_eval fun j => measurable_pi_apply _
    have hm : μ.map obs = ν.map obs := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hobs (measurableSet_singleton a),
        Measure.map_apply hobs (measurableSet_singleton a)]
      exact h k times hmono a
    let inv : (Fin (k + 1) → α) → (I → α) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hi : inv ∘ obs = I.restrict := by
      funext v q
      simp [inv, obs, times]
    change μ.map I.restrict = ν.map I.restrict
    rw [← hi, ← Measure.map_map hinv hobs, ← Measure.map_map hinv hobs, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → α)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

def initial (κ : ℕ → Site) (d : ℕ) : BoundedCoalescing.Row d :=
  fun i => κ i.val

def rawTraceOfSample {d : ℕ} (ω : BoundedCoalescing.Sample d) :
    RawTrace (d + 1) :=
  fun q => BoundedCoalescing.process (q : ℝ) ω

theorem measurable_rawTraceOfSample (d : ℕ) :
    Measurable (@rawTraceOfSample d) :=
  Measurable.of_eval (fun q => DetStructures.Path.measurable_timeState (q : ℝ))

def finiteRawTraceMeasure (E : BoundedPaths.Environment) (dual : Bool)
    (κ : ℕ → Site) : (d : ℕ) → Measure (RawTrace d)
  | 0 => Measure.dirac (fun _ i => Fin.elim0 i)
  | d + 1 => (BoundedCoalescing.pathLaw E dual (initial κ d)).map rawTraceOfSample

instance finiteRawTraceMeasure_probability (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    IsProbabilityMeasure (finiteRawTraceMeasure E dual κ d) := by
  cases d with
  | zero => unfold finiteRawTraceMeasure; infer_instance
  | succ d =>
    unfold finiteRawTraceMeasure
    infer_instance

private theorem timeState_nonpositive {α : Type*}
    (ω : DetStructures.Path.Sample α) {t : ℝ} (ht : t ≤ 0) :
    DetStructures.Path.timeState t ω = ω.2 0 := by
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [DetStructures.Path.timeState, ite_eq_left hG,
      DetStructures.Path.Clock.count_nonpositive hG ht]
  · simp [DetStructures.Path.timeState, hG]

private theorem timeState_max_zero {α : Type*}
    (ω : DetStructures.Path.Sample α) (t : ℝ) :
    DetStructures.Path.timeState (max t 0) ω =
      DetStructures.Path.timeState t ω := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  · rw [max_eq_right (le_of_not_ge ht), DetStructures.Path.timeState_zero,
      timeState_nonpositive ω (le_of_not_ge ht)]

theorem finiteRawTraceMeasure_step (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (n : ℕ) :
    (finiteRawTraceMeasure E dual κ (n + 2)).map (rawProject (n + 1)) =
      finiteRawTraceMeasure E dual κ (n + 1) := by
  apply rawTraceMeasure_ext
  intro k times hmono a
  let clipped : Fin (k + 1) → ℝ≥0 :=
    fun j => ⟨max (times j : ℝ) 0, le_max_right _ _⟩
  have hclipped : Monotone clipped := by
    intro i j hij
    exact max_le_max (by exact_mod_cast hmono hij) le_rfl
  have hobs : Measurable (fun v : RawTrace (n + 1) =>
      fun j => v (times j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  have hB : MeasurableSet {v : RawTrace (n + 1) |
      (fun j => v (times j)) = a} :=
    hobs (measurableSet_singleton a)
  rw [Measure.map_apply (measurable_rawProject (n + 1)) hB]
  have hpre : MeasurableSet ((rawProject (n + 1)) ⁻¹'
      {v : RawTrace (n + 1) | (fun j => v (times j)) = a}) :=
    (measurable_rawProject (n + 1)) hB
  rw [finiteRawTraceMeasure, finiteRawTraceMeasure,
    Measure.map_apply (measurable_rawTraceOfSample (n + 1)) hpre,
    Measure.map_apply (measurable_rawTraceOfSample n) hB]
  have hN : rawTraceOfSample ⁻¹' (rawProject (n + 1) ⁻¹'
      {v : RawTrace (n + 1) | (fun j => v (times j)) = a}) =
      {ω : BoundedCoalescing.Sample (n + 1) |
        (fun j => CoalescingProjectivity.projRow (Nat.le_succ n)
          (BoundedCoalescing.process (clipped j) ω)) = a} := by
    ext ω
    change ((fun j => CoalescingProjectivity.projRow (Nat.le_succ n)
      (DetStructures.Path.timeState (times j) ω)) = a ↔
      (fun j => CoalescingProjectivity.projRow (Nat.le_succ n)
      (DetStructures.Path.timeState (max (times j : ℝ) 0) ω)) = a)
    simp only [timeState_max_zero]
  have hM : rawTraceOfSample ⁻¹'
      {v : RawTrace (n + 1) | (fun j => v (times j)) = a} =
      {ω : BoundedCoalescing.Sample n |
        (fun j => BoundedCoalescing.process (clipped j) ω) = a} := by
    ext ω
    change ((fun j => DetStructures.Path.timeState (times j) ω) = a ↔
      (fun j => DetStructures.Path.timeState (max (times j : ℝ) 0) ω) = a)
    simp only [timeState_max_zero]
  rw [hN, hM]
  simpa only [show CoalescingProjectivity.projRow (Nat.le_succ n)
      (initial κ (n + 1)) = initial κ n from rfl] using
    CoalescingProjectivity.pathLaw_projRow_fdd_probability E dual
      (Nat.le_succ n) (initial κ (n + 1)) clipped hclipped a

theorem finiteRawTraceMeasure_consistent (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    (finiteRawTraceMeasure E dual κ (d + 1)).map (rawProject d) =
      finiteRawTraceMeasure E dual κ d := by
  cases d with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have ha : ({a} : Set (RawTrace 0)) = Set.univ := by
      ext b
      simp [Subsingleton.elim b a]
    simp [ha]
  | succ n =>
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] using
      finiteRawTraceMeasure_step E dual κ n

def finiteTraceMeasure (E : BoundedPaths.Environment) (dual : Bool)
    (κ : ℕ → Site) (d : ℕ) : Measure (ProjectiveTrace.Trace d) :=
  (finiteRawTraceMeasure E dual κ d).map (traceCode d)

instance finiteTraceMeasure_probability (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    IsProbabilityMeasure (finiteTraceMeasure E dual κ d) := by
  unfold finiteTraceMeasure
  infer_instance

theorem finiteTraceMeasure_consistent (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    ProjectiveTrace.Consistent (finiteTraceMeasure E dual κ) := by
  intro d
  unfold finiteTraceMeasure
  rw [Measure.map_map (ProjectiveTrace.measurable_traceProject d)
    (measurable_traceCode (d + 1))]
  have he : ProjectiveTrace.traceProject d ∘ traceCode (d + 1) =
      traceCode d ∘ rawProject d := funext (traceProject_traceCode d)
  rw [he, ← Measure.map_map (measurable_traceCode d) (measurable_rawProject d),
    finiteRawTraceMeasure_consistent]

def infiniteEncodedTraceMeasure (E : BoundedPaths.Environment) (dual : Bool)
    (κ : ℕ → Site) : Measure (ℚ → KM.InfiniteState) :=
  ProjectiveTrace.infiniteTraceMeasure (finiteTraceMeasure E dual κ)

instance infiniteEncodedTraceMeasure_probability (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    IsProbabilityMeasure (infiniteEncodedTraceMeasure E dual κ) := by
  unfold infiniteEncodedTraceMeasure
  infer_instance

def decodeFinite (d : ℕ) (v : ProjectiveTrace.Trace d) : RawTrace d :=
  fun q i => decode (v q i i)

theorem decodeFinite_traceCode (d : ℕ) (v : RawTrace d) :
    decodeFinite d (traceCode d v) = v := by
  funext q i
  simp [decodeFinite, traceCode, diagonal]

theorem measurable_decodeFinite (d : ℕ) : Measurable (decodeFinite d) := by
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro i
  have hq : Measurable (fun v : ProjectiveTrace.Trace d => v q) := measurable_pi_apply q
  have hii : Measurable (fun v : ProjectiveTrace.Trace d => v q i i) :=
    (measurable_of_countable (fun a : KM.State d => a i i)).comp hq
  exact (measurable_of_countable decode).comp hii

def decodeTrace (v : ℚ → KM.InfiniteState) : ℚ → ℕ → Site :=
  fun q i => decode (v q i i)

theorem measurable_decodeTrace : Measurable decodeTrace := by
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro i
  have hq : Measurable (fun v : ℚ → KM.InfiniteState => v q) := measurable_pi_apply q
  have hi : Measurable (fun v : ℚ → KM.InfiniteState => v q i) :=
    (measurable_pi_apply i).comp hq
  have hii : Measurable (fun v : ℚ → KM.InfiniteState => v q i i) :=
    (measurable_pi_apply i).comp hi
  exact (measurable_of_countable decode).comp hii

def rationalFamilyLaw (E : BoundedPaths.Environment) (dual : Bool)
    (κ : ℕ → Site) : Measure (ℚ → ℕ → Site) :=
  (infiniteEncodedTraceMeasure E dual κ).map decodeTrace

instance rationalFamilyLaw_probability (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    IsProbabilityMeasure (rationalFamilyLaw E dual κ) := by
  unfold rationalFamilyLaw
  infer_instance

def rawPrefix (d : ℕ) (v : ℚ → ℕ → Site) : RawTrace d :=
  fun q i => v q i.val

theorem measurable_rawPrefix (d : ℕ) : Measurable (rawPrefix d) := by
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.val).comp (measurable_pi_apply q)

theorem rationalFamilyLaw_prefix (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    (rationalFamilyLaw E dual κ).map (rawPrefix d) =
      finiteRawTraceMeasure E dual κ d := by
  let μ := finiteTraceMeasure E dual κ
  have hμ : ProjectiveTrace.Consistent μ :=
    finiteTraceMeasure_consistent E dual κ
  have he : ∀ᵐ x ∂ProjectiveTrace.traceDepthMeasure μ,
      rawPrefix d (decodeTrace (ProjectiveTrace.infiniteTrace x)) =
        decodeFinite d (x d) := by
    filter_upwards [ProjectiveTrace.traceDepthMeasure_gluing μ hμ] with x hx
    funext q i
    have h := congrArg (fun a : KM.State d => decode (a i i)) (hx d q)
    exact h
  calc
    (rationalFamilyLaw E dual κ).map (rawPrefix d) =
        (ProjectiveTrace.traceDepthMeasure μ).map
          (fun x => rawPrefix d (decodeTrace (ProjectiveTrace.infiniteTrace x))) := by
      unfold rationalFamilyLaw infiniteEncodedTraceMeasure
        ProjectiveTrace.infiniteTraceMeasure
      rw [Measure.map_map (measurable_rawPrefix d) measurable_decodeTrace,
        Measure.map_map ((measurable_rawPrefix d).comp measurable_decodeTrace)
          ProjectiveTrace.measurable_infiniteTrace]
      rfl
    _ = (ProjectiveTrace.traceDepthMeasure μ).map
          (fun x => decodeFinite d (x d)) := Measure.map_congr he
    _ = (μ d).map (decodeFinite d) := by
      change (ProjectiveTrace.traceDepthMeasure μ).map
        (decodeFinite d ∘ (fun x => x d)) = _
      rw [← Measure.map_map (measurable_decodeFinite d) (measurable_pi_apply d),
        ProjectiveTrace.traceDepthMeasure_marginal μ hμ d]
    _ = finiteRawTraceMeasure E dual κ d := by
      unfold μ finiteTraceMeasure
      rw [Measure.map_map (measurable_decodeFinite d) (measurable_traceCode d)]
      simp only [Function.comp_def, decodeFinite_traceCode]
      exact Measure.map_id

theorem rawTraceOfSample_regular {d : ℕ} (ω : BoundedCoalescing.Sample d)
    (i : Fin (d + 1)) :
    DiscreteCadlagOscillation.RegularTrace
      (fun q : ℚ => code (rawTraceOfSample ω q i)) := by
  exact DiscreteCadlagOscillation.cadlag_ratTrace_regular
    ((BoundedCoalescing.process_cadlag ω).continuous_comp
      (continuous_of_discreteTopology
        (f := fun a : BoundedCoalescing.Row d => code (a i))))

theorem finiteRawTraceMeasure_ae_regular (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    ∀ᵐ v ∂finiteRawTraceMeasure E dual κ d, ∀ i : Fin d,
      DiscreteCadlagOscillation.RegularTrace (fun q : ℚ => code (v q i)) := by
  cases d with
  | zero =>
    exact Filter.Eventually.of_forall (fun _ i => Fin.elim0 i)
  | succ d =>
    apply ae_map_iff (measurable_rawTraceOfSample d).aemeasurable ?_ |>.2
    · exact Filter.Eventually.of_forall (fun ω i => rawTraceOfSample_regular ω i)
    · simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      have hm : Measurable (fun v : RawTrace (d + 1) =>
          fun q : ℚ => code (v q i)) := by
        apply Measurable.of_eval
        intro q
        exact (measurable_of_countable (fun a : RawRow (d + 1) => code (a i))).comp
          (measurable_pi_apply q)
      exact hm DiscreteCadlagOscillation.measurableSet_regularTrace

def coordinateCode (i : ℕ) (v : ℚ → ℕ → Site) : ℚ → ℕ :=
  fun q => code (v q i)

theorem measurable_coordinateCode (i : ℕ) : Measurable (coordinateCode i) := by
  apply Measurable.of_eval
  intro q
  have hq : Measurable (fun v : ℚ → ℕ → Site => v q) := measurable_pi_apply q
  have hi : Measurable (fun v : ℚ → ℕ → Site => v q i) :=
    (measurable_pi_apply i).comp hq
  exact (measurable_of_countable code).comp hi

theorem rationalFamilyLaw_ae_regular (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    ∀ᵐ v ∂rationalFamilyLaw E dual κ, ∀ i : ℕ,
      DiscreteCadlagOscillation.RegularTrace (coordinateCode i v) := by
  apply ae_all_iff.mpr
  intro i
  have hsmall : ∀ᵐ v ∂(rationalFamilyLaw E dual κ).map (rawPrefix (i + 1)),
      DiscreteCadlagOscillation.RegularTrace
        (fun q : ℚ => code (v q ⟨i, Nat.lt_succ_self i⟩)) := by
    rw [rationalFamilyLaw_prefix]
    filter_upwards [finiteRawTraceMeasure_ae_regular E dual κ (i + 1)] with v hv
    exact hv ⟨i, Nat.lt_succ_self i⟩
  have hlarge := ae_of_ae_map (measurable_rawPrefix (i + 1)).aemeasurable hsmall
  change ∀ᵐ v ∂rationalFamilyLaw E dual κ,
    DiscreteCadlagOscillation.RegularTrace (fun q => code (v q i))
  exact hlarge

def typedFamily (v : ℚ → ℕ → Site) :
    ℕ → DiscreteCadlagOscillation.CadlagSpace :=
  fun i => DiscreteCadlagOscillation.decodePath (coordinateCode i v)

theorem measurable_typedFamily : Measurable typedFamily :=
  Measurable.of_eval (fun i =>
    DiscreteCadlagOscillation.measurable_decodePath.comp
      (measurable_coordinateCode i))

def pathFamilyLaw (E : BoundedPaths.Environment) (dual : Bool)
    (κ : ℕ → Site) :
    Measure (ℕ → DiscreteCadlagOscillation.CadlagSpace) :=
  (rationalFamilyLaw E dual κ).map typedFamily

instance pathFamilyLaw_probability (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    IsProbabilityMeasure (pathFamilyLaw E dual κ) := by
  unfold pathFamilyLaw
  infer_instance

def process (t : ℝ) (g : ℕ → DiscreteCadlagOscillation.CadlagSpace)
    (i : ℕ) : Site :=
  decode (DiscreteCadlagOscillation.eval t (g i))

theorem process_cadlag (g : ℕ → DiscreteCadlagOscillation.CadlagSpace)
    (i : ℕ) : IsCadlag (fun t => process t g i) := by
  exact (g i).property.continuous_comp
    (continuous_of_discreteTopology (f := decode))

theorem pathFamilyLaw_rational_prefix (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (d : ℕ) :
    (pathFamilyLaw E dual κ).map
      (fun (g : ℕ → DiscreteCadlagOscillation.CadlagSpace) (q : ℚ)
        (i : Fin d) => process (q : ℝ) g i.val) =
        finiteRawTraceMeasure E dual κ d := by
  have hreg := rationalFamilyLaw_ae_regular E dual κ
  have he : ∀ᵐ v ∂rationalFamilyLaw E dual κ,
      (fun (q : ℚ) (i : Fin d) => process (q : ℝ) (typedFamily v) i.val) =
        rawPrefix d v := by
    filter_upwards [hreg] with v hv
    funext q i
    change decode (DiscreteCadlagOscillation.decodeFunction (coordinateCode i.val v)
      (q : ℝ)) = v q i.val
    rw [show DiscreteCadlagOscillation.decodeFunction (coordinateCode i.val v)
        (q : ℝ) = coordinateCode i.val v q from by
      change DiscreteCadlagOscillation.eval (q : ℝ)
        (DiscreteCadlagOscillation.decodePath (coordinateCode i.val v)) = _
      exact congrArg (fun f : ℚ → ℕ => f q)
        (DiscreteCadlagOscillation.rationalTrace_decodePath (hv i.val))]
    exact decode_code _
  calc
    (pathFamilyLaw E dual κ).map
        (fun (g : ℕ → DiscreteCadlagOscillation.CadlagSpace) (q : ℚ)
          (i : Fin d) => process (q : ℝ) g i.val) =
          (rationalFamilyLaw E dual κ).map
            (fun (v : ℚ → ℕ → Site) (q : ℚ) (i : Fin d) =>
              process (q : ℝ) (typedFamily v) i.val) := by
      unfold pathFamilyLaw
      have hobs : Measurable (fun (g : ℕ → DiscreteCadlagOscillation.CadlagSpace)
          (q : ℚ) (i : Fin d) => process (q : ℝ) g i.val) := by
        apply Measurable.of_eval
        intro q
        apply Measurable.of_eval
        intro i
        exact (measurable_of_countable decode).comp
          ((DiscreteCadlagOscillation.measurable_eval (q : ℝ)).comp
            (measurable_pi_apply i.val))
      rw [Measure.map_map hobs measurable_typedFamily]
      rfl
    _ = (rationalFamilyLaw E dual κ).map (rawPrefix d) := Measure.map_congr he
    _ = finiteRawTraceMeasure E dual κ d := rationalFamilyLaw_prefix E dual κ d

def typedPrefix (d : ℕ)
    (g : ℕ → DiscreteCadlagOscillation.CadlagSpace) :
    Fin d → DiscreteCadlagOscillation.CadlagSpace :=
  fun i => g i.val

theorem measurable_typedPrefix (d : ℕ) : Measurable (typedPrefix d) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

def finiteTypedFromRaw (d : ℕ) (v : RawTrace d) :
    Fin d → DiscreteCadlagOscillation.CadlagSpace :=
  fun i => DiscreteCadlagOscillation.decodePath (fun q => code (v q i))

theorem measurable_finiteTypedFromRaw (d : ℕ) :
    Measurable (finiteTypedFromRaw d) := by
  apply Measurable.of_eval
  intro i
  apply DiscreteCadlagOscillation.measurable_decodePath.comp
  apply Measurable.of_eval
  intro q
  exact (measurable_of_countable (fun a : RawRow d => code (a i))).comp
    (measurable_pi_apply q)

theorem typedPrefix_typedFamily (d : ℕ) (v : ℚ → ℕ → Site) :
    typedPrefix d (typedFamily v) = finiteTypedFromRaw d (rawPrefix d v) := rfl

def finiteSampleFamily {N : ℕ} (ω : BoundedCoalescing.Sample N) :
    Fin (N + 1) → DiscreteCadlagOscillation.CadlagSpace :=
  fun i => ⟨fun t => code (BoundedCoalescing.process t ω i),
    (BoundedCoalescing.process_cadlag ω).continuous_comp
      (continuous_of_discreteTopology
        (f := fun a : BoundedCoalescing.Row N => code (a i)))⟩

theorem measurable_finiteSampleFamily (N : ℕ) :
    Measurable (@finiteSampleFamily N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_of_countable (fun a : BoundedCoalescing.Row N =>
    code (a i))).comp (DetStructures.Path.measurable_timeState t)

theorem finiteTypedFromRaw_sample {N : ℕ} (ω : BoundedCoalescing.Sample N) :
    finiteTypedFromRaw (N + 1) (rawTraceOfSample ω) = finiteSampleFamily ω := by
  funext i
  exact DiscreteCadlagOscillation.decodePath_rationalTrace (finiteSampleFamily ω i)

theorem pathFamilyLaw_typed_prefix (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (N : ℕ) :
    (pathFamilyLaw E dual κ).map (typedPrefix (N + 1)) =
      (BoundedCoalescing.pathLaw E dual (initial κ N)).map
        (@finiteSampleFamily N) := by
  calc
    (pathFamilyLaw E dual κ).map (typedPrefix (N + 1)) =
        (rationalFamilyLaw E dual κ).map
          (fun v => finiteTypedFromRaw (N + 1) (rawPrefix (N + 1) v)) := by
      unfold pathFamilyLaw
      rw [Measure.map_map (measurable_typedPrefix (N + 1)) measurable_typedFamily]
      exact Measure.map_congr (Filter.Eventually.of_forall
        (fun v => typedPrefix_typedFamily (N + 1) v))
    _ = (finiteRawTraceMeasure E dual κ (N + 1)).map
          (finiteTypedFromRaw (N + 1)) := by
      change (rationalFamilyLaw E dual κ).map
        (finiteTypedFromRaw (N + 1) ∘ rawPrefix (N + 1)) = _
      rw [← Measure.map_map (measurable_finiteTypedFromRaw (N + 1))
        (measurable_rawPrefix (N + 1)), rationalFamilyLaw_prefix]
    _ = (BoundedCoalescing.pathLaw E dual (initial κ N)).map
          (@finiteSampleFamily N) := by
      unfold finiteRawTraceMeasure
      rw [Measure.map_map (measurable_finiteTypedFromRaw (N + 1))
        (measurable_rawTraceOfSample N)]
      exact Measure.map_congr (Filter.Eventually.of_forall finiteTypedFromRaw_sample)

def finiteProcess {N : ℕ} (t : ℝ)
    (g : Fin (N + 1) → DiscreteCadlagOscillation.CadlagSpace)
    (i : Fin (N + 1)) : Site :=
  decode (DiscreteCadlagOscillation.eval t (g i))

theorem measurable_finiteProcess {N : ℕ} (t : ℝ) (i : Fin (N + 1)) :
    Measurable (fun g : Fin (N + 1) → DiscreteCadlagOscillation.CadlagSpace =>
      finiteProcess t g i) :=
  (measurable_of_countable decode).comp
    ((DiscreteCadlagOscillation.measurable_eval t).comp (measurable_pi_apply i))

theorem finiteProcess_sample {N : ℕ} (t : ℝ)
    (ω : BoundedCoalescing.Sample N) (i : Fin (N + 1)) :
    finiteProcess t (finiteSampleFamily ω) i =
      BoundedCoalescing.process t ω i := decode_code _

theorem pathFamilyLaw_ae_start (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    ∀ᵐ g ∂pathFamilyLaw E dual κ, ∀ i : ℕ, process 0 g i = κ i := by
  apply ae_all_iff.mpr
  intro i
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hfin : ∀ᵐ g ∂(BoundedCoalescing.pathLaw E dual (initial κ i)).map
      (@finiteSampleFamily i), finiteProcess 0 g j = κ i := by
    apply ae_map_iff (measurable_finiteSampleFamily i).aemeasurable ?_ |>.2
    · filter_upwards [BoundedCoalescing.pathLaw_ae_start E dual (initial κ i)]
        with ω hω
      rw [finiteProcess_sample, hω]
      rfl
    · exact (measurable_finiteProcess 0 j)
        (measurableSet_singleton (κ i))
  have hlarge : ∀ᵐ g ∂pathFamilyLaw E dual κ,
      finiteProcess 0 (typedPrefix (i + 1) g) j = κ i := by
    exact ae_of_ae_map (measurable_typedPrefix (i + 1)).aemeasurable
      (by rw [pathFamilyLaw_typed_prefix]; exact hfin)
  exact hlarge

theorem pathFamilyLaw_ae_coalescing_at (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) (i j : ℕ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ g ∂pathFamilyLaw E dual κ,
      process s g i = process s g j → process t g i = process t g j := by
  let N := max i j
  let a : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let b : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hfin : ∀ᵐ g ∂(BoundedCoalescing.pathLaw E dual (initial κ N)).map
      (@finiteSampleFamily N),
      finiteProcess s g a = finiteProcess s g b →
        finiteProcess t g a = finiteProcess t g b := by
    apply ae_map_iff (measurable_finiteSampleFamily N).aemeasurable ?_ |>.2
    · filter_upwards [BoundedCoalescing.pathLaw_ae_coalescing E dual (initial κ N)]
        with ω hω
      simpa only [finiteProcess_sample] using hω a b s t hs hst
    · have h1 := measurableSet_eq_fun
        (measurable_finiteProcess s a) (measurable_finiteProcess s b)
      have h2 := measurableSet_eq_fun
        (measurable_finiteProcess t a) (measurable_finiteProcess t b)
      convert h1.compl.union h2 using 1
      ext g
      exact imp_iff_not_or
  have hlarge : ∀ᵐ g ∂pathFamilyLaw E dual κ,
      finiteProcess s (typedPrefix (N + 1) g) a =
        finiteProcess s (typedPrefix (N + 1) g) b →
      finiteProcess t (typedPrefix (N + 1) g) a =
        finiteProcess t (typedPrefix (N + 1) g) b := by
    exact ae_of_ae_map (measurable_typedPrefix (N + 1)).aemeasurable
      (by rw [pathFamilyLaw_typed_prefix]; exact hfin)
  exact hlarge


end KM.InfiniteCoalescing
