module

public import KM.Graphical.BlockRawStopping

/-! Finite blocks of future observations conditional on a complete cut.
The observation times can repeat. A conflict at a repeat is represented
by the time-zero probability row. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace KM.Graphical.BlockRawPath

open BlockRawHistory BlockRawFiniteLaw

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The exact ordered list of future observations, including repeated cuts. -/
def observes (f : PathSpace.Space α) : List ℝ≥0 → List α → Prop
  | [], [] => True
  | t :: ts, z :: zs => PathSpace.eval (t:ℝ) f = z ∧ observes f ts zs
  | _, _ => False

theorem singleton_mem_closedFiltration (s : ℝ≥0) (x : α) :
    MeasurableSet[closedFiltration α s] {f | PathSpace.eval (s:ℝ) f = x} :=
  ⟨(fun g : ClosedPast α s => g ⟨s, le_rfl⟩) ⁻¹' {x},
    measurable_pi_apply _ (measurableSet_singleton x), rfl⟩

/-- Deterministic-time Markov factorization also gives the conditional
finite history of all specified successive future observations. -/
theorem futureHistory_of_past (P : ℝ≥0 → α → PMF α) (μ : Measure (PathSpace.Space α))
    (hM : ∀ (s t : ℝ≥0) (x y : α) (C : Set (PathSpace.Space α)),
      MeasurableSet[closedFiltration α s] C →
      μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ PathSpace.eval ((s+t:ℝ≥0):ℝ) f = y} =
        μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * P t x y)
    (s : ℝ≥0) (x : α) (C : Set (PathSpace.Space α))
    (hC : MeasurableSet[closedFiltration α s] C) (ts : List ℝ≥0) (zs : List α)
    (hT : (s :: ts).Pairwise (· ≤ ·)) (hlen : ts.length = zs.length) :
    μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ observes f ts zs} =
      μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * historyPMF P x (durations s ts) zs := by
  induction ts generalizing s x C zs with
  | nil =>
    cases zs with
    | nil => simp [observes, durations, PMF.pure_apply]
    | cons z zs => simp at hlen
  | cons t ts ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      have hst : s ≤ t := (List.pairwise_cons.mp hT).1 t (by simp)
      let D := {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}
      have hDₛ : MeasurableSet[closedFiltration α s] D :=
        hC.inter (singleton_mem_closedFiltration s x)
      have hD : MeasurableSet[closedFiltration α t] D := (closedFiltration α).mono hst _ hDₛ
      have htail := ih t z D hD zs (List.pairwise_cons.mp hT).2 (by simpa using hlen)
      have hnext := hM s (t-s) x z C hC
      rw [add_tsub_cancel_of_le hst] at hnext
      have hset : {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ observes f (t :: ts) (z :: zs)} =
          {f | f ∈ D ∧ PathSpace.eval (t:ℝ) f = z ∧ observes f ts zs} := by
        ext f
        simp only [observes, D, Set.mem_ofPred_eq, and_assoc]
      rw [hset, htail, durations, historyPMF_cons_mass, ← mul_assoc]
      apply congrArg (fun m => m * historyPMF P z (durations t ts) zs)
      simpa only [D, Set.mem_ofPred_eq, and_assoc] using hnext

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem observes_ofFn {m : ℕ} (f : PathSpace.Space α)
    (times : Fin m → ℝ≥0) (states : Fin m → α) :
    observes f (List.ofFn times) (List.ofFn states) ↔
      ∀ i, PathSpace.eval (times i : ℝ) f = states i := by
  induction m with
  | zero => simp [observes]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, observes, ih, Fin.forall_fin_succ]

private theorem durations_translate (u s : ℝ≥0) (ts : List ℝ≥0) :
    durations (s+u) (ts.map (s + ·)) = durations u ts := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, durations, add_tsub_add_eq_tsub_left, ih]

/-- The full future observation path at a nonnegative cut. -/
def futureCoordinates (s : ℝ≥0) (f : PathSpace.Space α) (t : ℝ≥0) : α :=
  PathSpace.eval ((s+t:ℝ≥0):ℝ) f

omit [MeasurableSingletonClass α] in
theorem measurable_futureCoordinates (s : ℝ≥0) :
    Measurable (futureCoordinates (α := α) s) :=
  Measurable.of_eval fun t => PathSpace.measurable_eval ((s+t:ℝ≥0):ℝ)

/-- With an existing start law of the prescribed ordered history masses,
the entire future given the past and the current state has that law. -/
theorem futureLaw_of_past [Countable α]
    (P : ℝ≥0 → α → PMF α) (μ ν : Measure (PathSpace.Space α))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hM : ∀ (s t : ℝ≥0) (x y : α) (C : Set (PathSpace.Space α)),
      MeasurableSet[closedFiltration α s] C →
      μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ PathSpace.eval ((s+t:ℝ≥0):ℝ) f = y} =
        μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * P t x y)
    (s : ℝ≥0) (x : α) (C : Set (PathSpace.Space α))
    (hC : MeasurableSet[closedFiltration α s] C)
    (hν : ∀ {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times → ∀ z : Fin m → α,
      ν {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P x (durations 0 (List.ofFn times)) (List.ofFn z)) :
    (μ.restrict {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}).map (futureCoordinates s) =
      (μ {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}) • ν.map (futureCoordinates 0) := by
  classical
  let D := {f | f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}
  let μ' := (μ.restrict D).map (futureCoordinates s)
  let ν' := (μ D) • ν.map (futureCoordinates 0)
  let : IsFiniteMeasure ν' := by
    constructor
    simp only [ν', Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top μ D) (measure_lt_top _ _)
  change μ' = ν'
  apply IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 => ν'.map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  change μ'.map I.restrict = ν'.map I.restrict
  apply Measure.ext_of_singleton
  intro z
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let times : Fin I.card → ℝ≥0 := fun i => (e i).val
  let states : Fin I.card → α := fun i => z (e i)
  have hstrict : StrictMono times := e.strictMono
  have est (d : ℝ≥0) : (I.restrict ∘ futureCoordinates d) ⁻¹' {z} =
      {f | ∀ i, PathSpace.eval ((d+times i:ℝ≥0):ℝ) f = states i} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    refine ⟨fun h i => h (e i), ?_⟩
    intro h j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact h i
  have hm (d : ℝ≥0) : Measurable (I.restrict ∘ futureCoordinates (α := α) d) :=
    (Finset.measurable_restrict I).comp (measurable_futureCoordinates d)
  have htimes : (s :: List.ofFn (fun i => s + times i)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons, List.pairwise_ofFn]
    refine ⟨?_, fun i j hij => add_le_add_right (hstrict.monotone hij.le) _⟩
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact le_add_of_nonneg_right (zero_le : 0 ≤ times i)
  have hcase := futureHistory_of_past P μ hM s x C hC
    (List.ofFn fun i => s + times i) (List.ofFn states) htimes (by simp)
  have hd : durations s (List.ofFn fun i => s + times i) = durations 0 (List.ofFn times) := by
    change durations s (List.ofFn ((s + ·) ∘ times)) = _
    rw [← List.map_ofFn]
    simpa only [add_zero] using durations_translate 0 s (List.ofFn times)
  rw [hd] at hcase
  simp_rw [observes_ofFn] at hcase
  rw [show μ' = (μ.restrict D).map (futureCoordinates s) from rfl,
    show ν' = (μ D) • ν.map (futureCoordinates 0) from rfl,
    Measure.map_smul (μ D) (Finset.measurable_restrict I).aemeasurable, Measure.smul_apply, smul_eq_mul,
    Measure.map_map (Finset.measurable_restrict I) (measurable_futureCoordinates s),
    Measure.map_map (Finset.measurable_restrict I) (measurable_futureCoordinates 0),
    Measure.map_apply (hm s) (measurableSet_singleton z),
    Measure.map_apply (hm 0) (measurableSet_singleton z), est s, est 0]
  simp only [zero_add]
  rw [hν times hstrict states, Measure.restrict_apply (by
    rw [← est s]
    exact (hm s) (measurableSet_singleton z))]
  convert hcase using 2
  ext f
  simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

private theorem historyPMF_absorbing {S : Type*} (P : ℝ≥0 → Option S → PMF (Option S))
    (h : ∀ t, P t none = PMF.pure none) (ts : List ℝ≥0) :
    historyPMF P none ts = PMF.pure (List.replicate ts.length none) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [historyPMF, h t, PMF.pure_bind, ih, PMF.pure_map, List.length_cons,
      List.replicate_succ]

/-- The raw law from an optional start uses an absorbing path at the cemetery. -/
def withCemetery {S : Type*} [TopologicalSpace (Option S)] [MeasurableSpace (Option S)]
    (liveLaw : S → Measure (PathSpace.Space (Option S))) :
    Option S → Measure (PathSpace.Space (Option S))
  | some a => liveLaw a
  | none => Measure.dirac ⟨fun _ => none, IsCadlag.const⟩

instance withCemetery_probability {S : Type*} [TopologicalSpace (Option S)] [MeasurableSpace (Option S)]
    (liveLaw : S → Measure (PathSpace.Space (Option S))) [∀ a, IsProbabilityMeasure (liveLaw a)]
    (a : Option S) : IsProbabilityMeasure (withCemetery liveLaw a) := by
  cases a <;> unfold withCemetery <;> infer_instance

theorem withCemetery_fdd {S : Type*} [TopologicalSpace (Option S)] [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)]
    (liveLaw : S → Measure (PathSpace.Space (Option S)))
    (P : ℝ≥0 → Option S → PMF (Option S)) (h : ∀ t, P t none = PMF.pure none)
    (hlive : ∀ (a : S) {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times →
      ∀ z : Fin m → Option S,
      liveLaw a {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P (some a) (durations 0 (List.ofFn times)) (List.ofFn z))
    (x : Option S) {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times) (z : Fin m → Option S) :
    withCemetery liveLaw x {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
      historyPMF P x (durations 0 (List.ofFn times)) (List.ofFn z) := by
  classical
  cases x with
  | some a => exact hlive a times ht z
  | none =>
    have hm : MeasurableSet {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (PathSpace.measurable_eval (times i : ℝ)) (measurableSet_singleton (z i))
    rw [withCemetery, Measure.dirac_apply' _ hm, historyPMF_absorbing P h,
      PMF.pure_apply, durations_length, List.length_ofFn, ← List.ofFn_const, List.ofFn_inj]
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, PathSpace.eval, funext_iff, eq_comm]

open BlockKernels BlockRawKernel

theorem upPathLaw_future (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) (s : ℝ≥0) (x : Option (UpState R n))
    (C : Set (ClosedPast (Option (UpState R n)) s)) (hC : MeasurableSet C) :
    ((upPathLaw R hA a).restrict {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}).map
        (futureCoordinates s) =
      (upPathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}) •
        (withCemetery (upPathLaw R hA) x).map (futureCoordinates 0) := by
  refine futureLaw_of_past (upRow R hA) (upPathLaw R hA a) _ ?_ s x
    (fullPast s ⁻¹' C) ⟨C, hC, rfl⟩
    (withCemetery_fdd (upPathLaw R hA) (upRow R hA) (fun _ => rfl) (upPathLaw_fdd R hA) x)
  intro t d y z E hE
  obtain ⟨D, hD, rfl⟩ := hE
  exact upPathLaw_past R hA a t d y z D hD

theorem samePathLaw_future (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) (s : ℝ≥0) (x : Option (SameState R n))
    (C : Set (ClosedPast (Option (SameState R n)) s)) (hC : MeasurableSet C) :
    ((samePathLaw R hA a).restrict {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}).map
        (futureCoordinates s) =
      (samePathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x}) •
        (withCemetery (samePathLaw R hA) x).map (futureCoordinates 0) := by
  refine futureLaw_of_past (sameRow R hA) (samePathLaw R hA a) _ ?_ s x
    (fullPast s ⁻¹' C) ⟨C, hC, rfl⟩
    (withCemetery_fdd (samePathLaw R hA) (sameRow R hA) (fun _ => rfl) (samePathLaw_fdd R hA) x)
  intro t d y z E hE
  obtain ⟨D, hD, rfl⟩ := hE
  exact samePathLaw_past R hA a t d y z D hD

end KM.Graphical.BlockRawPath
