module

public import KM.Graphical.BlockRawTrace
public import KM.Graphical.BlockRawSkeleton

/-! Actual raw-process probability laws on all rational physical times.
Negative rational observations are clamped to time zero. Every finite
rational restriction is the concrete sorted Markov probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder Filter
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawRational
open BlockKernels BlockRawKernel BlockRawFiniteLaw BlockRawTrace

/-- The constant extension before physical time zero. -/
def time (q : ℚ) : ℝ≥0 := ⟨max (q : ℝ) 0, le_max_right _ _⟩

def enumeration (n : ℕ) : ℝ≥0 := time ((Encodable.decode (α := ℚ) n).getD 0)

@[simp] theorem enumeration_encode (q : ℚ) : enumeration (Encodable.encode q) = time q := by
  simp [enumeration, Encodable.encodek]

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]

def rationalTrace (z : Tower (α := α) enumeration) (q : ℚ) : α :=
  trace enumeration z (Encodable.encode q)

theorem rationalTrace_measurable : Measurable (rationalTrace (α := α)) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (trace_measurable enumeration)

/-- An actual probability on complete rational-time trajectories. -/
def law (P : ℝ≥0 → α → PMF α) (x : α) : Measure (ℚ → α) :=
  (towerLaw P x enumeration).map rationalTrace

instance law_probability (P : ℝ≥0 → α → PMF α) (x : α) :
    IsProbabilityMeasure (law P x) := by unfold law; infer_instance

private theorem law_finite_grid (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (I : Finset ℚ) (N : ℕ) (hN : ∀ q ∈ I, Encodable.encode q ≤ N) :
    (law P x).map I.restrict = (gridLaw P x enumeration N).map
      (fun z q => z ⟨time q.val, by
        rw [← enumeration_encode q.val]
        exact mem_grid enumeration (Encodable.encode q.val) N (hN q.val q.property)⟩) := by
  rw [law, Measure.map_map (show Measurable I.restrict from
    Measurable.of_eval fun i => measurable_pi_apply i.val) rationalTrace_measurable,
    ← towerLaw_marginal P hcomp x enumeration N,
    Measure.map_map (show Measurable (fun z : GridState (α := α) enumeration N =>
      fun q : I => z ⟨time q.val, by
        rw [← enumeration_encode q.val]
        exact mem_grid enumeration (Encodable.encode q.val) N (hN q.val q.property)⟩) from by fun_prop)
      (measurable_pi_apply N)]
  apply Measure.map_congr
  filter_upwards [towerLaw_coherent P hcomp x enumeration] with z hz
  funext q
  have he := congrFun (coherent_restrict enumeration z hz (Encodable.encode q.val) N
    (hN q.val q.property))
    ⟨enumeration (Encodable.encode q.val), mem_grid enumeration _ _ le_rfl⟩
  simpa only [rationalTrace, trace, project, Finset.restrict₂,
    enumeration_encode, Function.comp_apply, Finset.restrict] using he.symm

/-- Exact finite-dimensional laws at all rational times, including repeated
physical observations caused by the constant extension before zero. -/
theorem law_finite (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (I : Finset ℚ) :
    (law P x).map I.restrict = (finitePMF P x (I.image time)).toMeasure.map
      (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) := by
  let N := I.sup Encodable.encode
  have hN (q : ℚ) (hq : q ∈ I) : Encodable.encode q ≤ N := Finset.le_sup hq
  have hJG : I.image time ⊆ grid enumeration N := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [← enumeration_encode q]
    exact mem_grid enumeration (Encodable.encode q) N (hN q hq)
  rw [law_finite_grid P hcomp x I N hN]
  calc
    _ = ((gridLaw P x enumeration N).map
        (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) hJG)).map
          (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [gridLaw, PMF.toMeasure_map _ _ (by fun_prop),
        finitePMF_projective P hcomp x _ _ hJG]

/-- State projections commute with the entire rational trajectory law. -/
theorem law_map {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Nonempty β]
    (P : ℝ≥0 → α → PMF α) (Q : ℝ≥0 → β → PMF β)
    (hP : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (hQ : ∀ s t x, (Q s x).bind (Q t) = Q (s+t) x)
    (f : α → β) (hPQ : ∀ t x, (P t x).map f = Q t (f x)) (x : α) :
    (law P x).map (fun z q => f (z q)) = law Q (f x) := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℚ => (law Q (f x)).map I.restrict) ?_
    (fun _ => rfl)
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) (by fun_prop)]
  let J := I.image time
  let g : (J → α) → (J → β) := fun z i => f (z i)
  have hg : Measurable g := measurable_of_countable _
  calc
    _ = ((law P x).map I.restrict).map (fun z i => f (z i)) := by
      exact (Measure.map_map
        (show Measurable (fun z : I → α => fun i : I => f (z i)) from measurable_of_countable _)
        (Finset.measurable_restrict I)).symm
    _ = ((finitePMF P x J).toMeasure.map
        (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩)).map
          (fun z i => f (z i)) := by rw [law_finite P hP x I]
    _ = ((finitePMF P x J).toMeasure.map g).map
        (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hg]
      rfl
    _ = (finitePMF Q (f x) J).toMeasure.map
        (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) := by
      rw [PMF.toMeasure_map g _ hg, finitePMF_map P Q f hPQ]
    _ = _ := (law_finite Q hQ (f x) I).symm

/-- Rational-time Up law for the literal block determinant and its cemetery. -/
def upLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : Option (UpState R n)) :
    Measure (ℚ → Option (UpState R n)) := law (upRow R hA) a

/-- Rational-time Same law for the literal block determinant and its cemetery. -/
def sameLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : Option (SameState R n)) :
    Measure (ℚ → Option (SameState R n)) := law (sameRow R hA) a

instance upLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : Option (UpState R n)) :
    IsProbabilityMeasure (upLaw R hA a) := law_probability _ _

instance sameLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : Option (SameState R n)) :
    IsProbabilityMeasure (sameLaw R hA a) := law_probability _ _

theorem upLaw_finite (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) (I : Finset ℚ) :
    (upLaw R hA a).map I.restrict = (finitePMF (upRow R hA) a (I.image time)).toMeasure.map
      (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) :=
  law_finite _ (upRow_bind R hA) a I

theorem sameLaw_finite (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) (I : Finset ℚ) :
    (sameLaw R hA a).map I.restrict = (finitePMF (sameRow R hA) a (I.image time)).toMeasure.map
      (fun z q => z ⟨time q.val, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩) :=
  law_finite _ (sameRow_bind R hA) a I

/-- The lower coordinate of the entire rational Up law has the exact
killed-dual trajectory probability, with the same cemetery at every time. -/
theorem upLaw_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) :
    (upLaw R hA a).map (fun z q => (z q).map UpState.y) =
      law (lowerRow R hA true) (a.map UpState.y) :=
  law_map _ _ (upRow_bind R hA) (lowerRow_bind R hA true) _ (upRow_lower R hA) a

theorem sameLaw_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) :
    (sameLaw R hA a).map (fun z q => (z q).map SameState.y) =
      law (lowerRow R hA false) (a.map SameState.y) :=
  law_map _ _ (sameRow_bind R hA) (lowerRow_bind R hA false) _ (sameRow_lower R hA) a

end KM.Graphical.BlockRawRational
