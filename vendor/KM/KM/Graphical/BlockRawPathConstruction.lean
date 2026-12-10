module

public import KM.Graphical.BlockRawTraceContinuity

/-! A raw càdlàg probability with the literal real-time semigroup. The
construction maps the rational-time law through the right-local decoder.
An explicit finite-oscillation proof is required to identify this law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace KM.Graphical.BlockRawRational

open BlockRawFiniteLaw BlockRawHistory
variable {α : Type*} [Encodable α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
  [TopologicalSpace α] [DiscreteTopology α]

/-- The actual path measure obtained by decoding the complete rational law. -/
def cadlagLaw (d : α) (P : ℝ≥0 → α → PMF α) (a : α) : Measure (PathSpace.Space α) :=
  (law P a).map (BlockRawTrace.decodeTrace d)

instance cadlagLaw_probability (d : α) (P : ℝ≥0 → α → PMF α) (a : α) :
    IsProbabilityMeasure (cadlagLaw d P a) := by
  unfold cadlagLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (BlockRawTrace.measurable_decodeTrace d).aemeasurable).mpr inferInstance

/-- Preserving the entire trace identifies the selected path law. -/
theorem cadlagLaw_rationalTrace (d : α) (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x)
    (hP : ∀ x y, Continuous (fun s => (P s x y).toReal)) (a : α)
    (hfin : ∀ᵐ f ∂law P a,
      DiscreteCadlagOscillation.FiniteOscillation (BlockRawTrace.encodeTrace f)) :
    (cadlagLaw d P a).map BlockRawTrace.rationalTrace = law P a :=
  BlockRawTrace.map_decodeTrace_rationalTrace d (law P a)
    (ae_law_regularTrace P hCK h0 hP a hfin)

/-- Every ordered observation atom at real physical times has the raw
transition probability, including live and cemetery states. -/
theorem cadlagLaw_atom (d : α) (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x)
    (hP : ∀ x y, Continuous (fun s => (P s x y).toReal)) (a : α)
    (hfin : ∀ᵐ f ∂law P a,
      DiscreteCadlagOscillation.FiniteOscillation (BlockRawTrace.encodeTrace f))
    {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times) (z : Fin m → α) :
    cadlagLaw d P a {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
      historyPMF P a (durations 0 (List.ofFn times)) (List.ofFn z) := by
  refine pathLaw_atom_of_rational_atoms P hP a _ ?_ times ht z
  intro j q t htq hstrict b
  let A : Set (ℚ → α) := {f | ∀ i, f (q i) = b i}
  have hA : MeasurableSet A := by
    have he : A = ⋂ i, (fun f : ℚ → α => f (q i)) ⁻¹' {b i} := by ext f; simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply (q i)) (measurableSet_singleton (b i))
  change cadlagLaw d P a (BlockRawTrace.rationalTrace ⁻¹' A) = _
  rw [← Measure.map_apply BlockRawTrace.measurable_rationalTrace hA,
    cadlagLaw_rationalTrace d P hCK h0 hP a hfin]
  have ht' : time ∘ q = t := by
    funext i
    apply Subtype.ext
    change max (q i : ℝ) 0 = (t i : ℝ)
    exact (congrArg (fun x : ℝ => max x 0) (htq i)).trans (max_eq_left (t i).property)
  change law P a {f | ∀ i, f (q i) = b i} = _
  have hmono : StrictMono (time ∘ q) := by rw [ht']; exact hstrict
  simpa only [ht'] using law_atom_ofFn P hCK a q hmono b

end KM.Graphical.BlockRawRational

namespace KM.Graphical.BlockRawPath

/-- Map a discrete state projection over an entire physical path. -/
def mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β]
    (p : α → β) (f : PathSpace.Space α) : PathSpace.Space β :=
  ⟨p ∘ f.val, f.property.continuous_comp continuous_of_discreteTopology⟩

@[simp] theorem mapStates_eval {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (p : α → β) (t : ℝ) (f : PathSpace.Space α) :
    PathSpace.eval t (mapStates p f) = p (PathSpace.eval t f) := rfl

theorem measurable_mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    {p : α → β} (hp : Measurable p) : Measurable (mapStates p) :=
  (Measurable.of_eval fun t => hp.comp (PathSpace.measurable_eval t)).subtype_mk

/-- The first nonnegative time at the cemetery, with infinite lifetime when
there is no such time. -/
def lifetime {α : Type*} [TopologicalSpace (Option α)] (f : PathSpace.Space (Option α)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | PathSpace.eval (t : ℝ) f = none})

/-- A state projection which preserves liveness leaves the lifetime exactly
unchanged on each path. -/
theorem lifetime_mapStates_option {α β : Type*} [TopologicalSpace (Option α)]
    [DiscreteTopology (Option α)] [TopologicalSpace (Option β)]
    (p : α → β) (f : PathSpace.Space (Option α)) :
    lifetime (mapStates (Option.map p) f) = lifetime f := by
  unfold lifetime
  congr 2
  ext t
  simp only [Set.mem_ofPred_eq, mapStates_eval]
  cases PathSpace.eval (t : ℝ) f <;> simp

end KM.Graphical.BlockRawPath
