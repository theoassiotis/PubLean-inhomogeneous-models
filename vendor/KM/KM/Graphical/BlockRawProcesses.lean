module

public import KM.Graphical.BlockRawOscillation
public import KM.Graphical.BlockRawLifetime
public import KM.Graphical.BlockRawPast

/-! The raw two-level processes of §2.2 and Remark 2.12 on actual càdlàg
paths. The killed lower row is recovered as an entire path law and as a
Markov projection in the complete joint past. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace KM.Graphical.BlockRawPath

open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw
  BlockRawRational AdmissibleKilledProcess DiscreteCadlagOscillation

private theorem finiteOscillation_changeEncoding {α : Type*}
    (e₁ e₂ : Encodable α) (f : ℚ → α)
    (h : FiniteOscillation (@BlockRawTrace.encodeTrace α e₁ f)) :
    FiniteOscillation (@BlockRawTrace.encodeTrace α e₂ f) := by
  intro s t
  obtain ⟨b, hb⟩ := h s t
  refine ⟨b, fun L hL hst => hb L ?_ hst⟩
  apply hL.imp
  intro p q hpq
  refine ⟨hpq.1, ?_⟩
  intro he
  exact hpq.2 (congrArg (@Encodable.encode α e₂) (@Encodable.encode_injective α e₁ _ _ he))

private theorem up_finite {R : Rates} (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n) :
    ∀ᵐ f ∂upLaw R hA (some a), FiniteOscillation
      (@BlockRawTrace.encodeTrace (Option (UpState R n)) (Encodable.ofCountable _) f) := by
  let : Encodable (UpState R n) := Encodable.ofCountable _
  exact (ae_upLaw_finiteOscillation R hA a).mono fun f hf => finiteOscillation_changeEncoding _ _ f hf

private theorem same_finite {R : Rates} (hA : AdmissibleRates R) {n : ℕ} (a : SameState R n) :
    ∀ᵐ f ∂sameLaw R hA (some a), FiniteOscillation
      (@BlockRawTrace.encodeTrace (Option (SameState R n)) (Encodable.ofCountable _) f) := by
  let : Encodable (SameState R n) := Encodable.ofCountable _
  exact (ae_sameLaw_finiteOscillation R hA a).mono fun f hf => finiteOscillation_changeEncoding _ _ f hf

/-- The upward raw pair has the entire rational Markov trace. -/
theorem upPathLaw_trace (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) : (upPathLaw R hA a).map BlockRawTrace.rationalTrace = upLaw R hA (some a) := by
  let : Encodable (Option (UpState R n)) := Encodable.ofCountable _
  exact cadlagLaw_rationalTrace none _ (upRow_bind R hA) (upRow_zero R hA)
    (continuous_upRow_entry R hA) (some a) (up_finite hA a)

/-- The same-size raw pair has the entire rational Markov trace. -/
theorem samePathLaw_trace (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) : (samePathLaw R hA a).map BlockRawTrace.rationalTrace = sameLaw R hA (some a) := by
  let : Encodable (Option (SameState R n)) := Encodable.ofCountable _
  exact cadlagLaw_rationalTrace none _ (sameRow_bind R hA) (sameRow_zero R hA)
    (continuous_sameRow_entry R hA) (some a) (same_finite hA a)

/-- All real-time ordered atoms of the upward pair include its cemetery. -/
theorem upPathLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times)
    (z : Fin m → Option (UpState R n)) :
    upPathLaw R hA a {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
      upHistory R hA (some a) (durations 0 (List.ofFn times)) (List.ofFn z) := by
  let : Encodable (Option (UpState R n)) := Encodable.ofCountable _
  exact cadlagLaw_atom none _ (upRow_bind R hA) (upRow_zero R hA)
    (continuous_upRow_entry R hA) (some a) (up_finite hA a) times ht z

/-- All real-time ordered atoms of the same-size pair include its cemetery. -/
theorem samePathLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times)
    (z : Fin m → Option (SameState R n)) :
    samePathLaw R hA a {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
      sameHistory R hA (some a) (durations 0 (List.ofFn times)) (List.ofFn z) := by
  let : Encodable (Option (SameState R n)) := Encodable.ofCountable _
  exact cadlagLaw_atom none _ (sameRow_bind R hA) (sameRow_zero R hA)
    (continuous_sameRow_entry R hA) (some a) (same_finite hA a) times ht z

theorem ae_upPathLaw_absorbing (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n) :
    ∀ᵐ f ∂upPathLaw R hA a, Absorbing f := by
  apply ae_absorbing_of_trace
  rw [upPathLaw_trace R hA]
  exact ae_law_absorbing _ (upRow_bind R hA) (upRow_zero R hA) (fun _ => rfl) (some a)

theorem ae_samePathLaw_absorbing (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : SameState R n) :
    ∀ᵐ f ∂samePathLaw R hA a, Absorbing f := by
  apply ae_absorbing_of_trace
  rw [samePathLaw_trace R hA]
  exact ae_law_absorbing _ (sameRow_bind R hA) (sameRow_zero R hA) (fun _ => rfl) (some a)

/-- Project the upward pair to the whole independently killed dual row. -/
theorem upPathLaw_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n) :
    (upPathLaw R hA a).map (mapStates (Option.map (chamberLive ∘ UpState.y))) =
      AdmissibleKilledCemeteryMarkov.pathLaw R true (some (chamberLive a.y)) := by
  apply lower_pathLaw_of_trace hA true _ UpState.y (some a.y)
  rw [upPathLaw_trace R hA]
  exact upLaw_lower R hA (some a)

/-- Project the same-size pair to the whole independently killed original row. -/
theorem samePathLaw_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : SameState R n) :
    (samePathLaw R hA a).map (mapStates (Option.map (chamberLive ∘ SameState.y))) =
      AdmissibleKilledCemeteryMarkov.pathLaw R false (some (chamberLive a.y)) := by
  apply lower_pathLaw_of_trace hA false _ SameState.y (some a.y)
  rw [samePathLaw_trace R hA]
  exact sameLaw_lower R hA (some a)

theorem upPath_lower_lifetime {R : Rates} {n : ℕ} (f : PathSpace.Space (Option (UpState R n))) :
    lifetime (mapStates (Option.map (chamberLive ∘ UpState.y)) f) = lifetime f :=
  lifetime_mapStates_option _ _

theorem samePath_lower_lifetime {R : Rates} {n : ℕ} (f : PathSpace.Space (Option (SameState R n))) :
    lifetime (mapStates (Option.map (chamberLive ∘ SameState.y)) f) = lifetime f :=
  lifetime_mapStates_option _ _

/-- The joint and independently killed dual row have identical lifetime laws. -/
theorem upPathLaw_lifetime (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n) :
    (upPathLaw R hA a).map lifetime =
      (AdmissibleKilledCemeteryMarkov.pathLaw R true (some (chamberLive a.y))).map lifetime := by
  rw [← upPathLaw_lower R hA a, Measure.map_map measurable_lifetime
    (measurable_mapStates (measurable_of_countable _))]
  apply congrArg (fun g : PathSpace.Space (Option (UpState R n)) → ℝ≥0∞ => (upPathLaw R hA a).map g)
  funext f
  exact (upPath_lower_lifetime f).symm

/-- The joint and independently killed original row have identical lifetime laws. -/
theorem samePathLaw_lifetime (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : SameState R n) :
    (samePathLaw R hA a).map lifetime =
      (AdmissibleKilledCemeteryMarkov.pathLaw R false (some (chamberLive a.y))).map lifetime := by
  rw [← samePathLaw_lower R hA a, Measure.map_map measurable_lifetime
    (measurable_mapStates (measurable_of_countable _))]
  apply congrArg (fun g : PathSpace.Space (Option (SameState R n)) → ℝ≥0∞ => (samePathLaw R hA a).map g)
  funext f
  exact (samePath_lower_lifetime f).symm

/-- The upward pair has the raw transition law in its full closed past. -/
theorem upPathLaw_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) (s t : ℝ≥0) (x b : Option (UpState R n))
    (C : Set (ClosedPast (Option (UpState R n)) s)) (hC : MeasurableSet C) :
    upPathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
      PathSpace.eval ((s+t:ℝ≥0):ℝ) f = b} =
      upPathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * upRow R hA t x b :=
  fullPast_endpoint_of_atoms (upRow R hA) (upRow_zero R hA) (upPathLaw R hA a) (some a)
    (upPathLaw_fdd R hA a) s t x b C hC

/-- The same-size pair has the raw transition law in its full closed past. -/
theorem samePathLaw_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) (s t : ℝ≥0) (x b : Option (SameState R n))
    (C : Set (ClosedPast (Option (SameState R n)) s)) (hC : MeasurableSet C) :
    samePathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
      PathSpace.eval ((s+t:ℝ≥0):ℝ) f = b} =
      samePathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * sameRow R hA t x b :=
  fullPast_endpoint_of_atoms (sameRow R hA) (sameRow_zero R hA) (samePathLaw R hA a) (some a)
    (samePathLaw_fdd R hA a) s t x b C hC

/-- The lower dual row evolves by its killed kernel even when conditioning
includes the whole closed joint past of the upward pair. -/
theorem upPathLaw_lower_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) (s t : ℝ≥0) (x : Option (UpState R n))
    (b : Option (Chamber R.lattice n)) (C : Set (ClosedPast (Option (UpState R n)) s))
    (hC : MeasurableSet C) :
    upPathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
      (PathSpace.eval ((s+t:ℝ≥0):ℝ) f).map UpState.y = b} =
      upPathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} *
        lowerRow R hA true t (x.map UpState.y) b :=
  fullPast_projected_endpoint_of_atoms (upRow R hA) (upRow_zero R hA) (lowerRow R hA true)
    (Option.map UpState.y) (upRow_lower R hA) (upPathLaw R hA a) (some a)
    (upPathLaw_fdd R hA a) s t x b C hC

/-- The lower original row evolves by its killed kernel even when conditioning
includes the whole closed joint past of the same-size pair. -/
theorem samePathLaw_lower_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) (s t : ℝ≥0) (x : Option (SameState R n))
    (b : Option (Chamber R.lattice n)) (C : Set (ClosedPast (Option (SameState R n)) s))
    (hC : MeasurableSet C) :
    samePathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
      (PathSpace.eval ((s+t:ℝ≥0):ℝ) f).map SameState.y = b} =
      samePathLaw R hA a {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} *
        lowerRow R hA false t (x.map SameState.y) b :=
  fullPast_projected_endpoint_of_atoms (sameRow R hA) (sameRow_zero R hA) (lowerRow R hA false)
    (Option.map SameState.y) (sameRow_lower R hA) (samePathLaw R hA a) (some a)
    (samePathLaw_fdd R hA a) s t x b C hC

end KM.Graphical.BlockRawPath
