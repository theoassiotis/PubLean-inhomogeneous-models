module

public import KM.Graphical.BlockRawNoResurrection
public import KM.Graphical.BlockRawSurvivorLaw

/-! Finite-grid hitting probabilities of the raw process are controlled by
its actual shared-clock survivor path law. The positive constant depends
only on the terminal horizon and a finite set of lower-row states. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockRawGridDomination
open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw BlockRawDomination
  BlockRawNoResurrection BlockRawSurvivorLaw BlockDoobPathHistory

variable {α : Type*} [Countable α] [TopologicalSpace (Option α)]
  [DiscreteTopology (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)]

/-- The probability on the chronologically ordered tuple. -/
def tuplePMF (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) : PMF (Fin m → Option α) :=
  (finitePMF P x (Finset.univ.image times)).map
    (fun z i => z ⟨times i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)

theorem tupleMeasure_eq (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) : tupleMeasure P x times = (tuplePMF P x times).toMeasure := by
  exact PMF.toMeasure_map _ _ (measurable_of_countable _)

theorem tuplePMF_map_ofFn (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times) :
    (tuplePMF P x times).map List.ofFn = historyPMF P x (durations 0 (List.ofFn times)) := by
  rw [tuplePMF, PMF.map_comp]
  exact finitePMF_map_ofFn P x times ht

theorem history_probability_tuple (P : ℝ≥0 → Option α → PMF (Option α)) (x : Option α)
    {m : ℕ} (times : Fin m → ℝ≥0) (ht : StrictMono times) (E : List (Option α) → Prop) :
    probability (historyPMF P x (durations 0 (List.ofFn times))) E =
      tupleMeasure P x times {z | E (List.ofFn z)} := by
  classical
  rw [← tuplePMF_map_ofFn P x times ht, probability, expect_map]
  change probability (tuplePMF P x times) (fun z => E (List.ofFn z)) = _
  rw [probability_eq_toMeasure, tupleMeasure_eq]

theorem durations_ofFn_sum (s : ℝ≥0) {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (hs : s ≤ times 0) (ht : Monotone times) :
    (durations s (List.ofFn times)).sum = times (Fin.last m)-s := by
  induction m generalizing s with
  | zero => simp [List.ofFn_succ, durations]
  | succ m ih =>
    rw [List.ofFn_succ, durations, List.sum_cons,
      ih (times 0) (fun i => times i.succ) (ht (Fin.zero_le _))
        (fun _ _ h => ht (Nat.succ_le_succ h))]
    rw [add_comm]
    exact tsub_add_tsub_cancel (ht (Fin.zero_le _)) hs

/-- Transfer the final-live hitting probability to the actual survivor law. -/
theorem hit_survivor_transfer (P : ℝ≥0 → Option α → PMF (Option α))
    (hNone : ∀ t, P t none = PMF.pure none) (a : α)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times)
    (hit : List (Option α) → Option α → Prop) (hist : List (Option α))
    (μ : Measure (Segment α))
    (hμ : (tupleMeasure P (some a) times).restrict {z | ∀ i, z i ≠ none} =
      μ.map (fun f i => PathSpace.eval (times i) f)) :
    probability (historyPMF P (some a) (durations 0 (List.ofFn times)))
        (fun ys => hitsOn hit hist (some a) ys ∧ surviving (fun z => z ≠ none) (some a) ys) =
      μ {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (times i) f)} := by
  classical
  rw [hit_survival_eq_live_grid P hNone,
    history_probability_tuple P (some a) times ht]
  have he : {z : Fin (m+1) → Option α | hitsOn hit hist (some a) (List.ofFn z) ∧
      ∀ y ∈ List.ofFn z, y ≠ none} =
      {z | hitsOn hit hist (some a) (List.ofFn z)} ∩ {z | ∀ i, z i ≠ none} := by
    ext z
    change (_ ∧ ∀ y ∈ List.ofFn z, y ≠ none) ↔ (_ ∧ ∀ i, z i ≠ none)
    apply and_congr_right
    intro _
    constructor
    · intro h i
      exact h (z i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact h i
  rw [he, ← Measure.restrict_apply ((Set.to_countable _).measurableSet), hμ,
    Measure.map_apply (Measurable.of_eval fun i => PathSpace.measurable_eval (times i))
      ((Set.to_countable _).measurableSet)]
  rfl

/-- One constant controls every Up hitting event confined to the lower set B. -/
theorem up_grid_hit_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (UpState R n)) → Option (UpState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist a (m : ℕ) (times : Fin (m+1) → ℝ≥0),
      StrictMono times → times (Fin.last m) = T →
      δ * probability (historyPMF (upRow R hA) (some a) (durations 0 (List.ofFn times)))
        (hitsOn hit hist (some a)) ≤
      upSurvivalLaw R hA T a
        {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (times i) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := up_hit_survival_domination R hA B T hit hB
  refine ⟨δ, hδpos, ?_⟩
  intro hist a m times ht hT
  have hsum : (durations 0 (List.ofFn times)).sum ≤ T := by
    rw [durations_ofFn_sum 0 times (show (0 : ℝ≥0) ≤ times 0 from zero_le) ht.monotone, tsub_zero, hT]
  have h := hδ hist (some a) (durations 0 (List.ofFn times)) hsum
  dsimp only [upHistory] at h
  rw [hit_survivor_transfer (upRow R hA) (fun _ => rfl) a times ht hit hist
    (upSurvivalLaw R hA (times (Fin.last m)) a)
    (up_finite_live_restriction R hA a times ht), hT] at h
  exact h

theorem same_grid_hit_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (SameState R n)) → Option (SameState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist a (m : ℕ) (times : Fin (m+1) → ℝ≥0),
      StrictMono times → times (Fin.last m) = T →
      δ * probability (historyPMF (sameRow R hA) (some a) (durations 0 (List.ofFn times)))
        (hitsOn hit hist (some a)) ≤
      sameSurvivalLaw R hA T a
        {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (times i) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := same_hit_survival_domination R hA B T hit hB
  refine ⟨δ, hδpos, ?_⟩
  intro hist a m times ht hT
  have hsum : (durations 0 (List.ofFn times)).sum ≤ T := by
    rw [durations_ofFn_sum 0 times (show (0 : ℝ≥0) ≤ times 0 from zero_le) ht.monotone, tsub_zero, hT]
  have h := hδ hist (some a) (durations 0 (List.ofFn times)) hsum
  dsimp only [sameHistory] at h
  rw [hit_survivor_transfer (sameRow R hA) (fun _ => rfl) a times ht hit hist
    (sameSurvivalLaw R hA (times (Fin.last m)) a)
    (same_finite_live_restriction R hA a times ht), hT] at h
  exact h

end KM.Graphical.BlockRawGridDomination
