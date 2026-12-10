module

public import KM.Graphical.BlockRawGridDomination
public import KM.Graphical.BlockRawActualLower

/-! Exact rational-grid stopping domination for the constructed raw trace.
The finite bound compares that trace directly with the actual closed-horizon
shared-clock survivor paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawRationalGrid
open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw BlockRawDomination
  BlockRawGridDomination BlockRawSurvivorLaw BlockDoobPathHistory BlockRawRational

variable {α : Type*} [Countable α] [TopologicalSpace (Option α)]
  [DiscreteTopology (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)]

theorem law_tuple (P : ℝ≥0 → Option α → PMF (Option α))
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : Option α) {m : ℕ} (q : Fin m → ℚ) (hq : StrictMono (time ∘ q)) :
    (BlockRawRational.law P x).map (fun f i => f (q i)) = tupleMeasure P x (time ∘ q) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), tupleMeasure_atom P x _ hq]
  have he : (fun f : ℚ → Option α => fun i => f (q i)) ⁻¹' {z} =
      {f | ∀ i, f (q i) = z i} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
  rw [he]
  exact law_atom_ofFn P hCK x q hq z

theorem rational_hit_probability (P : ℝ≥0 → Option α → PMF (Option α))
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : Option α) {m : ℕ} (q : Fin m → ℚ) (hq : StrictMono (time ∘ q))
    (E : List (Option α) → Prop) :
    probability (historyPMF P x (durations 0 (List.ofFn (time ∘ q)))) E =
      BlockRawRational.law P x {f | E (List.ofFn fun i => f (q i))} := by
  rw [history_probability_tuple P x _ hq, ← law_tuple P hCK x q hq,
    Measure.map_apply (by fun_prop) ((Set.to_countable _).measurableSet)]
  rfl

theorem time_coe_of_nonneg (q : ℚ) (hq : 0 ≤ q) : (time q : ℝ) = (q : ℝ) := by
  exact max_eq_left (by exact_mod_cast hq)

/-- The Up trace obeys the uniform finite-grid stopping estimate. -/
theorem up_rational_grid_hit_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (UpState R n)) → Option (UpState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist a (m : ℕ) (q : Fin (m+1) → ℚ),
      StrictMono (time ∘ q) → (∀ i, 0 ≤ q i) → time (q (Fin.last m)) = T →
      δ * BlockRawRational.upLaw R hA (some a) {f | hitsOn hit hist (some a) (List.ofFn fun i => f (q i))} ≤
        upSurvivalLaw R hA T a
          {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := up_grid_hit_domination R hA B T hit hB
  refine ⟨δ, hδpos, ?_⟩
  intro hist a m q hq hnn hT
  have h := hδ hist a m (time ∘ q) hq hT
  rw [rational_hit_probability (upRow R hA) (upRow_bind R hA) (some a) q hq] at h
  simpa only [BlockRawRational.upLaw, Function.comp_apply, time_coe_of_nonneg _ (hnn _)] using h

/-- The Same trace obeys the uniform finite-grid stopping estimate. -/
theorem same_rational_grid_hit_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (SameState R n)) → Option (SameState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist a (m : ℕ) (q : Fin (m+1) → ℚ),
      StrictMono (time ∘ q) → (∀ i, 0 ≤ q i) → time (q (Fin.last m)) = T →
      δ * BlockRawRational.sameLaw R hA (some a) {f | hitsOn hit hist (some a) (List.ofFn fun i => f (q i))} ≤
        sameSurvivalLaw R hA T a
          {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := same_grid_hit_domination R hA B T hit hB
  refine ⟨δ, hδpos, ?_⟩
  intro hist a m q hq hnn hT
  have h := hδ hist a m (time ∘ q) hq hT
  rw [rational_hit_probability (sameRow R hA) (sameRow_bind R hA) (some a) q hq] at h
  simpa only [BlockRawRational.sameLaw, Function.comp_apply, time_coe_of_nonneg _ (hnn _)] using h

end KM.Graphical.BlockRawRationalGrid
