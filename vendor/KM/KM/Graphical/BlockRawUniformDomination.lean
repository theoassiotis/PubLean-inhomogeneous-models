module

public import KM.Graphical.BlockRawRationalGrid

/-! The quiet-survival constant is chosen before the stopping predicate.
It therefore controls every oscillation threshold and every finite grid
with the same lower-state set and terminal horizon. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawRationalGrid
open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw BlockRawDomination
  BlockRawGridDomination BlockRawSurvivorLaw BlockDoobPathHistory BlockRawRational

theorem up_rational_grid_hit_domination_uniform (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (hit : List (Option (UpState R n)) → Option (UpState R n) → Prop),
      (∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) →
      ∀ hist a (m : ℕ) (q : Fin (m+1) → ℚ),
      StrictMono (time ∘ q) → (∀ i, 0 ≤ q i) → time (q (Fin.last m)) = T →
      δ * BlockRawRational.upLaw R hA (some a)
        {f | hitsOn hit hist (some a) (List.ofFn fun i => f (q i))} ≤
        upSurvivalLaw R hA T a
          {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := lowerRow_uniform_survival R hA true B T
  refine ⟨δ, hδpos, ?_⟩
  intro hit hB hist a m q hq hnn hT
  have hsurv : ∀ hist z, hit hist z → ∀ t : ℝ≥0, t ≤ T →
      δ ≤ probability (upRow R hA t z) (fun z => z ≠ none) := by
    intro hist z hz t ht
    obtain ⟨a, rfl, ha⟩ := hB hist z hz
    rw [probability_live]
    simpa only [upRow_live, completeRow_some_some, lowerRow] using
      (upRow_survival R hA t a).symm ▸ hδ a.y ha t ht
  have hsum : (durations 0 (List.ofFn (time ∘ q))).sum ≤ T := by
    rw [durations_ofFn_sum 0 (time ∘ q) (show (0 : ℝ≥0) ≤ time (q 0) from zero_le)
      hq.monotone, tsub_zero, Function.comp_apply, hT]
  have h := hit_survival_domination (upRow R hA) (upRow_bind R hA) (upRow_zero R hA)
    hit (fun z => z ≠ none) δ T hsurv hist (some a) _ hsum
  rw [hit_survivor_transfer (upRow R hA) (fun _ => rfl) a (time ∘ q) hq hit hist
      (upSurvivalLaw R hA (time (q (Fin.last m))) a)
      (up_finite_live_restriction R hA a (time ∘ q) hq), hT,
    rational_hit_probability (upRow R hA) (upRow_bind R hA) (some a) q hq] at h
  simpa only [BlockRawRational.upLaw, Function.comp_apply, time_coe_of_nonneg _ (hnn _)] using h

theorem same_rational_grid_hit_domination_uniform (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (hit : List (Option (SameState R n)) → Option (SameState R n) → Prop),
      (∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) →
      ∀ hist a (m : ℕ) (q : Fin (m+1) → ℚ),
      StrictMono (time ∘ q) → (∀ i, 0 ≤ q i) → time (q (Fin.last m)) = T →
      δ * BlockRawRational.sameLaw R hA (some a)
        {f | hitsOn hit hist (some a) (List.ofFn fun i => f (q i))} ≤
        sameSurvivalLaw R hA T a
          {f | hitsOn hit hist (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) f)} := by
  obtain ⟨δ, hδpos, hδ⟩ := lowerRow_uniform_survival R hA false B T
  refine ⟨δ, hδpos, ?_⟩
  intro hit hB hist a m q hq hnn hT
  have hsurv : ∀ hist z, hit hist z → ∀ t : ℝ≥0, t ≤ T →
      δ ≤ probability (sameRow R hA t z) (fun z => z ≠ none) := by
    intro hist z hz t ht
    obtain ⟨a, rfl, ha⟩ := hB hist z hz
    rw [probability_live]
    simpa only [sameRow_live, completeRow_some_some, lowerRow] using
      (sameRow_survival R hA t a).symm ▸ hδ a.y ha t ht
  have hsum : (durations 0 (List.ofFn (time ∘ q))).sum ≤ T := by
    rw [durations_ofFn_sum 0 (time ∘ q) (show (0 : ℝ≥0) ≤ time (q 0) from zero_le)
      hq.monotone, tsub_zero, Function.comp_apply, hT]
  have h := hit_survival_domination (sameRow R hA) (sameRow_bind R hA) (sameRow_zero R hA)
    hit (fun z => z ≠ none) δ T hsurv hist (some a) _ hsum
  rw [hit_survivor_transfer (sameRow R hA) (fun _ => rfl) a (time ∘ q) hq hit hist
      (sameSurvivalLaw R hA (time (q (Fin.last m))) a)
      (same_finite_live_restriction R hA a (time ∘ q) hq), hT,
    rational_hit_probability (sameRow R hA) (sameRow_bind R hA) (some a) q hq] at h
  simpa only [BlockRawRational.sameLaw, Function.comp_apply, time_coe_of_nonneg _ (hnn _)] using h

end KM.Graphical.BlockRawRationalGrid
