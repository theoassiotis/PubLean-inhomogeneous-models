module

public import KM.GeneralGibbsInitialPaths
public import KM.GeneralGibbsProjectivity
public import KM.NaturalAlternatingHorizonGlobal
public import DetStructures.MarkovFunctions.Lumping

/-! Projection of the actual bounded, level-dependent array paths onto
all retained prefixes, for any initial array probability. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open DetStructures (CountingProbability countingPushforward fdd)
open scoped NNReal ENNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d e : ℕ}

theorem projectedBoundedPathLawFrom_fdd (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l))
    {ν : LegalState L A e → ℝ} (hν : CountingProbability ν) {m : ℕ}
    (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (z : Fin (m+1) → LegalState L A d) :
    boundedPathLawFrom E ν {f | (fun j => restrictLegal h (PathSpace.eval (t j) f)) = z} =
      ENNReal.ofReal (fdd (kernel F) (countingPushforward (restrictLegal h) ν)
        (fun j => (t j : ℝ)) z) := by
  let μ := boundedPathLawFrom E ν
  let π : LegalState L A e → LegalState L A d := restrictLegal h
  let v (f : PathSpace.Space (LegalState L A e)) (j : Fin (m+1)) := PathSpace.eval (t j) f
  let S := {p : Fin (m+1) → LegalState L A e | (fun i => π (p i)) = z}
  have hm : Measurable v := measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _
  have hs (p : Fin (m+1) → LegalState L A e) : MeasurableSet (v ⁻¹' {p}) :=
    (measurableSet_singleton p).preimage hm
  have hπ {s : ℝ} (hs : 0 ≤ s) (a : LegalState L A e) (b : LegalState L A d) :
      HasSum (fun a' => if π a' = b then kernel E s a a' else 0) (kernel F s (π a) b) := by
    have hK := kernel_stochasticSemigroup E
    have hn (a' : LegalState L A e) := hK.1 s hs a a'
    have hsum : Summable (fun a' => if π a' = b then kernel E s a a' else 0) := by
      apply Summable.of_nonneg_of_le _ _ (hK.2.1 s hs a).1
      · intro a'
        split_ifs <;> first | exact hn a' | rfl
      · intro a'
        split_ifs <;> first | exact le_rfl | exact hn a'
    rw [← boundedKernel_restrict h E F hR s hs a b]
    unfold countingPushforward
    convert hsum.hasSum using 2
    funext a'
    split_ifs <;> rfl
  let u (i : Fin (m+1)) := (t i : ℝ)
  have hu : Monotone u := fun _ _ hij => ht hij
  have hd (p : Fin (m+1) → LegalState L A e) : 0 ≤ fdd (kernel E) ν u p :=
    (DetStructures.MarkovFunctions.fdd_countingProbability (kernel E)
      (fun s hs a => ⟨(kernel_stochasticSemigroup E).1 s hs a,
        (kernel_stochasticSemigroup E).2.1 s hs a⟩) hν m u (fun i => (t i).prop) hu).1 p
  have hfull := DetStructures.MarkovFunctions.fdd_projection_lumping_hasSum π
    (kernel E) (kernel F)
    (fun s hs a => ⟨(kernel_stochasticSemigroup E).1 s hs a, (kernel_stochasticSemigroup E).2.1 s hs a⟩)
    (fun s hs a => ⟨(kernel_stochasticSemigroup F).1 s hs a, (kernel_stochasticSemigroup F).2.1 s hs a⟩)
    (fun s hs a b => (hπ hs a b).congr_fun fun a' => by split_ifs <;> rfl) hν m u (fun i => (t i).prop) hu z
  have hsub : HasSum (fun p : S => fdd (kernel E) ν u p.val)
      (fdd (kernel F) (countingPushforward π ν) u z) := by
    have hzero (p : Fin (m+1) → LegalState L A e) (hp : p ∉ range (Subtype.val : S → _)) :
        (if (fun i => π (p i)) = z then fdd (kernel E) ν u p else 0) = 0 :=
      ite_eq_right fun hp' => hp ⟨⟨p,hp'⟩, rfl⟩
    have hfull' := hfull.congr_fun (g := fun p => if (fun i => π (p i)) = z
      then fdd (kernel E) ν u p else 0) (fun _ => by split_ifs <;> rfl)
    refine ((Subtype.val_injective (p := S)).hasSum_iff hzero).2 hfull' |>.congr_fun fun p => ?_
    exact (ite_eq_left p.prop).symm
  change μ (v ⁻¹' S) = _
  rw [← tsum_measure_preimage_singleton (Set.to_countable S) (fun p _ => hs p)]
  have hf (p : S) : μ (v ⁻¹' {p.val}) = ENNReal.ofReal (fdd (kernel E) ν u p.val) :=
    boundedPathLawFrom_fdd E hν t ht p.val
  simp_rw [hf]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p : S => hd p.val) hsub.summable, hsub.tsum_eq]

open NaturalAlternatingHorizon (mapStates mapStates_measurable measure_eq_of_map_val_eq)

private theorem map_evaluations_eq_extend {B : Type*} [MeasurableSpace B]
    (E : BoundedArrayRates L A d) (w : LegalState L A d → ℝ) (g : LegalState L A d → B)
    (hg : Measurable g) :
    (boundedPathLawFrom E w).map (fun f t => g (PathSpace.eval t f)) =
      (boundedPathLawFrom E w).map (fun f t => g (PathSpace.eval (max 0 t) f)) := by
  have h₁ : Measurable (fun (f : PathSpace.Space (LegalState L A d)) t => g (PathSpace.eval t f)) :=
    measurable_pi_iff.2 fun _ => hg.comp (PathSpace.measurable_eval _)
  have h₂ : Measurable (fun (f : PathSpace.Space (LegalState L A d)) t =>
      g (PathSpace.eval (max 0 t) f)) :=
    measurable_pi_iff.2 fun _ => hg.comp (PathSpace.measurable_eval _)
  simp only [boundedPathLawFrom, Measure.map_sum h₁.aemeasurable, Measure.map_sum h₂.aemeasurable]
  congr 1
  funext a
  rw [Measure.map_smul _ h₁.aemeasurable, Measure.map_smul _ h₂.aemeasurable]
  congr 1
  rw [boundedPathLaw, Measure.map_map h₁ measurable_samplePath, Measure.map_map h₂ measurable_samplePath]
  congr 1
  funext ω t
  change g (DetStructures.Path.timeState t ω) = g (DetStructures.Path.timeState (max 0 t) ω)
  by_cases h : 0 ≤ t
  · rw [max_eq_right h]
  · have h' : t ≤ 0 := (lt_of_not_ge h).le
    rw [max_eq_left h', DetStructures.Path.timeState_zero]
    unfold DetStructures.Path.timeState
    split_ifs with hω
    · rw [DetStructures.Path.Clock.count_nonpositive hω h']
    · rfl

/-- The entire càdlàg path law projects to the path law built directly
from the retained rates and the projected initial distribution. -/
theorem boundedPathLawFrom_map_restrict (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l))
    {ν : LegalState L A e → ℝ} (hν : CountingProbability ν) :
    (boundedPathLawFrom E ν).map (mapStates (restrictLegal h)) =
      boundedPathLawFrom F (countingPushforward (restrictLegal h) ν) := by
  let π : LegalState L A e → LegalState L A d := restrictLegal h
  let μ := boundedPathLawFrom E ν
  let w := countingPushforward π ν
  let κ := boundedPathLawFrom F w
  have hw := DetStructures.countingPushforward_countingProbability π hν
  have : IsProbabilityMeasure μ := boundedPathLawFrom_probability E hν
  have : IsProbabilityMeasure κ := boundedPathLawFrom_probability F hw
  have hmπ : Measurable π := measurable_of_countable _
  let X (t : ℝ≥0) (f : PathSpace.Space (LegalState L A e)) := π (PathSpace.eval t f)
  let Y (t : ℝ≥0) (f : PathSpace.Space (LegalState L A d)) := PathSpace.eval t f
  have hX (t : ℝ≥0) : Measurable (X t) := hmπ.comp (PathSpace.measurable_eval _)
  have hY (t : ℝ≥0) : Measurable (Y t) := PathSpace.measurable_eval _
  have hp := AlternatingGibbsHorizon.evalLaw_eq_of_fdd μ κ X Y hX hY (fun m t ht z =>
    (projectedBoundedPathLawFrom_fdd h E F hR hν t ht z).trans
      (boundedPathLawFrom_fdd F hw t ht z).symm)
  let extend (v : ℝ≥0 → LegalState L A d) (t : ℝ) := v ⟨max 0 t, le_max_left _ _⟩
  have he : Measurable extend := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hmap := congrArg (Measure.map extend) hp
  rw [Measure.map_map he (measurable_pi_iff.2 hX),
    Measure.map_map he (measurable_pi_iff.2 hY)] at hmap
  change μ.map (fun f t => π (PathSpace.eval (max 0 t) f)) =
    κ.map (fun f t => PathSpace.eval (max 0 t) f) at hmap
  rw [← map_evaluations_eq_extend E ν π hmπ,
    ← show κ.map (fun f t => PathSpace.eval t f) =
      κ.map (fun f t => PathSpace.eval (max 0 t) f) from
        map_evaluations_eq_extend F w id measurable_id] at hmap
  apply measure_eq_of_map_val_eq
  rw [Measure.map_map measurable_subtype_coe (mapStates_measurable hmπ)]
  exact hmap

end KM.GeneralGibbs
