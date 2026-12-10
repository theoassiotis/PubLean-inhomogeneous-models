module

public import KM.GeneralGibbsHorizonProjection
public import KM.GeneralGibbsGlobalInitial

/-! Projection of the actual global §3 array path laws in depth. Every
finite family of real evaluations is recovered from a closed horizon
and the constant initial extension to nonpositive times. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Filter Set
open DetStructures (CountingProbability countingPushforward)
open KM.NaturalAlternatingHorizon (mapStates mapStates_measurable clamp clampPath clampPath_measurable
  clamp_eq clamp_of_nonpos measure_eq_of_map_val_eq)
open scoped ENNReal NNReal

namespace KM.GeneralGibbs

private theorem eq_of_clampPath_maps {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure (PathSpace.Space α)) [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, t ≤ 0 → ∀ᵐ f ∂μ, f.val t = f.val 0)
    (hν : ∀ t : ℝ, t ≤ 0 → ∀ᵐ f ∂ν, f.val t = f.val 0)
    (h : ∀ T : ℝ≥0, μ.map (clampPath T) = ν.map (clampPath T)) :
    μ = ν := by
  let v : PathSpace.Space α → ℝ → α := Subtype.val
  apply measure_eq_of_map_val_eq
  change μ.map v = ν.map v
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ => (ν.map v).map I.restrict) ?_ (fun _ => rfl)
  intro I
  have hv : Measurable v := measurable_subtype_coe
  let q : PathSpace.Space α → (I → α) := I.restrict ∘ v
  have hq : Measurable q := (Finset.measurable_restrict I).comp hv
  let T : ℝ≥0 := I.sup (fun u : ℝ => ⟨max 0 u, le_max_left _ _⟩)
  change (μ.map v).map I.restrict = (ν.map v).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) hv,
    Measure.map_map (Finset.measurable_restrict I) hv]
  change μ.map q = ν.map q
  have hp (f : PathSpace.Space α) (hf : ∀ i : I, i.val ≤ 0 → f.val i.val = f.val 0) :
      (q ∘ clampPath T) f = q f := by
    funext i
    change f.val (clamp T i.val) = f.val i.val
    by_cases hi : 0 ≤ i.val
    · have hb : max 0 i.val ≤ (T : ℝ) := Finset.le_sup (f := fun u : ℝ =>
        (⟨max 0 u, le_max_left _ _⟩ : ℝ≥0)) i.property
      rw [max_eq_right hi] at hb
      rw [clamp_eq T hi hb]
    · have hn : i.val ≤ 0 := (lt_of_not_ge hi).le
      rw [clamp_of_nonpos T hn, hf _ hn]
  have hfinite (ρ : Measure (PathSpace.Space α))
      (hr : ∀ t : ℝ, t ≤ 0 → ∀ᵐ f ∂ρ, f.val t = f.val 0) :
      ∀ᵐ f ∂ρ, ∀ i : I, i.val ≤ 0 → f.val i.val = f.val 0 := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i.val ≤ 0
    · simpa only [hi, true_implies] using hr i.val hi
    · exact ae_of_all _ (fun _ h => (hi h).elim)
  calc
    μ.map q = μ.map (q ∘ clampPath T) := (Measure.map_congr ((hfinite μ hμ).mono hp)).symm
    _ = ν.map (q ∘ clampPath T) := by
      rw [← Measure.map_map hq (clampPath_measurable T),
        ← Measure.map_map hq (clampPath_measurable T), h T]
    _ = ν.map q := Measure.map_congr ((hfinite ν hν).mono hp)

variable {L : Lattice} {A : Layout} {d e : ℕ}

private theorem globalLaw_ae_eval_nonpositive (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (a : LegalState L A d) (t : ℝ) (ht : t ≤ 0) :
    ∀ᵐ f ∂globalLaw R hR P a, f.val t = f.val 0 := by
  let decode : Option (LegalState L A d) → LegalState L A d := fun z => z.getD a
  let p := GlobalConstruction.mapStates decode
  have hp : Measurable p :=
    GlobalConstruction.measurable_mapStates (measurable_of_countable _)
  have hM : MeasurableSet {f : PathSpace.Space (LegalState L A d) | f.val t = f.val 0} :=
    measurableSet_eq_fun (PathSpace.measurable_eval t) (PathSpace.measurable_eval 0)
  rw [globalLaw, DoobUnitPathChain.pathLaw]
  change ∀ᵐ f ∂((DoobUnitPathChain.trajectoryLaw (GlobalConstruction.optionHorizon R hR 1)
    (GlobalConstruction.optionHorizon_probability R hR P 1) a).map UnitSegmentGlue.pathMap).map p,
      f.val t = f.val 0
  rw [Measure.map_map hp UnitSegmentGlue.pathMap_measurable,
    ae_map_iff (hp.comp UnitSegmentGlue.pathMap_measurable).aemeasurable hM]
  apply ae_of_all
  intro ω
  rcases ht.eq_or_lt with he | hlt
  · rw [he]
  · change decode (UnitSegmentGlue.glue ω t) = decode (UnitSegmentGlue.glue ω 0)
    rw [UnitSegmentGlue.glue_before ω t hlt]
    rw [show UnitSegmentGlue.glue ω 0 = (ω 0).val 0 from by
      simpa only [Nat.cast_zero] using UnitSegmentGlue.glue_natCast ω 0]

/-- The whole actual deterministic-start law projects under any agreeing
prefix schedules. This equality concerns the full evaluation sigma algebra. -/
theorem globalLaw_map_restrict_of_rates_eq (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (P : ∀ l, SitePotential L (R l)) (Q : ∀ l, SitePotential L (S l))
    (a : LegalState L A e) :
    (globalLaw R hR P a).map (mapStates (restrictLegal h)) =
      globalLaw S hS Q (restrictLegal h a) := by
  let p : PathSpace.Space (LegalState L A e) → PathSpace.Space (LegalState L A d) :=
    mapStates (restrictLegal h)
  have hp : Measurable p := mapStates_measurable (measurable_of_countable _)
  change (globalLaw R hR P a).map p = globalLaw S hS Q (restrictLegal h a)
  apply eq_of_clampPath_maps
  · intro t ht
    have hM : MeasurableSet {f : PathSpace.Space (LegalState L A d) | f.val t = f.val 0} :=
      measurableSet_eq_fun (PathSpace.measurable_eval t) (PathSpace.measurable_eval 0)
    rw [ae_map_iff hp.aemeasurable hM]
    exact (globalLaw_ae_eval_nonpositive R hR P a t ht).mono
      (fun f hf => congrArg (restrictLegal h) hf)
  · exact globalLaw_ae_eval_nonpositive S hS Q (restrictLegal h a)
  · intro T
    have hc : clampPath T ∘ p = p ∘ clampPath T :=
      funext fun _ => Subtype.ext rfl
    rw [Measure.map_map (clampPath_measurable T) hp, hc,
      ← Measure.map_map hp (clampPath_measurable T),
      globalLaw_map_clampPath, globalLaw_map_clampPath]
    exact horizonLaw_map_restrict_of_rates_eq h R S hRS hR hS P Q T a

/-- Deterministic-start projection onto the exact restriction of one rate
schedule. -/
theorem globalLaw_map_restrict (h : d ≤ e) (R : Fin e → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (a : LegalState L A e) :
    (globalLaw R hR P a).map (mapStates (restrictLegal h)) =
      globalLaw (fun l => R (Fin.castLE h l)) (fun l => hR (Fin.castLE h l))
        (fun l => P (Fin.castLE h l)) (restrictLegal h a) :=
  globalLaw_map_restrict_of_rates_eq h R _ (fun _ => rfl) hR _ P
    (fun l => P (Fin.castLE h l)) a

/-- With a random initial array, projection pushes forward that initial
counting probability along the same prefix map. -/
theorem globalPathLawFrom_map_restrict_of_rates_eq (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (P : ∀ l, SitePotential L (R l)) (Q : ∀ l, SitePotential L (S l))
    {w : LegalState L A e → ℝ} (hw : CountingProbability w) :
    (globalPathLawFrom R hR P w).map (mapStates (restrictLegal h)) =
      globalPathLawFrom S hS Q (countingPushforward (restrictLegal h) w) := by
  let p : LegalState L A e → LegalState L A d := restrictLegal h
  have hm : Measurable (mapStates p) := mapStates_measurable (measurable_of_countable _)
  ext V hV
  change (globalPathLawFrom R hR P w).map (mapStates p) V =
    globalPathLawFrom S hS Q (countingPushforward p w) V
  rw [Measure.map_apply hm hV, globalPathLawFrom, globalPathLawFrom,
    Measure.sum_apply _ (hV.preimage hm), Measure.sum_apply _ hV]
  simp only [Measure.smul_apply, smul_eq_mul]
  simp_rw [← Measure.map_apply hm hV, show ∀ a,
    (globalLaw R hR P a).map (mapStates p) = globalLaw S hS Q (p a) from
      globalLaw_map_restrict_of_rates_eq h R S hRS hR hS P Q]
  rw [← ENNReal.tsum_fiberwise _ p]
  apply tsum_congr
  intro b
  have hb (a : p ⁻¹' ({b} : Set (LegalState L A d))) : p a.val = b := a.property
  simp_rw [hb]
  rw [ENNReal.tsum_mul_right]
  congr 1
  let U := p ⁻¹' ({b} : Set (LegalState L A d))
  have hsum : Summable (fun x : U => w x.val) := hw.2.1.subtype U
  have he : (∑' x : U, ENNReal.ofReal (w x.val)) = ENNReal.ofReal (∑' x : U, w x.val) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x : U => hw.1 x.val) hsum).symm
  rw [he]
  congr 1
  exact tsum_subtype U w

/-- Exact restriction for the actual global law of any initial counting
probability. -/
theorem globalPathLawFrom_map_restrict (h : d ≤ e) (R : Fin e → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    {w : LegalState L A e → ℝ} (hw : CountingProbability w) :
    (globalPathLawFrom R hR P w).map (mapStates (restrictLegal h)) =
      globalPathLawFrom (fun l => R (Fin.castLE h l)) (fun l => hR (Fin.castLE h l))
        (fun l => P (Fin.castLE h l)) (countingPushforward (restrictLegal h) w) :=
  globalPathLawFrom_map_restrict_of_rates_eq h R _ (fun _ => rfl) hR _ P
    (fun l => P (Fin.castLE h l)) hw

end KM.GeneralGibbs
