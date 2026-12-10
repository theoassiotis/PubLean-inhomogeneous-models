module

public import KM.GeneralGibbsHorizon

/-! The original array law on a closed time horizon projects to the law
of each retained prefix. All comparisons use actual restricted path
measures, before conservation turns the resulting inequality into equality. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open DetStructures.Path (SurvivalEvent)
open KM.NaturalAlternatingHorizon (mapStates mapStates_measurable clampPath clampPath_measurable)
open scoped ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d e : ℕ}

/-- A full array in the box has all its retained coordinates in the box. -/
theorem boxSafe_restrictLegal (h : d ≤ e) {B : ℕ} {a : LegalState L A e}
    (ha : boxSafe B a) : boxSafe B (restrictLegal h a) :=
  fun l i => ha (Fin.castLE h l) (Fin.castLE h i)

private def boxPathEvent {d' : ℕ} (B : ℕ) (T : ℝ≥0) :
    Set (PathSpace.Space (LegalState L A d')) :=
  {f | ∀ t : ℝ, 0 ≤ t → t ≤ T → boxSafe B (f.val t)}

private theorem boxPathEvent_measurable {d' : ℕ} (B : ℕ) (T : ℝ≥0) :
    MeasurableSet (boxPathEvent (L := L) (A := A) (d' := d') B T) :=
  RationalSafety.measurableSet_safety (boxSafe B) (Set.to_countable _).measurableSet T T.2

private theorem boundedBoxLaw_eq_restrict_clamp {d' : ℕ} (E : BoundedArrayRates L A d')
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A d') :
    boundedBoxLaw E B T a =
      ((boundedPathLaw E a).restrict (boxPathEvent B T)).map (clampPath T) := by
  ext V hV
  have hm := clampPath_measurable (α := LegalState L A d') T
  rw [boundedBoxLaw_apply E B T a hV, Measure.map_apply hm hV,
    Measure.restrict_apply (hV.preimage hm), boundedPathLaw,
    Measure.map_apply measurable_samplePath ((hV.preimage hm).inter (boxPathEvent_measurable B T))]
  rfl

/-- Projection preserves survival in the retained coordinates. At fixed
cutoff, survival in the entire array can give a smaller submeasure. -/
theorem boundedBoxLaw_map_restrict_le (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l))
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A e) :
    (boundedBoxLaw E B T a).map (mapStates (restrictLegal h)) ≤
      boundedBoxLaw F B T (restrictLegal h a) := by
  let p : PathSpace.Space (LegalState L A e) → PathSpace.Space (LegalState L A d) :=
    mapStates (restrictLegal h)
  have hp : Measurable p := mapStates_measurable (measurable_of_countable _)
  have hE := clampPath_measurable (α := LegalState L A e) T
  have hF := clampPath_measurable (α := LegalState L A d) T
  have hclosed : boxPathEvent (L := L) (A := A) (d' := e) B T ⊆ p ⁻¹' boxPathEvent B T :=
    fun _ hf t ht hu => boxSafe_restrictLegal h (hf t ht hu)
  have hc : p ∘ clampPath T = clampPath T ∘ p :=
    funext fun f => Subtype.ext rfl
  change (boundedBoxLaw E B T a).map p ≤ boundedBoxLaw F B T (restrictLegal h a)
  rw [boundedBoxLaw_eq_restrict_clamp E B T a, Measure.map_map hp hE, hc,
    ← Measure.map_map hF hp]
  calc
    _ ≤ (((boundedPathLaw E a).restrict (p ⁻¹' boxPathEvent B T)).map p).map (clampPath T) :=
      Measure.map_mono (Measure.map_mono (Measure.restrict_mono hclosed le_rfl) hp) hF
    _ = _ := by
      rw [← Measure.restrict_map hp (boxPathEvent_measurable B T)]
      change (((boundedPathLaw E a).map (mapStates (restrictLegal h))).restrict
        (boxPathEvent B T)).map (clampPath T) = _
      rw [boundedPathLaw_map_restrict h E F hR a, boundedBoxLaw_eq_restrict_clamp]

private theorem horizonBoxLaw_map_restrict_le_of_rates_eq (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A e) :
    (horizonBoxLaw R hR B T a).map (mapStates (restrictLegal h)) ≤
      horizonBoxLaw S hS B T (restrictLegal h a) := by
  apply boundedBoxLaw_map_restrict_le h (boxEnvironment R hR B) (boxEnvironment S hS B)
  intro l
  change truncateRates (S l) B = truncateRates (R (Fin.castLE h l)) B
  rw [hRS l]

private theorem horizonLaw_map_restrict_le_of_rates_eq (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (T : ℝ≥0) (a : LegalState L A e) :
    (horizonLaw R hR T a).map (mapStates (restrictLegal h)) ≤
      horizonLaw S hS T (restrictLegal h a) := by
  have hm : Measurable (mapStates (restrictLegal h) :
      PathSpace.Space (LegalState L A e) → PathSpace.Space (LegalState L A d)) :=
    mapStates_measurable (measurable_of_countable _)
  apply Measure.le_iff.mpr
  intro V hV
  rw [Measure.map_apply hm hV, horizonLaw_apply R hR T a (hV.preimage hm),
    horizonLaw_apply S hS T (restrictLegal h a) hV]
  apply iSup_le
  intro B
  rw [← Measure.map_apply hm hV]
  exact ((horizonBoxLaw_map_restrict_le_of_rates_eq h R S hRS hR hS B T a) V).trans
    (le_iSup (fun C => horizonBoxLaw S hS C T (restrictLegal h a) V) B)

/-- The actual deterministic-start law is projective in depth for two
rate schedules that agree on the retained prefix. -/
theorem horizonLaw_map_restrict_of_rates_eq (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (P : ∀ l, SitePotential L (R l)) (Q : ∀ l, SitePotential L (S l))
    (T : ℝ≥0) (a : LegalState L A e) :
    (horizonLaw R hR T a).map (mapStates (restrictLegal h)) =
      horizonLaw S hS T (restrictLegal h a) := by
  have hm : Measurable (mapStates (restrictLegal h) :
      PathSpace.Space (LegalState L A e) → PathSpace.Space (LegalState L A d)) :=
    mapStates_measurable (measurable_of_countable _)
  have hμ := horizonLaw_probability R hR P T a
  have hν := horizonLaw_probability S hS Q T (restrictLegal h a)
  have : IsProbabilityMeasure ((horizonLaw R hR T a).map (mapStates (restrictLegal h))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hμ
  apply Measure.eq_of_le_of_measure_univ_eq
    (horizonLaw_map_restrict_le_of_rates_eq h R S hRS hR hS T a)
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, hμ.measure_univ, hν.measure_univ]

/-- The exact restriction of a single schedule needs only its original
physical and nonexplosion hypotheses. -/
theorem horizonLaw_map_restrict (h : d ≤ e) (R : Fin e → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (T : ℝ≥0) (a : LegalState L A e) :
    (horizonLaw R hR T a).map (mapStates (restrictLegal h)) =
      horizonLaw (fun l => R (Fin.castLE h l)) (fun l => hR (Fin.castLE h l)) T
        (restrictLegal h a) :=
  horizonLaw_map_restrict_of_rates_eq h R _ (fun _ => rfl) hR _ P
    (fun l => P (Fin.castLE h l)) T a

end KM.GeneralGibbs
