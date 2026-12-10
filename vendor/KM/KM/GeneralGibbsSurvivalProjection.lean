module

public import KM.GeneralGibbsPathProjection
public import KM.GeneralGibbsKilledBoxes
public import KM.RationalSafety

/-! Closed-interval survival on the actual bounded array paths. Prefix
survival projects by the whole path law, and survival in a finite box
counts exactly all live endpoints of the killed transition. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open DetStructures (delta countingPushforward)
open DetStructures.Path (SurvivalEvent JointEvent timeState measurableSet_jointEvent)
open KM.NaturalAlternatingHorizon (mapStates mapStates_measurable)
open scoped ENNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d e : ℕ}

/-- The mixture at a deterministic starting array is its actual point-start
path law. -/
theorem boundedPathLawFrom_delta (E : BoundedArrayRates L A d) (a : LegalState L A d) :
    boundedPathLawFrom E (delta a) = boundedPathLaw E a := by
  ext S hS
  rw [boundedPathLawFrom, Measure.sum_apply _ hS, tsum_eq_single a]
  · simp [delta]
  · intro b hb
    simp [delta, Ne.symm hb]

/-- The actual path law from a deterministic array projects to the law
from its deterministic prefix. -/
theorem boundedPathLaw_map_restrict (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l)) (a : LegalState L A e) :
    (boundedPathLaw E a).map (mapStates (restrictLegal h)) =
      boundedPathLaw F (restrictLegal h a) := by
  have hp := boundedPathLawFrom_map_restrict h E F hR
    (DetStructures.delta_countingProbability a)
  have he : countingPushforward (restrictLegal h) (delta a) = delta (restrictLegal h a) :=
    funext (DetStructures.countingPushforward_delta (restrictLegal h) a)
  rw [he, boundedPathLawFrom_delta, boundedPathLawFrom_delta] at hp
  exact hp

private theorem boundedPathLaw_safety (E : BoundedArrayRates L A d) (a : LegalState L A d)
    (Q : LegalState L A d → Prop) (t : ℝ) (ht : 0 ≤ t) :
    boundedPathLaw E a {f | ∀ s : ℝ, 0 ≤ s → s ≤ t → Q (f.val s)} =
      sampleLaw E a (SurvivalEvent Q t) := by
  have hQ : MeasurableSet {b : LegalState L A d | Q b} :=
    (Set.to_countable _).measurableSet
  rw [boundedPathLaw, Measure.map_apply measurable_samplePath
    (RationalSafety.measurableSet_safety Q hQ t ht)]
  rfl

/-- Survival of any predicate on a retained prefix has the same mass
whether sampled with the full clock law or directly with the prefix law. -/
theorem sampleLaw_survival_restrict (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l)) (a : LegalState L A e)
    (Q : LegalState L A d → Prop) (t : ℝ) (ht : 0 ≤ t) :
    sampleLaw E a (SurvivalEvent (fun z => Q (restrictLegal h z)) t) =
      sampleLaw F (restrictLegal h a) (SurvivalEvent Q t) := by
  let S : Set (PathSpace.Space (LegalState L A d)) :=
    {f | ∀ s : ℝ, 0 ≤ s → s ≤ t → Q (f.val s)}
  have hS : MeasurableSet S :=
    RationalSafety.measurableSet_safety Q (Set.to_countable _).measurableSet t ht
  have hm : Measurable (mapStates (restrictLegal h) :
      PathSpace.Space (LegalState L A e) → PathSpace.Space (LegalState L A d)) :=
    mapStates_measurable (measurable_of_countable _)
  have hp := congrArg (fun μ : Measure (PathSpace.Space (LegalState L A d)) => μ S)
    (boundedPathLaw_map_restrict h E F hR a)
  change ((boundedPathLaw E a).map (mapStates (restrictLegal h))) S =
    boundedPathLaw F (restrictLegal h a) S at hp
  rw [Measure.map_apply hm hS] at hp
  change boundedPathLaw E a {f | ∀ s : ℝ, 0 ≤ s → s ≤ t → Q (restrictLegal h (f.val s))} =
    boundedPathLaw F (restrictLegal h a) {f | ∀ s : ℝ, 0 ≤ s → s ≤ t → Q (f.val s)} at hp
  rw [boundedPathLaw_safety E a (fun z => Q (restrictLegal h z)) t ht,
    boundedPathLaw_safety F _ Q t ht] at hp
  exact hp

/-- A finite-box survival event is partitioned by its terminal legal array.
The clock law can be constructed in any larger box. -/
theorem sampleLaw_survival_box (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {B C : ℕ} (hBC : B ≤ C) (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d)
    (ha : boxSafe B a) :
    sampleLaw (boxEnvironment (A := A) R hR C) a (SurvivalEvent (boxSafe B) t) =
      ∑' b, finiteKilledMass R B t a b := by
  let S (b : BoxState L A d B) := JointEvent (boxSafe B) t b.val
  have hm (b : BoxState L A d B) : MeasurableSet (S b) :=
    measurableSet_jointEvent (boxSafe B) t ht b.val
  have hd : Pairwise (fun b c => Disjoint (S b) (S c)) := by
    intro b c h
    apply Set.disjoint_left.2
    intro ω hb hc
    exact h (Subtype.ext (hb.1.symm.trans hc.1))
  have hcover : SurvivalEvent (boxSafe B) t = ⋃ b, S b := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.mpr ⟨⟨timeState t ω, hω t ht le_rfl⟩, rfl, hω⟩
    · intro hω
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hω
      exact hb.2
  have hsupport : Function.support (finiteKilledMass R B t a) ⊆ {b | boxSafe B b} := by
    intro b hb
    by_contra h
    exact hb (by simp [finiteKilledMass, ha, show ¬ boxSafe B b from h])
  rw [hcover, measure_iUnion hd hm, ← tsum_subtype_eq_of_support_subset hsupport]
  exact tsum_congr fun b => (finiteKilledMass_eq_jointEvent R hR hBC t ht ⟨a,ha⟩ b).symm

end KM.GeneralGibbs
