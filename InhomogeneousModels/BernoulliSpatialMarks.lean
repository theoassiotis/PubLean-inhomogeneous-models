module

public import InhomogeneousModels.BernoulliSpatialMarksLaw

                                                                           
                                                                             
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InhomogeneousModels.BernoulliSpatialMarks
open AztecParticle AztecShuffle

theorem bernoulli_probability_bounds (a : Rates) {α : ℝ} (hα : BernoulliBound a α) :
    ∀ x, 0 ≤ α*a.atSite x ∧ α*a.atSite x ≤ 1 :=
  fun x => ⟨mul_nonneg hα.1 (a.atSite_pos x).le,KilledDiscrete.bernoulli_rate_bound a hα x⟩

/-- Exact single-mark constraint probability. This includes blocked/pushed
cases where the two clipped atoms coincide, and endpoint probabilities0/1. -/
theorem site_update_probability (a : Rates) (α : ℝ) (hα : BernoulliBound a α)
    (old floor : ℕ) (cap : Option ℕ) (finish : ℕ) :
    siteMarkLaw (fun x => α*a.atSite x) old
      {p | finish = capAt cap (max (old + markBit p) floor)} =
        ENNReal.ofReal (bernoulliClippedMass a α old floor cap finish) := by
  have hp := (bernoulli_probability_bounds a hα old).1
  have hq : 0 ≤ 1-α*a.atSite old := sub_nonneg.mpr (bernoulli_probability_bounds a hα old).2
  have hd (z : ℕ) : 0 ≤ (delta z finish : ℝ) := by unfold delta; split_ifs <;> norm_num
  have hD0 : Measure.dirac PairDirection.northSouth
      {p | finish = capAt cap (max (old + markBit p) floor)} =
      ENNReal.ofReal (delta (capAt cap (max old floor)) finish) := by
    simp [Measure.dirac_apply,Set.indicator,markBit,delta,eq_comm]
    split_ifs <;> norm_num
  have hD1 : Measure.dirac PairDirection.westEast
      {p | finish = capAt cap (max (old + markBit p) floor)} =
      ENNReal.ofReal (delta (capAt cap (max (old+1) floor)) finish) := by
    simp [Measure.dirac_apply,Set.indicator,markBit,delta,eq_comm]
    split_ifs <;> norm_num
  rw [siteMarkLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [smul_eq_mul]
  rw [hD1,hD0,bernoulliClippedMass,ENNReal.ofReal_add (mul_nonneg hq (hd _)) (mul_nonneg hp (hd _)),
    ENNReal.ofReal_mul hq,ENNReal.ofReal_mul hp]
  exact add_comm _ _

/-- All equations of one literal bottom-to-top Bernoulli update. The
updated lower neighbors are read from the candidate NEW array. -/
def UpdateEvent {N : ℕ} (old new : RawArray N) : Set (LevelStreams N) :=
  {streams | ∀ q : Slot N, new q.1 q.2 =
    capAt (lowerRight new q)
      (max (old q.1 q.2 + markBit (streams q.1 (old q.1 q.2))) (lowerLeftFloor new q))}

theorem measurableSet_updateEvent {N : ℕ} (old new : RawArray N) :
    MeasurableSet (UpdateEvent old new) := by
  unfold UpdateEvent
  measurability

                                                                          
                                                                          
                                                                         
theorem updateEvent_probability_raw {N : ℕ} (a : Rates) (α : ℝ) (hα : BernoulliBound a α)
    (old : InhomogeneousModels.Array N) (new : RawArray N) :
    levelMarkLaw (fun x => α*a.atSite x) (UpdateEvent old.val new) =
      ENNReal.ofReal (bernoulliArrayRawMass a α old.val new) := by
  let p := fun x => α*a.atSite x
  letI := siteMarkLaw_probability_bounds p (bernoulli_probability_bounds a hα)
  let S : Set (Slot N → PairDirection) := Set.pi Set.univ
    (fun q => {mark | new q.1 q.2 = capAt (lowerRight new q)
      (max (old.val q.1 q.2 + markBit mark) (lowerLeftFloor new q))})
  have hS : MeasurableSet S := by unfold S; measurability
  have he : UpdateEvent old.val new = selectedMarks old.val ⁻¹' S := by
    ext streams
    simp [UpdateEvent,S,selectedMarks]
  rw [he,← Measure.map_apply (measurable_selectedMarks old.val) hS,
    selectedMarks_law p (bernoulli_probability_bounds a hα) old,Measure.pi_pi]
  dsimp only [p]
  simp_rw [site_update_probability a α hα]
  exact (ENNReal.ofReal_prod_of_nonneg (fun q _ =>
    bernoulliClippedMass_nonneg a hα _ _ _ _)).symm

/-- Real form of the literal finite-depth Bernoulli array-step mass. -/
theorem updateEvent_probability {N : ℕ} (a : Rates) (α : ℝ) (hα : BernoulliBound a α)
    (old new : InhomogeneousModels.Array N) :
    (levelMarkLaw (fun x => α*a.atSite x)).real (UpdateEvent old.val new.val) =
      DiscreteStep.arrayMass a (.bernoulli α) old new := by
  rw [measureReal_def,updateEvent_probability_raw a α hα]
  exact ENNReal.toReal_ofReal
    (DiscreteStep.rawArrayMass_nonneg a (.bernoulli α) hα old.val new.val)

end InhomogeneousModels.BernoulliSpatialMarks
