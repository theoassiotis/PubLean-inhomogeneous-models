module

public import InhomogeneousModels.AztecShuffleMarkMarginalsIndependence

/-! Actual finite-size Gibbs marginals of the marked cover process on the
single infinite independent spatial field. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry AztecParticle

theorem markedCovers_stageMarks_rectangle (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) (d : DimerCover k) (marks : Square (k+1) → PairDirection) :
    (markFieldLaw a).real {ω | markedCovers ω k = d ∧ stageMarks ω k = marks} =
      (markFieldLaw a).real {ω | markedCovers ω k = d} *
        markMass (normalizedWeight a (k+1)) marks := by
  have h := (markedCovers_stageMarks_independent a ha k).measure_inter_preimage_eq_mul
    {d} {marks} (measurableSet_singleton d) (measurableSet_singleton marks)
  change markFieldLaw a {ω | markedCovers ω k = d ∧ stageMarks ω k = marks} =
    markFieldLaw a {ω | markedCovers ω k = d} * markFieldLaw a {ω | stageMarks ω k = marks} at h
  rw [measureReal_def,h,ENNReal.toReal_mul,stageMarks_probability a ha,
    ENNReal.toReal_ofReal (markMass_pos (normalizedWeight_positive a ha _) marks).le]
  rfl

/-- The actual marked cover probabilities obey the proved finite shuffle
kernel, with independence supplied by causality of the construction. -/
theorem markedCovers_step_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) (e : DimerCover (k+1)) :
    (markFieldLaw a).real {ω | markedCovers ω (k+1) = e} =
      ∑ d : DimerCover k, (markFieldLaw a).real {ω | markedCovers ω k = d} *
        shuffleKernel (normalizedWeight a (k+1)) d e := by
  letI := markFieldLaw_probability a ha
  let E (p : DimerCover k × (Square (k+1) → PairDirection)) : Set MarkField :=
    {ω | markedCovers ω k = p.1 ∧ stageMarks ω k = p.2 ∧ realizeShuffle p.1 p.2 = e}
  have hE (p : DimerCover k × (Square (k+1) → PairDirection)) : MeasurableSet (E p) := by
    unfold E
    measurability
  have hd : Pairwise (fun p q => Disjoint (E p) (E q)) := by
    intro p q hpq
    apply disjoint_left.mpr
    rintro ω ⟨hp₁,hp₂,_⟩ ⟨hq₁,hq₂,_⟩
    exact hpq (Prod.ext (hp₁.symm.trans hq₁) (hp₂.symm.trans hq₂))
  have he : {ω : MarkField | markedCovers ω (k+1) = e} = ⋃ p, E p := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨(markedCovers ω k,stageMarks ω k),rfl,rfl,h⟩
    · intro h
      obtain ⟨p,hp⟩ := mem_iUnion.mp h
      change realizeShuffle (markedCovers ω k) (stageMarks ω k) = e
      rw [hp.1,hp.2.1]
      exact hp.2.2
  have hmass (p : DimerCover k × (Square (k+1) → PairDirection)) :
      (markFieldLaw a).real (E p) = if realizeShuffle p.1 p.2 = e then
        (markFieldLaw a).real {ω | markedCovers ω k = p.1} *
          markMass (normalizedWeight a (k+1)) p.2 else 0 := by
    by_cases hp : realizeShuffle p.1 p.2 = e
    · have heq : E p = {ω | markedCovers ω k = p.1 ∧ stageMarks ω k = p.2} := by
        ext ω
        simp [E,hp]
      rw [heq,if_pos hp,markedCovers_stageMarks_rectangle a ha]
    · have heq : E p = ∅ := by ext ω; simp [E,hp]
      simp [heq,hp]
  rw [he,measureReal_iUnion_fintype hd hE]
  simp_rw [hmass]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [← markMass_pushforward (normalizedWeight_positive a ha _) d e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro marks _
  split_ifs <;> simp

/-- Exact actual finite-size marginal on the independently constructed
infinite marked field. This has no shuffle-law or independence premise. -/
theorem markedCovers_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) (d : DimerCover k) :
    (markFieldLaw a).real {ω | markedCovers ω k = d} = normalizedMass (normalizedWeight a k) d := by
  letI := markFieldLaw_probability a ha
  induction k with
  | zero =>
    have he : {ω : MarkField | markedCovers ω 0 = d} = univ := by
      ext ω
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact Subsingleton.elim _ _
    rw [he,measureReal_def,measure_univ,ENNReal.toReal_one,normalizedMass_zero]
  | succ k ih =>
    rw [markedCovers_step_probability a ha k d]
    simp_rw [ih]
    rw [← correctedRenewal_normalized a k]
    exact propp_one_step (normalizedWeight_positive a ha _) d

/-- One actual probability law on the entire varying-size dimer sequence. -/
def markedCoverLaw (a : ℕ → ℝ) : Measure CoverTrajectory :=
  (markFieldLaw a).map (fun ω k => markedCovers ω k)

theorem markedCoverLaw_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    IsProbabilityMeasure (markedCoverLaw a) := by
  letI := markFieldLaw_probability a ha
  constructor
  rw [markedCoverLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem markedCoverLaw_marginal (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) (d : DimerCover k) :
    (markedCoverLaw a).real {trajectory | trajectory k = d} = normalizedMass (normalizedWeight a k) d := by
  rw [measureReal_def,markedCoverLaw,Measure.map_apply (by fun_prop) (by measurability)]
  exact markedCovers_probability a ha k d

theorem markedCoverLaw_marginal_separable (a z₁ z₂ : ℕ → ℝ)
    (ha : ∀ x, 0 < a x ∧ a x < 1) (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x)
    (hratio : ∀ x, z₁ x / (z₁ x + z₂ x) = a x) (k : ℕ) (d : DimerCover k) :
    (markedCoverLaw a).real {trajectory | trajectory k = d} =
      normalizedMass (separableWeight z₁ z₂ k) d := by
  rw [markedCoverLaw_marginal a ha k d,normalizedWeight_mass_eq a z₁ z₂ ha h₁ h₂ hratio]

/-- The single infinite law is supported on actual legal shuffles at all
sizes, as supplied pointwise by the deterministic marked construction. -/
theorem markedCoverLaw_ae_related (a : ℕ → ℝ) :
    ∀ᵐ trajectory ∂markedCoverLaw a, TrajectoryRelated trajectory := by
  have hm : MeasurableSet {trajectory : CoverTrajectory | TrajectoryRelated trajectory} := by
    simp only [TrajectoryRelated,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro q
    exact (Set.to_countable {p : DimerCover k × DimerCover (k+1) |
      Related (oldEncoding p.1 q) (newEncoding p.2 q)}).measurableSet.preimage
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k+1)))
  apply (ae_map_iff (by fun_prop) hm).mpr
  exact ae_of_all _ markedCovers_related

end InhomogeneousModels.AztecShuffle
