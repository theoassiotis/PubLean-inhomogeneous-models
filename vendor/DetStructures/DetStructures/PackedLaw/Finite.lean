module

public import DetStructures.Uniformization.FiniteDynamics

/-! Actual finite probability measures for the packed initial state. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
namespace DetStructures

def finitePackedPMF (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : PMF (State N) :=
  ⟨fun a => ENNReal.ofReal (pushBlock E N t (packed N) a), by
    have h := pushBlock_countingProbability E N t ht (packed N)
    apply ENNReal.summable.hasSum_iff.2
    rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.1, h.2.2, ENNReal.ofReal_one]⟩

def finitePackedMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : Measure (State N) :=
  (finitePackedPMF E t ht N).toMeasure

instance finitePackedMeasure_isProbabilityMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    IsProbabilityMeasure (finitePackedMeasure E t ht N) := by
  unfold finitePackedMeasure
  infer_instance

@[simp] theorem finitePackedMeasure_singleton (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) (a : State N) :
    finitePackedMeasure E t ht N {a} = ENNReal.ofReal (pushBlock E N t (packed N) a) := by
  exact PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)

theorem measurable_project (M : ℕ) {N : ℕ} : Measurable (@project N M) := by
  exact measurable_of_countable _

theorem measurable_restrict (N : ℕ) : Measurable (restrict N) := by
  apply Measurable.of_eval
  intro n
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.val).comp (measurable_pi_apply n.val)

theorem project_restrict {M N : ℕ} (hMN : M ≤ N) (ω : InfiniteState) :
    project M (restrict N ω) = restrict M ω := by
  funext n i
  simp [project, entry, restrict, lt_of_lt_of_le n.isLt hMN, lt_of_lt_of_le i.isLt hMN]

theorem finitePackedMeasure_project {M N : ℕ} (hMN : M ≤ N)
    (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    (finitePackedMeasure E t ht N).map (project M) = finitePackedMeasure E t ht M := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_project M) (measurableSet_singleton b)]
  rw [finitePackedMeasure, PMF.toMeasure_apply _ ((measurable_project M) (measurableSet_singleton b))]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  have h := pushBlock_projection hMN E t ht (packed N) b
  have hsum := pushBlock_countingProbability E N t ht (packed N)
  have hnon (a' : State N) : 0 ≤
      if project M a' = b then pushBlock E N t (packed N) a' else 0 := by
    split_ifs
    · exact hsum.1 _
    · rfl
  have hs : Summable (fun a' : State N =>
      if project M a' = b then pushBlock E N t (packed N) a' else 0) := by
    apply Summable.of_nonneg_of_le hnon
      (fun a' => ?_) hsum.2.1
    split_ifs <;> simp_all [hsum.1]
  trans ENNReal.ofReal (∑' a' : State N,
    if project M a' = b then pushBlock E N t (packed N) a' else 0)
  · rw [ENNReal.ofReal_tsum_of_nonneg hnon hs]
    apply tsum_congr
    intro a'
    split_ifs
    · rfl
    · exact ENNReal.ofReal_zero.symm
  · have hreal : (∑' a' : State N,
        if project M a' = b then pushBlock E N t (packed N) a' else 0) =
        pushBlock E M t (project M (packed N)) b := by
      rw [← h]
      unfold countingPushforward
      apply tsum_congr
      intro a'
      split_ifs <;> rfl
    rw [hreal, packed_project hMN, finitePackedMeasure_singleton]

end DetStructures
