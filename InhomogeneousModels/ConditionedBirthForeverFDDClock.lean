module

public import InhomogeneousModels.ConditionedBirthForeverFDDDiscrete

/-! Independent Poisson interval counts mixed with the actual killed
skeleton cylinder law. All intermediate safety tests remain present. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path DetStructures.Path.ContinuousFDD

theorem trajectoryMeasure_forever_cumulative {n m : ℕ} (b : Fin n → Rates)
    (x : W n) (d : Fin (m+1) → ℕ) (a : Fin (m+1) → W n) :
    trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val
      {ω | (∀ j, ω (Clock.cumulative d j) = (a j).val) ∧ ∀ r, StrictMono (ω r)} =
      (∏ j, ennPower (fun u v : W n => ENNReal.ofReal (scanStep b u.val v.val))
        (d j) (edgeSource x a j) (a j)) *
          trajectoryMeasure (scanStep b) (scanStep_countingProbability b)
            (a (Fin.last m)).val (SkeletonForever StrictMono) := by
  rw [trajectoryMeasure_forever_fdd (scanStep b) (scanStep_countingProbability b)
    StrictMono x (Clock.cumulative d) (cumulative_nat_mono d) a]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [cumulative_zero,cumulative_step,Nat.add_sub_cancel_left,
    edgeSource,Fin.cons_zero,Fin.cons_succ]

theorem killedMass_poisson_mixture {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    (∑' k : ℕ, ENNReal.ofReal
      (Real.exp (-clock b*t) * (clock b*t)^k / k.factorial) *
      ennPower (fun u v : W n => ENNReal.ofReal (scanStep b u.val v.val)) k x y) =
        ENNReal.ofReal (killedMass b t x y) := by
  letI := pathMeasure_probability (clock_pos b) (scanStep b)
    (scanStep_countingProbability b) x.val
  rw [← killedMass_eq_path_probability b t ht x y,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    jointEvent_measure_eq_tsum (clock_pos b) (scanStep b)
      (scanStep_countingProbability b) StrictMono t ht x.val y.val]
  apply tsum_congr
  intro k
  rw [Clock.measure_count (clock_pos b) k ht,
    trajectoryMeasure_prefixEvent_eq_ennPower (scanStep b)
      (scanStep_countingProbability b) StrictMono k x y]

/-- The literal actual joint cylinder and all-time survival event, in
interval coordinates, partitioned by the actual independent clock counts. -/
theorem actualMeasure_forever_fdd_eq_tsum {n m : ℕ} (b : Fin n → Rates)
    (x : W n) (δ : Fin (m+1) → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : Fin (m+1) → W n) :
    actualMeasure b x
      {ω | (∀ j, timeState (Clock.cumulative δ j) ω = (a j).val) ∧ ω ∈ ForeverEvent n} =
      ∑' d : Fin (m+1) → ℕ,
        Clock.clockMeasure (clock b) {ω | ∀ j,
          Clock.count (Clock.cumulative δ j) ω = Clock.cumulative d j} *
        trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val
          {ω | (∀ j, ω (Clock.cumulative d j) = (a j).val) ∧ ∀ r, StrictMono (ω r)} := by
  let A (d : Fin (m+1) → ℕ) : Set Clock.Space :=
    {ω | ∀ j, Clock.count (Clock.cumulative δ j) ω = Clock.cumulative d j}
  let B (d : Fin (m+1) → ℕ) : Set (ℕ → (Fin n → ℕ)) :=
    {ω | (∀ j, ω (Clock.cumulative d j) = (a j).val) ∧ ∀ r, StrictMono (ω r)}
  have hA (d : Fin (m+1) → ℕ) : MeasurableSet (A d) := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter (fun j =>
      (Clock.measurable_count _) (measurableSet_singleton _))
  have hB (d : Fin (m+1) → ℕ) : MeasurableSet (B d) := by
    unfold B
    measurability
  have hdisj : Pairwise (fun d e => Disjoint (A d ×ˢ B d) (A e ×ˢ B e)) := by
    intro d e hde
    apply disjoint_left.mpr
    rintro ω ⟨hd,_⟩ ⟨he,_⟩
    apply hde
    apply cumulative_nat_injective
    exact funext (fun j => (hd j).symm.trans (he j))
  have hevent : {ω : ActualSample n |
      (∀ j, timeState (Clock.cumulative δ j) ω = (a j).val) ∧ ω ∈ ForeverEvent n}
      =ᵐ[actualMeasure b x] ⋃ d, A d ×ˢ B d := by
    filter_upwards [actualMeasure_ae_goodClock b x] with ω hω
    apply propext
    simp only [mem_ofPred_eq,mem_iUnion,mem_prod,A,B]
    rw [foreverEvent_iff_skeleton ω hω]
    change ((∀ j, timeState (Clock.cumulative δ j) ω = (a j).val) ∧
      ∀ r, StrictMono (ω.2 r)) ↔ _
    constructor
    · rintro ⟨ha,hs⟩
      let k : Fin (m+1) → ℕ := fun j => Clock.count (Clock.cumulative δ j) ω.1
      have hk : Monotone k := fun _ _ hij =>
        Clock.count_mono hω (cumulative_real_nonneg δ hδ _) (cumulative_real_mono δ hδ hij)
      let d := incrementsNat k
      have hd : Clock.cumulative d = k := cumulative_incrementsNat k hk
      refine ⟨d,fun j => (congrFun hd j).symm,?_,hs⟩
      intro j
      rw [congrFun hd j]
      simpa only [timeState,ite_eq_left hω] using ha j
    · rintro ⟨d,hd,ha,hs⟩
      refine ⟨?_,hs⟩
      intro j
      simp only [timeState,ite_eq_left hω]
      rw [hd j]
      exact ha j
  rw [measure_congr hevent,measure_iUnion hdisj (fun d => (hA d).prod (hB d))]
  apply tsum_congr
  intro d
  exact Measure.prod_prod (A d) (B d)

/-- Actual continuous surviving cylinders, including their infinite tail,
are products of the independently defined killed transition masses. -/
theorem actualMeasure_forever_fdd_intervals {n m : ℕ} (b : Fin n → Rates)
    (x : W n) (δ : Fin (m+1) → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : Fin (m+1) → W n) :
    actualMeasure b x
      {ω | (∀ j, timeState (Clock.cumulative δ j) ω = (a j).val) ∧ ω ∈ ForeverEvent n} =
      (∏ j, ENNReal.ofReal (killedMass b (δ j) (edgeSource x a j) (a j))) *
        actualMeasure b (a (Fin.last m)) (ForeverEvent n) := by
  rw [actualMeasure_forever_fdd_eq_tsum b x δ hδ a,forever_probability_eq_skeleton]
  simp_rw [Clock.measure_joint_count (clock_pos b) δ hδ,
    trajectoryMeasure_forever_cumulative,← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [tsum_fin_prod (fun j k => ENNReal.ofReal
    (Real.exp (-clock b*δ j) * (clock b*δ j)^k / k.factorial) *
      ennPower (fun u v : W n => ENNReal.ofReal (scanStep b u.val v.val))
        k (edgeSource x a j) (a j))]
  exact Finset.prod_congr rfl (fun j _ => killedMass_poisson_mixture b (δ j) (hδ j) _ _)

end InhomogeneousModels.ConditionedBirth
