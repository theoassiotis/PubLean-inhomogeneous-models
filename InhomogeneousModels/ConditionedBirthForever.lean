module

public import InhomogeneousModels.ConditionedBirthForeverSkeleton
public import Mathlib.Probability.ConditionalProbability

/-! The actual independent clock path conditioned on infinite chamber
survival. The harmonic survival mass may subsequently be identified by (102). -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path

theorem foreverEvent_iff_skeleton {n : ℕ} (ω : ActualSample n)
    (hω : Clock.GoodClock ω.1) :
    ω ∈ ForeverEvent n ↔ ω.2 ∈ SkeletonForever StrictMono := by
  constructor
  · intro h k
    have he : 0 ≤ Clock.epoch ω.1 k := by
      simpa only [Clock.epoch_zero] using
        (Clock.strictMono_epoch hω.1).monotone (Nat.zero_le k)
    have hk := h (Clock.epoch ω.1 k) he
    simpa only [timeState,ite_eq_left hω,Clock.count_epoch hω] using hk
  · intro h t _
    simpa only [timeState,ite_eq_left hω] using h (Clock.count t ω.1)

theorem actualMeasure_ae_goodClock {n : ℕ} (b : Fin n → Rates) (x : W n) :
    ∀ᵐ ω ∂actualMeasure b x, Clock.GoodClock ω.1 := by
  apply (Measure.ae_prod_iff_ae_ae
    (μ := Clock.clockMeasure (clock b))
    (ν := trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val)
    (p := fun ω : ActualSample n => Clock.GoodClock ω.1)
    (Clock.measurableSet_goodClock.preimage measurable_fst)).mpr
  filter_upwards [Clock.ae_goodClock (clock_pos b)] with a ha
  exact ae_of_all _ fun _ => ha

/-- Infinite real-time survival is exactly infinite skeleton survival in
probability; the null bad-clock convention changes neither quantity. -/
theorem forever_probability_eq_skeleton {n : ℕ} (b : Fin n → Rates) (x : W n) :
    actualMeasure b x (ForeverEvent n) =
      trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val
        (SkeletonForever StrictMono) := by
  letI := Clock.clockMeasure_probability (clock_pos b)
  have he : ForeverEvent n =ᵐ[actualMeasure b x]
      (univ ×ˢ SkeletonForever StrictMono) := by
    filter_upwards [actualMeasure_ae_goodClock b x] with ω hω
    simpa only [mem_prod,mem_univ,true_and] using propext (foreverEvent_iff_skeleton ω hω)
  rw [measure_congr he]
  change (Clock.clockMeasure (clock b)).prod
    (trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val)
      (univ ×ˢ SkeletonForever StrictMono) = _
  rw [Measure.prod_prod,measure_univ,one_mul]

/-- Actual endpoint and infinite survival, before conditioning. The
future-survival factor is proved from the original skeleton prefix law. -/
theorem endpoint_forever_factor {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    actualMeasure b x {ω | timeState t ω = y.val ∧ ω ∈ ForeverEvent n} =
      actualMeasure b x (JointEvent StrictMono t y.val) *
        actualMeasure b y (ForeverEvent n) := by
  let A (m : ℕ) : Set Clock.Space := {a | Clock.count t a = m}
  let B (m : ℕ) : Set (ℕ → (Fin n → ℕ)) :=
    {ξ | ξ m = y.val ∧ ∀ k, StrictMono (ξ k)}
  have hmA (m : ℕ) : MeasurableSet (A m) :=
    (Clock.measurable_count t) (measurableSet_singleton m)
  have hmB (m : ℕ) : MeasurableSet (B m) := by
    unfold B
    measurability
  have he : {ω : ActualSample n | timeState t ω = y.val ∧ ω ∈ ForeverEvent n}
      =ᵐ[actualMeasure b x] ⋃ m, A m ×ˢ B m := by
    filter_upwards [actualMeasure_ae_goodClock b x] with ω hω
    apply propext
    simp only [mem_ofPred_eq,mem_iUnion,mem_prod,A,B]
    rw [foreverEvent_iff_skeleton ω hω]
    simp only [SkeletonForever,mem_ofPred_eq,timeState,ite_eq_left hω]
    exact ⟨fun h => ⟨Clock.count t ω.1,rfl,h⟩,
      fun ⟨m,hm,h⟩ => by simpa only [hm] using h⟩
  have hd : Pairwise (fun m k : ℕ => Disjoint (A m ×ˢ B m) (A k ×ˢ B k)) := by
    intro m k hmk
    apply disjoint_left.mpr
    rintro ω ⟨hm,_⟩ ⟨hk,_⟩
    exact hmk (hm.symm.trans hk)
  rw [measure_congr he,measure_iUnion hd (fun m => (hmA m).prod (hmB m)),
    forever_probability_eq_skeleton,
    show actualMeasure b x (JointEvent StrictMono t y.val) = _ from
      jointEvent_measure_eq_tsum (clock_pos b) (scanStep b)
        (scanStep_countingProbability b) StrictMono t ht x.val y.val,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro m
  change (Clock.clockMeasure (clock b)).prod
    (trajectoryMeasure (scanStep b) (scanStep_countingProbability b) x.val)
      (A m ×ˢ B m) = _
  rw [Measure.prod_prod,pinnedForever_factor (scanStep b)
    (scanStep_countingProbability b) StrictMono x.val m y,mul_assoc]

/-- The literal endpoint-and-forever joint probability, in real form. -/
theorem endpoint_forever_real {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    (actualMeasure b x).real {ω | timeState t ω = y.val ∧ ω ∈ ForeverEvent n} =
      killedMass b t x y * (actualMeasure b y).real (ForeverEvent n) := by
  rw [measureReal_def,endpoint_forever_factor b t ht x y,ENNReal.toReal_mul]
  exact congrArg (fun r : ℝ => r * (actualMeasure b y).real (ForeverEvent n))
    (killedMass_eq_path_probability b t ht x y)

/-- Conditioning the original independent path probability on its literal
all-time chamber survival event. -/
def foreverConditionedMeasure {n : ℕ} (b : Fin n → Rates) (x : W n) :
    Measure (ActualSample n) := ProbabilityTheory.cond (actualMeasure b x) (ForeverEvent n)

theorem foreverConditionedMeasure_probability {n : ℕ} (b : Fin n → Rates) (x : W n)
    (hx : 0 < (actualMeasure b x).real (ForeverEvent n)) :
    IsProbabilityMeasure (foreverConditionedMeasure b x) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  exact fun hz => hx.ne (by simp only [measureReal_def,hz,ENNReal.toReal_zero])

/-- The transition from any specified chamber start, under actual infinite
survival conditioning. Its normalizer is the actual survival probability. -/
theorem foreverConditionedMeasure_endpoint {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    (foreverConditionedMeasure b x).real {ω | timeState t ω = y.val} =
      killedMass b t x y *
        ((actualMeasure b y).real (ForeverEvent n) /
          (actualMeasure b x).real (ForeverEvent n)) := by
  have he : ForeverEvent n ∩ {ω : ActualSample n | timeState t ω = y.val} =
      {ω | timeState t ω = y.val ∧ ω ∈ ForeverEvent n} := by
    ext ω
    exact and_comm
  rw [measureReal_def,foreverConditionedMeasure,
    ProbabilityTheory.cond_apply (measurableSet_foreverEvent n),he,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((actualMeasure b x).real (ForeverEvent n))⁻¹ *
    (actualMeasure b x).real {ω | timeState t ω = y.val ∧ ω ∈ ForeverEvent n} = _
  rw [endpoint_forever_real b t ht x y]
  ring

/-- Substituting an independently proved positive survival eigenfunction
gives the standard Doob transition for the actual conditioned path. -/
theorem foreverConditionedMeasure_endpoint_of_survival {n : ℕ} (b : Fin n → Rates)
    (h : W n → ℝ) (hh : ∀ z, (actualMeasure b z).real (ForeverEvent n) = h z)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    (foreverConditionedMeasure b x).real {ω | timeState t ω = y.val} =
      killedMass b t x y * (h y / h x) := by
  rw [foreverConditionedMeasure_endpoint b t ht x y,hh,hh]

end InhomogeneousModels.ConditionedBirth
