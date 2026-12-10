module

public import InhomogeneousModels.ConditionedBirth
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Literal infinite survival for the independently constructed clock and
skeleton. The limit is a probability of the actual all-real-times event. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path

abbrev ActualSample (n : ℕ) := Sample (Fin n → ℕ)

def actualMeasure {n : ℕ} (b : Fin n → Rates) (x : W n) : Measure (ActualSample n) :=
  pathMeasure (clock b) (scanStep b) (scanStep_countingProbability b) x.val

instance actualMeasure_probability {n : ℕ} (b : Fin n → Rates) (x : W n) :
    IsProbabilityMeasure (actualMeasure b x) :=
  pathMeasure_probability (clock_pos b) _ _ _

/-- Every nonnegative real time is tested, including time zero. -/
def ForeverEvent (n : ℕ) : Set (ActualSample n) :=
  {ω | ∀ t : ℝ, 0 ≤ t → StrictMono (timeState t ω)}

theorem survivalEvent_eq_joint_union {n : ℕ} (t : ℝ) (ht : 0 ≤ t) :
    SurvivalEvent (α := Fin n → ℕ) StrictMono t =
      ⋃ y : W n, JointEvent StrictMono t y.val := by
  ext ω
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨⟨timeState t ω, h t ht le_rfl⟩, rfl, h⟩
  · intro h
    obtain ⟨y, hy⟩ := mem_iUnion.mp h
    exact hy.2

theorem measurableSet_survivalEvent {n : ℕ} (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet (SurvivalEvent (α := Fin n → ℕ) StrictMono t) := by
  rw [survivalEvent_eq_joint_union t ht]
  exact MeasurableSet.iUnion (fun y => measurableSet_jointEvent StrictMono t ht y.val)

theorem foreverEvent_eq_iInter (n : ℕ) :
    ForeverEvent n = ⋂ N : ℕ, SurvivalEvent StrictMono (N : ℝ) := by
  ext ω
  constructor
  · intro h
    exact mem_iInter.mpr (fun _ t ht _ => h t ht)
  · intro h t ht
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact (mem_iInter.mp h N) t ht hN

theorem measurableSet_foreverEvent (n : ℕ) : MeasurableSet (ForeverEvent n) := by
  rw [foreverEvent_eq_iInter]
  exact MeasurableSet.iInter (fun N => measurableSet_survivalEvent (N : ℝ) (by positivity))

/-- Summing the actual endpoint-and-survival events gives exactly the
finite-horizon survival probability. -/
theorem survival_probability_eq_sum {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0 ≤ t) (x : W n) :
    (actualMeasure b x).real (SurvivalEvent StrictMono t) =
      ∑' y : W n, killedMass b t x y := by
  have hd : Pairwise (fun y z : W n =>
      Disjoint (JointEvent StrictMono t y.val) (JointEvent StrictMono t z.val)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro ω hy hz
    exact hyz (Subtype.ext (hy.1.symm.trans hz.1))
  rw [measureReal_def, survivalEvent_eq_joint_union t ht,
    measure_iUnion hd (fun y => measurableSet_jointEvent StrictMono t ht y.val),
    ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro y
    exact killedMass_eq_path_probability b t ht x y
  · exact fun _ => measure_ne_top _ _

/-- The literal all-time survival probability is the limit of the sums of
the actual killed endpoint masses. No determinant or harmonic input is used. -/
theorem survival_probability_tendsto_forever {n : ℕ} (b : Fin n → Rates) (x : W n) :
    Tendsto (fun N : ℕ => ∑' y : W n, killedMass b (N : ℝ) x y) atTop
      (𝓝 ((actualMeasure b x).real (ForeverEvent n))) := by
  have hanti : Antitone (fun N : ℕ =>
      SurvivalEvent (α := Fin n → ℕ) StrictMono (N : ℝ)) := by
    intro N M hNM ω hω t ht htN
    exact hω t ht (htN.trans (by exact_mod_cast hNM))
  have h := tendsto_measure_iInter_atTop (μ := actualMeasure b x)
    (fun N : ℕ => (measurableSet_survivalEvent (N : ℝ) (by positivity)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [← foreverEvent_eq_iInter] at h
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (actualMeasure b x) (ForeverEvent n))).comp h
  simpa only [Function.comp_def, measureReal_def,
    ← survival_probability_eq_sum b _ (Nat.cast_nonneg _) x] using hr

/-- Any explicit limiting value of the genuine finite-horizon survival
sums is the probability of infinite survival. -/
theorem forever_probability_eq_of_tendsto {n : ℕ} (b : Fin n → Rates) (x : W n)
    (h : ℝ) (hh : Tendsto (fun N : ℕ => ∑' y : W n, killedMass b (N : ℝ) x y)
      atTop (𝓝 h)) : (actualMeasure b x).real (ForeverEvent n) = h :=
  tendsto_nhds_unique (survival_probability_tendsto_forever b x) hh

end InhomogeneousModels.ConditionedBirth
