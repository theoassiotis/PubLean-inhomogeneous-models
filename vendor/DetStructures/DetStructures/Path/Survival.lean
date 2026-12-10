module

public import DetStructures.Path.Continuous
public import DetStructures.Path.PoissonClock.Marginal

/-! The genuine all-real-times endpoint/survival event of the constructed
clock-and-trajectory path has the killed uniformisation probability. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal BigOperators
namespace DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem jointEvent_measure_eq_tsum {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (x y : α) :
    pathMeasure c p hp x (JointEvent safe t y) =
      ∑' n : ℕ, Clock.clockMeasure c {a | Clock.count t a = n} *
        trajectoryMeasure p hp x (PrefixEvent safe n y) := by
  let A : ℕ → Set Clock.Space := fun n =>
    {a | Clock.GoodClock a ∧ Clock.count t a = n}
  let B : ℕ → Set (Sample α) := fun n => A n ×ˢ PrefixEvent safe n y
  have hA (n : ℕ) : MeasurableSet (A n) :=
    Clock.measurableSet_goodClock.inter
      ((Clock.measurable_count t) (measurableSet_singleton n))
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (hA n).prod (measurableSet_prefixEvent safe n y)
  have hdisj : Pairwise (fun n m => Disjoint (B n) (B m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    rintro ω ⟨⟨_, hn⟩, _⟩ ⟨⟨_, hm⟩, _⟩
    exact hnm (hn.symm.trans hm)
  have hbad : Clock.clockMeasure c {a | ¬ Clock.GoodClock a} = 0 := by
    simpa only [ae_iff] using Clock.ae_goodClock hc
  have hd : Disjoint (⋃ n, B n)
      ({a : Clock.Space | ¬ Clock.GoodClock a} ×ˢ PrefixEvent safe 0 y) := by
    apply Set.disjoint_left.mpr
    rintro ω hω ⟨hbad, _⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    exact hbad hn.1.1
  have hmBad : MeasurableSet
      ({a : Clock.Space | ¬ Clock.GoodClock a} ×ˢ PrefixEvent safe 0 y) :=
    Clock.measurableSet_goodClock.compl.prod (measurableSet_prefixEvent safe 0 y)
  rw [jointEvent_decomposition safe t ht y]
  change (Clock.clockMeasure c).prod (trajectoryMeasure p hp x)
    ((⋃ n, B n) ∪ ({a : Clock.Space | ¬ Clock.GoodClock a} ×ˢ PrefixEvent safe 0 y)) = _
  rw [measure_union hd hmBad, Measure.prod_prod, hbad, zero_mul, add_zero,
    measure_iUnion hdisj hB]
  apply tsum_congr
  intro n
  rw [show B n = A n ×ˢ PrefixEvent safe n y from rfl, Measure.prod_prod]
  congr 1
  apply measure_congr
  filter_upwards [Clock.ae_goodClock hc] with a ha
  simp [A, ha]

/-- Probability of the literal path event, with both endpoints included in
the safety test, equals the independently specified killed Poisson kernel. -/
theorem jointEvent_real_eq_poisson {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (x y : {a // safe a}) :
    (pathMeasure c p hp x.val).real (JointEvent safe t y.val) =
      poissonEvolution c (fun a b : {a // safe a} => p a.val b.val) t x y := by
  letI := Clock.clockMeasure_probability hc
  rw [measureReal_def, jointEvent_measure_eq_tsum hc p hp safe t ht,
    ENNReal.tsum_toReal_eq]
  · rw [poissonEvolution, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [ENNReal.toReal_mul, Clock.measure_count hc n ht,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      trajectoryMeasure_prefixEvent_real p hp safe]
    simp only [neg_mul]
    ring
  · intro n
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end DetStructures.Path
