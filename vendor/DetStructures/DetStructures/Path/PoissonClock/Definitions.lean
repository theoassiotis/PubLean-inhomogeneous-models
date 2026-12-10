module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-! The deterministic renewal count of a sequence of strictly positive holding times.
The total definition assigns zero when no arrival crosses the requested time. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory Filter

namespace DetStructures.Path.Clock

abbrev Space := ℕ → ℝ

def epoch (ω : Space) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ω k

def GoodClock (ω : Space) : Prop :=
  (∀ k, 0 < ω k) ∧ Tendsto (epoch ω) atTop atTop

@[simp] theorem epoch_zero (ω : Space) : epoch ω 0 = 0 := by simp [epoch]

@[simp] theorem epoch_succ (ω : Space) (n : ℕ) :
    epoch ω (n + 1) = epoch ω n + ω n := by simp [epoch, Finset.sum_range_succ]

theorem strictMono_epoch {ω : Space} (hω : ∀ k, 0 < ω k) : StrictMono (epoch ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [epoch_succ, lt_add_iff_pos_right] using hω n

theorem measurable_epoch (n : ℕ) : Measurable (fun ω : Space => epoch ω n) := by
  unfold epoch
  fun_prop

theorem exists_crossing {ω : Space} (hω : GoodClock ω) (t : ℝ) :
    ∃ n, t < epoch ω (n + 1) := by
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.1 hω.2) (t + 1)
  exact ⟨n, lt_of_lt_of_le (by linarith) (hn (n + 1) (by omega))⟩

/-- The first crossing index, with zero used if there is no crossing. -/
def count (t : ℝ) (ω : Space) : ℕ :=
  Nat.find (show ∃ n, t < epoch ω (n + 1) ∨ ¬ ∃ k, t < epoch ω (k + 1) from by
    by_cases h : ∃ k, t < epoch ω (k + 1)
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩)

theorem count_eq_find {ω : Space} {t : ℝ} (h : ∃ n, t < epoch ω (n + 1)) :
    count t ω = Nat.find h := by
  apply le_antisymm
  · apply Nat.find_min'
    exact Or.inl (Nat.find_spec h)
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ n, t < epoch ω (n + 1) ∨ ¬ ∃ k,
      t < epoch ω (k + 1) from by
        obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inl hn⟩)).resolve_right (not_not_intro h)

theorem count_upper {ω : Space} (hω : GoodClock ω) (t : ℝ) :
    t < epoch ω (count t ω + 1) := by
  rw [count_eq_find (exists_crossing hω t)]
  exact Nat.find_spec (exists_crossing hω t)

theorem epoch_count_le {ω : Space} (hω : GoodClock ω) {t : ℝ} (ht : 0 ≤ t) :
    epoch ω (count t ω) ≤ t := by
  have h := exists_crossing hω t
  rw [count_eq_find h]
  cases hn : Nat.find h with
  | zero => simpa using ht
  | succ n =>
    have hm := Nat.find_min h (show n < Nat.find h by omega)
    simpa only [not_lt, hn] using hm

theorem count_eq_iff {ω : Space} (hω : GoodClock ω) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    count t ω = n ↔ epoch ω n ≤ t ∧ t < epoch ω (n + 1) := by
  constructor
  · intro h
    subst n
    exact ⟨epoch_count_le hω ht, count_upper hω t⟩
  · rintro ⟨hl, hu⟩
    have hc := exists_crossing hω t
    rw [count_eq_find hc]
    apply (Nat.find_eq_iff hc).2
    refine ⟨hu, ?_⟩
    intro m hm
    have he := (strictMono_epoch hω.1).monotone (show m + 1 ≤ n by omega)
    exact not_lt_of_ge (he.trans hl)

theorem count_epoch {ω : Space} (hω : GoodClock ω) (n : ℕ) :
    count (epoch ω n) ω = n := by
  apply (count_eq_iff hω ?_ n).2
  · exact ⟨le_rfl, (strictMono_epoch hω.1) (by omega)⟩
  · simpa using (strictMono_epoch hω.1).monotone (show 0 ≤ n by omega)

theorem count_mono {ω : Space} (hω : GoodClock ω) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : count s ω ≤ count t ω := by
  by_contra h
  have he := (strictMono_epoch hω.1).monotone
    (show count t ω + 1 ≤ count s ω by omega)
  have := count_upper hω t
  have := epoch_count_le hω hs
  linarith

theorem count_le_iff {ω : Space} (hω : GoodClock ω) {t : ℝ} (n : ℕ) :
    count t ω ≤ n ↔ t < epoch ω (n + 1) := by
  constructor
  · intro h
    exact (count_upper hω t).trans_le ((strictMono_epoch hω.1).monotone (by omega))
  · intro h
    rw [count_eq_find (exists_crossing hω t)]
    exact Nat.find_min' _ h

theorem le_count_iff {ω : Space} (hω : GoodClock ω) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    n ≤ count t ω ↔ epoch ω n ≤ t := by
  constructor
  · intro h
    exact ((strictMono_epoch hω.1).monotone h).trans (epoch_count_le hω ht)
  · intro h
    by_contra hn
    have := count_upper hω t
    have := (strictMono_epoch hω.1).monotone (show count t ω + 1 ≤ n by omega)
    linarith

theorem count_nonpositive {ω : Space} (hω : GoodClock ω) {t : ℝ} (ht : t ≤ 0) :
    count t ω = 0 := by
  rw [count_eq_find (exists_crossing hω t), Nat.find_eq_zero]
  simpa only [epoch_succ, epoch_zero, zero_add] using ht.trans_lt (hω.1 0)

@[simp] theorem count_zero {ω : Space} (hω : GoodClock ω) : count 0 ω = 0 :=
  count_nonpositive hω le_rfl

theorem measurable_count (t : ℝ) : Measurable (count t) := by
  apply measurable_find
  intro n
  have hex : MeasurableSet {ω : Space | ∃ k, t < epoch ω (k + 1)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const (measurable_epoch (k + 1))
  exact (measurableSet_lt measurable_const (measurable_epoch (n + 1))).union hex.compl

theorem measurableSet_goodClock : MeasurableSet {ω : Space | GoodClock ω} := by
  change MeasurableSet ({ω : Space | ∀ k, 0 < ω k} ∩
    {ω : Space | Tendsto (epoch ω) atTop atTop})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
  · exact measurableSet_tendsto atTop measurable_epoch

end DetStructures.Path.Clock
