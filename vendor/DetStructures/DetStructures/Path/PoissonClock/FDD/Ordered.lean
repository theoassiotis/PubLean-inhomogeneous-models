module

public import DetStructures.Path.PoissonClock.FDD

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace DetStructures.Path.Clock

/-- The lengths of the successive intervals ending at a finite vector of absolute times. -/
def intervalLength : {m : ℕ} → (Fin m → ℝ≥0) → Fin m → ℝ
  | 0, _ => Fin.elim0
  | _ + 1, t => Fin.cons (t 0 : ℝ) (fun i => (t i.succ : ℝ) - (t i.castSucc : ℝ))

@[simp] theorem intervalLength_zero {m : ℕ} (t : Fin (m + 1) → ℝ≥0) :
    intervalLength t 0 = (t 0 : ℝ) := rfl

@[simp] theorem intervalLength_succ {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (i : Fin m) :
    intervalLength t i.succ = (t i.succ : ℝ) - (t i.castSucc : ℝ) := rfl

theorem intervalLength_nonneg {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t) (i : Fin m) :
    0 ≤ intervalLength t i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | zero => exact (t 0).coe_nonneg
    | succ i =>
      exact sub_nonneg.2 (show (t i.castSucc : ℝ) ≤ t i.succ from ht (by change i.val ≤ i.val + 1; omega))

theorem cumulative_succ {α : Type*} [AddCommMonoid α] {m : ℕ}
    (v : Fin (m + 1) → α) (i : Fin m) :
    cumulative v i.succ = cumulative v i.castSucc + v i.succ := by
  unfold cumulative
  calc
    _ = ∑ j : Fin (m + 1), ((if j ≤ i.castSucc then v j else 0) +
          (if j = i.succ then v j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all [Fin.le_iff_val_le_val, Fin.ext_iff] <;> omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

@[simp] theorem cumulative_intervalLength {m : ℕ} (t : Fin m → ℝ≥0) (i : Fin m) :
    cumulative (intervalLength t) i = (t i : ℝ) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => simp [intervalLength]
    | succ i ih =>
      rw [cumulative_succ, ih, intervalLength_succ]
      ring

/-- Joint arrival counts at ordered absolute times, expressed by independent interval masses. -/
theorem measure_ordered_count {c : ℝ} (hc : 0 < c) {m : ℕ}
    (t : Fin m → ℝ≥0) (ht : Monotone t) (d : Fin m → ℕ) :
    clockMeasure c {ω : Space | ∀ i, count (t i : ℝ) ω = cumulative d i} =
      ∏ i, ENNReal.ofReal (Real.exp (-c * intervalLength t i) *
        (c * intervalLength t i) ^ (d i) / (d i).factorial) := by
  simpa only [cumulative_intervalLength] using
    measure_joint_count hc (intervalLength t) (intervalLength_nonneg t ht) d

end DetStructures.Path.Clock
