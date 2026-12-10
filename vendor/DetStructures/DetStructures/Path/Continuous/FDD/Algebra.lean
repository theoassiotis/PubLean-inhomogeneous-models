module

public import DetStructures.Path.PoissonClock.FDD
public import DetStructures.Uniformization.Semigroup

/-! Finite cumulative sums and nonnegative Poisson mixtures used to compute
actual real-time finite-dimensional path laws. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal

namespace DetStructures.Path.ContinuousFDD

@[simp] theorem cumulative_zero {A : Type*} [AddCommMonoid A] {n : ℕ}
    (v : Fin (n+1) → A) : Clock.cumulative v 0 = v 0 := by
  have h := Clock.cumulative_cons_zero (v 0) (Fin.tail v)
  simpa only [Fin.cons_self_tail] using h

theorem cumulative_step {A : Type*} [AddCommMonoid A] {n : ℕ}
    (v : Fin (n+1) → A) (j : Fin n) :
    Clock.cumulative v j.succ = Clock.cumulative v j.castSucc + v j.succ := by
  have he : Finset.univ.filter (fun k : Fin (n+1) => k ≤ j.succ) =
      insert j.succ (Finset.univ.filter (fun k => k ≤ j.castSucc)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hn : j.succ ∉ Finset.univ.filter (fun k : Fin (n+1) => k ≤ j.castSucc) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact j.castSucc_lt_succ
  unfold Clock.cumulative
  simp only [← Finset.sum_filter]
  rw [he, Finset.sum_insert hn, add_comm]

theorem cumulative_nat_injective {n : ℕ} :
    Function.Injective (Clock.cumulative (m := n) (α := ℕ)) := by
  intro d e h
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    induction i using Fin.inductionOn with
    | zero => simpa only [cumulative_zero] using congrFun h 0
    | succ j ih =>
      have hj := congrFun h j.succ
      rw [cumulative_step, cumulative_step] at hj
      have hp := congrFun h j.castSucc
      omega

def incrementsNat {n : ℕ} (k : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (k 0) (fun j => k j.succ - k j.castSucc)

theorem cumulative_incrementsNat {n : ℕ} (k : Fin (n+1) → ℕ) (hk : Monotone k) :
    Clock.cumulative (incrementsNat k) = k := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp [incrementsNat]
  | succ j ih =>
    rw [cumulative_step, ih]
    simp only [incrementsNat, Fin.cons_succ]
    exact Nat.add_sub_of_le (hk j.castSucc_le_succ)

theorem cumulative_nat_mono {n : ℕ} (d : Fin n → ℕ) : Monotone (Clock.cumulative d) := by
  intro i j hij
  unfold Clock.cumulative
  simp only [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans hij
  · intro _ _ _
    exact Nat.zero_le _

theorem cumulative_real_nonneg {n : ℕ} (δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (j : Fin n) : 0 ≤ Clock.cumulative δ j := by
  unfold Clock.cumulative
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp_all

theorem cumulative_real_mono {n : ℕ} (δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    Monotone (Clock.cumulative δ) := by
  intro i j hij
  unfold Clock.cumulative
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hki hkj hkj
  · exact le_rfl
  · exact False.elim (hkj (hki.trans hij))
  · exact hδ k
  · exact le_rfl

def intervals {n : ℕ} (t : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (t 0) (fun j => t j.succ - t j.castSucc)

theorem intervals_nonneg {n : ℕ} (t : Fin (n+1) → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hm : Monotone t) : ∀ i, 0 ≤ intervals t i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ht 0
  · exact sub_nonneg.mpr (hm j.castSucc_le_succ)

theorem cumulative_intervals {n : ℕ} (t : Fin (n+1) → ℝ) :
    Clock.cumulative (intervals t) = t := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp [intervals]
  | succ j ih =>
    rw [cumulative_step, ih]
    simp only [intervals, Fin.cons_succ]
    ring

theorem tsum_fin_prod {n : ℕ} (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' d : Fin n → ℕ, ∏ j, f j (d j)) = ∏ j, ∑' k, f j k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

theorem poisson_mixture_ofReal {α : Type*} (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (c t : ℝ) (hct : 0 ≤ c*t) (x y : α) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c*t) * (c*t)^n / n.factorial) *
      ENNReal.ofReal (matrixPower p n x y)) =
      ENNReal.ofReal (poissonEvolution c p t x y) := by
  have hs := (poissonEvolution_entry_summable hp c t hct x y).mul_left
    (Real.exp (-c*t))
  have hs' : Summable (fun n : ℕ =>
      (Real.exp (-c*t) * (c*t)^n / n.factorial) * matrixPower p n x y) :=
    hs.congr (fun n => by ring)
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal
        ((Real.exp (-c*t) * (c*t)^n / n.factorial) * matrixPower p n x y) := by
      apply tsum_congr
      intro n
      exact (ENNReal.ofReal_mul (by positivity :
        0 ≤ Real.exp (-c*t) * (c*t)^n / n.factorial)).symm
    _ = ENNReal.ofReal (∑' n : ℕ,
        (Real.exp (-c*t) * (c*t)^n / n.factorial) * matrixPower p n x y) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg _ hs'
      intro n
      exact mul_nonneg (by positivity) ((matrixPower_countingProbability hp n x).1 y)
    _ = _ := by
      congr 1
      rw [poissonEvolution, ← tsum_mul_left]
      apply tsum_congr
      intro n
      ring

end DetStructures.Path.ContinuousFDD
