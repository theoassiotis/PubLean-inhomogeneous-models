module

public import Mathlib.Probability.Distributions.Poisson.Basic

/-! The actual Poisson tail, represented by the finite exponential sum used
in the heat Taylor remainder for the scaling limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal
namespace KM.ScalingPoisson

/-- The upper tail at the inclusive cutoff `k`, expressed as a finite
Taylor sum so it also gives the heat remainder at rate zero. -/
def tail (r : ℝ) (k : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range k, Real.exp (-r) * r^i / i.factorial

/-- The upper tail as the sum of the Poisson masses from the cutoff on. -/
theorem tail_eq_tsum {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    tail r k = ∑' i : ℕ, Real.exp (-r) * r^(k+i) / (k+i).factorial := by
  let f (i : ℕ) : ℝ := Real.exp (-r) * r^i / i.factorial
  have hf : HasSum f 1 := hasSum_one_poissonMeasure ⟨r, hr⟩
  have h := hf.summable.sum_add_tsum_nat_add k
  rw [hf.tsum_eq] at h
  unfold tail
  change 1 - ∑ i ∈ Finset.range k, f i = ∑' i : ℕ, f (k+i)
  rw [← h]
  simp only [add_sub_cancel_left, Nat.add_comm k]

/-- The finite Taylor expression is the probability of the actual Poisson
upper tail, including rate zero and cutoff zero. -/
theorem tail_eq_measureReal (r : ℝ≥0) (k : ℕ) :
    tail r k = (poissonMeasure r).real (Ici k) := by
  have hset : (Iio k : Set ℕ) = ⋃ i ∈ Finset.range k, ({i} : Set ℕ) := by
    ext i
    simp
  have hsum : (poissonMeasure r).real (Iio k) =
      ∑ i ∈ Finset.range k, (poissonMeasure r).real {i} := by
    rw [hset]
    apply measureReal_biUnion_finset
    · intro i _ j _ hij
      simpa using hij
    · intro i _
      exact measurableSet_singleton i
    · intro i _
      exact measure_ne_top _ _
  simp only [poissonMeasure_real_singleton] at hsum
  rw [tail, ← hsum, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]

theorem tail_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ tail r k := by
  rw [tail_eq_tsum hr]
  exact tsum_nonneg fun _ => by positivity

theorem tail_le_one {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : tail r k ≤ 1 := by
  unfold tail
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)

@[simp] theorem tail_rate_zero (k : ℕ) : tail 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [tail]
  | succ k =>
    rw [tail_eq_tsum (show (0 : ℝ) ≤ 0 from le_rfl)]
    simp [Nat.succ_add]

end KM.ScalingPoisson
