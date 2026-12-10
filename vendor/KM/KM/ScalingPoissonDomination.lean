module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import KM.ScalingStatements

/-! Uniform small-spectral-coordinate control for negative powers in the
scaling kernel. A fixed factorial moment suffices, with the order of the
moment equal to the magnitude of the negative power. -/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology NNReal
namespace KM.ScalingLimit

private theorem factorial_shift_bound (k i d : ℕ) :
    (k+i).factorial * (k+1)^d ≤ (k+d+i).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, show k + (d+1) + i = (k+d+i)+1 by omega,
      Nat.factorial_succ]
    calc
      _ ≤ (k+d+i).factorial * (k+1) := Nat.mul_le_mul_right _ ih
      _ ≤ (k+d+i).factorial * (k+d+i+1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

private theorem poisson_term_shift_le (r : ℝ) (hr : 0 ≤ r) (k i d : ℕ) :
    Real.exp (-r) * r^(k+d+i) / ((k+d+i).factorial : ℝ) ≤
      (r / ((k:ℝ)+1))^d * (Real.exp (-r) * r^(k+i) / ((k+i).factorial : ℝ)) := by
  have hfac :
      ((k+i).factorial : ℝ) * ((k:ℝ)+1)^d ≤ ((k+d+i).factorial : ℝ) := by
    exact_mod_cast factorial_shift_bound k i d
  calc
    _ ≤ (Real.exp (-r) * r^(k+d+i)) /
        (((k+i).factorial : ℝ) * ((k:ℝ)+1)^d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = _ := by
      rw [show k+d+i = (k+i)+d by omega, pow_add, div_pow]
      ring

/-- A fixed factorial moment bounds the Poisson tail at `k+d`.
The statement is the finite complement of the Poisson masses. -/
theorem poissonComplement_shift_le (r : ℝ) (hr : 0 ≤ r) (k d : ℕ) :
    1 - (∑ i ∈ Finset.range (k+d), Real.exp (-r) * r^i / (i.factorial : ℝ)) ≤
      (r / ((k:ℝ)+1))^d := by
  let f (n : ℕ) : ℝ := Real.exp (-r) * r^n / (n.factorial : ℝ)
  have hs : HasSum f 1 := ProbabilityTheory.hasSum_one_poissonMeasure (⟨r, hr⟩ : ℝ≥0)
  have hsa (m : ℕ) : Summable fun i : ℕ => f (m+i) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff m).2 hs.summable
  have hm (m : ℕ) : 1 - (∑ i ∈ Finset.range m, f i) = ∑' i : ℕ, f (m+i) := by
    have h := hs.summable.sum_add_tsum_nat_add m
    rw [hs.tsum_eq] at h
    rw [← h]
    simp [Nat.add_comm]
  change 1 - (∑ i ∈ Finset.range (k+d), f i) ≤ _
  rw [hm]
  calc
    _ ≤ ∑' i : ℕ, (r / ((k:ℝ)+1))^d * f (k+i) :=
      (hsa (k+d)).tsum_le_tsum (fun i => poisson_term_shift_le r hr k i d)
        ((hsa k).mul_left _)
    _ = (r / ((k:ℝ)+1))^d * (∑' i : ℕ, f (k+i)) := ((hsa k).tsum_mul_left _)
    _ ≤ (r / ((k:ℝ)+1))^d * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hm]
      exact sub_le_self _ (Finset.sum_nonneg fun i _ => by dsimp [f]; positivity)
    _ = _ := mul_one _

/-- The moving discrete threshold is within a fixed error of `Nη`,
including the initial values where natural subtraction truncates. -/
theorem cutoff_near (η : ℝ) (hη : 0 ≤ η) (N m j : ℕ) :
    |((displacement η N+m-j : ℕ) : ℝ) - (N:ℝ)*η| ≤ (m:ℝ)+j+1 := by
  let a := displacement η N
  have hfloor_le : (a:ℝ) ≤ (N:ℝ)*η :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hη)
  have hfloor_gt : (N:ℝ)*η < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : ((a+m-j : ℕ) : ℝ) ≤ (a:ℝ)+m := by exact_mod_cast Nat.sub_le (a+m) j
  have h₂ : (a:ℝ) ≤ ((a+m-j : ℕ):ℝ)+j := by
    exact_mod_cast (show a ≤ (a+m-j)+j by omega)
  change |((a+m-j : ℕ):ℝ) - (N:ℝ)*η| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A shift by a fixed number of terms still leaves a cutoff that grows
at least as fast as `Nη/2`. -/
theorem eventually_cutoff_shift_bound (η : ℝ) (hη : 0 < η) (m j d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      d ≤ displacement η N + m - j ∧
        (N:ℝ)*(η/2) ≤ ((displacement η N + m - j - d : ℕ) : ℝ) + 1 := by
  have hlarge : ∀ᶠ N : ℕ in atTop, (m:ℝ)+j+1+d ≤ (N:ℝ)*(η/2) := by
    have ht : Tendsto (fun N : ℕ => (N:ℝ)*(η/2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < η/2)
    exact ht.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with N hn
  let k := displacement η N + m - j
  have hnear : -( (m:ℝ)+j+1) ≤ (k:ℝ) - (N:ℝ)*η :=
    (abs_le.mp (cutoff_near η hη.le N m j)).1
  have hk : (d:ℝ) ≤ (k:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg N) hη.le]
  have hdk : d ≤ k := by exact_mod_cast hk
  refine ⟨hdk, ?_⟩
  change (N:ℝ)*(η/2) ≤ ((k-d : ℕ):ℝ)+1
  rw [Nat.cast_sub hdk]
  nlinarith

end KM.ScalingLimit
