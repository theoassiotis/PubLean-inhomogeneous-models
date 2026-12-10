module
public import DetStructures.Convolutions.Core
public import DetStructures.SpectralMoments.Compact

/-! Uniform-in-degree product majorants for the actual iterated spatial sums. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble

theorem iteratedSum_nonneg (E : Environment) (k x : ℕ) : 0 ≤ iteratedSum E k x := by
  induction k generalizing x with
  | zero => simp [iteratedSum]
  | succ k ih =>
    exact Finset.sum_nonneg fun y _ => mul_nonneg (inv_nonneg.mpr (E.rate_pos y).le) (ih y)

theorem pMajorant_one_ge_one (E : Environment) (x : ℕ) : 1 ≤ SM.pMajorant E 1 x := by
  apply Finset.one_le_prod₀
  intro y _
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (E.rate_pos y).le)

theorem pMajorant_one_prefix (E : Environment) (x : ℕ) :
    SM.pMajorant E 1 x = 1 + ∑ y ∈ Finset.range x, (E.rate y)⁻¹ * SM.pMajorant E 1 y := by
  induction x with
  | zero => simp [SM.pMajorant]
  | succ x ih =>
    rw [Finset.sum_range_succ]
    have hs : SM.pMajorant E 1 (x + 1) = SM.pMajorant E 1 x * (1 + (E.rate x)⁻¹) := by
      simp [SM.pMajorant, Finset.prod_range_succ, one_div]
    rw [hs, ih]
    ring

theorem iteratedSum_le_pMajorant (E : Environment) (k x : ℕ) :
    iteratedSum E k x ≤ SM.pMajorant E 1 x := by
  induction k generalizing x with
  | zero => exact pMajorant_one_ge_one E x
  | succ k ih =>
    calc
      iteratedSum E (k + 1) x ≤ ∑ y ∈ Finset.range x, (E.rate y)⁻¹ * SM.pMajorant E 1 y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (inv_nonneg.mpr (E.rate_pos y).le)
      _ ≤ SM.pMajorant E 1 x := by rw [pMajorant_one_prefix]; linarith

theorem spatialConvolution_one (E : Environment) (y x : ℕ) :
    CV.spatialConvolution E 1 y x = CV.phi E y x := by
  simp only [CV.spatialConvolution, delta]
  by_cases h : y < x <;> simp [CV.phi, h]

theorem spatialConvolution_abs_le (E : Environment) (k y x : ℕ) :
    |CV.spatialConvolution E (k + 1) y x| ≤ (E.rate y)⁻¹ * iteratedSum E k x := by
  induction k generalizing x with
  | zero =>
    rw [spatialConvolution_one]
    simp only [iteratedSum, mul_one, CV.phi]
    split_ifs
    · rw [abs_neg, abs_of_pos (inv_pos.mpr (E.rate_pos y))]
    · simpa only [abs_zero] using (inv_pos.mpr (E.rate_pos y)).le
  | succ k ih =>
    change |∑ z ∈ Finset.range x, CV.spatialConvolution E (k + 1) y z * -(E.rate z)⁻¹| ≤ _
    calc
      _ ≤ ∑ z ∈ Finset.range x, |CV.spatialConvolution E (k + 1) y z * -(E.rate z)⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Finset.range x, ((E.rate y)⁻¹ * iteratedSum E k z) * (E.rate z)⁻¹ := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (E.rate_pos z))]
        exact mul_le_mul_of_nonneg_right (ih z) (inv_pos.mpr (E.rate_pos z)).le
      _ = (E.rate y)⁻¹ * iteratedSum E (k + 1) x := by
        simp only [iteratedSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring

theorem spatialConvolution_abs_le_majorant (E : Environment) (k y x : ℕ) :
    |CV.spatialConvolution E (k + 1) y x| ≤ (E.rate y)⁻¹ * SM.pMajorant E 1 x :=
  (spatialConvolution_abs_le E k y x).trans
    (mul_le_mul_of_nonneg_left (iteratedSum_le_pMajorant E k x) (inv_pos.mpr (E.rate_pos y)).le)

end DetStructures.CountableEnsemble
