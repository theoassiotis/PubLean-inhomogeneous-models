module
public import DetStructures.CountableEnsemble.Bounds

/-! Actual absolute convergence of spatial propagation against the contour Psi
family, controlled by the birth-power majorant at spectral parameter -1. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CountableEnsemble

theorem Psi_majorant_bound (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (i x : ℕ) :
    ‖BO.Psi E t R i x‖ * SM.pMajorant E 1 x ≤ BO.powerMajorant E t 1 i 0 x := by
  rw [BO.Psi_eq_birthPower E t ht R hR]
  have hp := BO.birthPower_p_norm_le E t ht 1 zero_le_one i 0 x
    (u := -(1 : ℂ)) (by norm_num)
  have he : p E x (-1 : ℂ) = (SM.pMajorant E 1 x : ℂ) := by
    simpa only [Complex.ofReal_one] using SM.p_neg_eq_majorant E 1 x
  rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (SM.pMajorant_nonneg E 1 zero_le_one x)] at hp
  exact hp

theorem Psi_majorant_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (i : ℕ) :
    Summable (fun x => ‖BO.Psi E t R i x‖ * SM.pMajorant E 1 x) := by
  apply Summable.of_nonneg_of_le _ (Psi_majorant_bound E t ht R hR i)
    (BO.powerMajorant_summable E t ht 1 zero_le_one i 0)
  intro x
  exact mul_nonneg (norm_nonneg _) (SM.pMajorant_nonneg E 1 zero_le_one x)

theorem spatial_Psi_norm_bound (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i x : ℕ) :
    ‖(CV.spatialConvolution E (k + 1) y x : ℂ) * BO.Psi E t R i x‖ ≤
      (E.rate y)⁻¹ * BO.powerMajorant E t 1 i 0 x := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((E.rate y)⁻¹ * SM.pMajorant E 1 x) * ‖BO.Psi E t R i x‖ :=
      mul_le_mul_of_nonneg_right (spatialConvolution_abs_le_majorant E k y x) (norm_nonneg _)
    _ = (E.rate y)⁻¹ * (‖BO.Psi E t R i x‖ * SM.pMajorant E 1 x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Psi_majorant_bound E t ht R hR i x)
      (inv_pos.mpr (E.rate_pos y)).le

theorem spatial_Psi_summable_norm (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i : ℕ) :
    Summable (fun x => ‖(CV.spatialConvolution E (k + 1) y x : ℂ) * BO.Psi E t R i x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (spatial_Psi_norm_bound E t ht R hR k y i)
    ((BO.powerMajorant_summable E t ht 1 zero_le_one i 0).mul_left (E.rate y)⁻¹)

theorem spatial_Psi_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i : ℕ) :
    Summable (fun x => (CV.spatialConvolution E (k + 1) y x : ℂ) * BO.Psi E t R i x) :=
  (spatial_Psi_summable_norm E t ht R hR k y i).of_norm

theorem spatial_Psi_partial_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i : ℕ) :
    Tendsto (fun B => ∑ x ∈ Finset.range B,
      (CV.spatialConvolution E (k + 1) y x : ℂ) * BO.Psi E t R i x) atTop
      (𝓝 (∑' x, (CV.spatialConvolution E (k + 1) y x : ℂ) * BO.Psi E t R i x)) :=
  (spatial_Psi_summable E t ht R hR k y i).hasSum.tendsto_sum_nat

/-- The distance-zero endpoint is a single summand; positive distances use
our actual product majorant. -/
theorem spatial_Psi_summable_all (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i : ℕ) :
    Summable (fun x => (CV.spatialConvolution E k y x : ℂ) * BO.Psi E t R i x) := by
  cases k with
  | zero =>
    apply summable_of_ne_finset_zero (s := {y})
    intro x hx
    have hxy : y ≠ x := by simpa only [Finset.mem_singleton, ne_eq, eq_comm] using hx
    simp [CV.spatialConvolution, delta, hxy]
  | succ k => exact spatial_Psi_summable E t ht R hR k y i

theorem spatial_Psi_partial_tendsto_all (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k y i : ℕ) :
    Tendsto (fun B => ∑ x ∈ Finset.range B,
      (CV.spatialConvolution E k y x : ℂ) * BO.Psi E t R i x) atTop
      (𝓝 (∑' x, (CV.spatialConvolution E k y x : ℂ) * BO.Psi E t R i x)) :=
  (spatial_Psi_summable_all E t ht R hR k y i).hasSum.tendsto_sum_nat

end DetStructures.CountableEnsemble
