module
public import DetStructures.Convolutions.Deformation

/-! Explicit geometric tail bounds on an enlarged enclosing circle. These
supply actual absolute convergence for integer-degree Psi propagation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Filter
open scoped Topology BigOperators
namespace DetStructures.CV

def circleRatio (E : Environment) (R : ℝ) : ℝ := E.upper / (R - E.upper)

theorem circleRatio_nonneg (E : Environment) (R : ℝ) (hR : E.upper < R) : 0 ≤ circleRatio E R := by
  exact div_nonneg E.upper_pos.le (sub_pos.mpr hR).le

theorem circleRatio_lt_one (E : Environment) (R : ℝ) (hR : 2 * E.upper < R) : circleRatio E R < 1 := by
  unfold circleRatio
  have hden : 0 < R - E.upper := by linarith [E.upper_pos]
  exact (div_lt_one hden).mpr (by linarith)

theorem psi_norm_le_geometric (E : Environment) (R : ℝ) (hR : E.upper < R)
    (y : ℕ) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) :
    ‖psi E y w‖ ≤ circleRatio E R ^ (y + 1) := by
  have hwR : ‖w‖ = R := by simpa only [mem_sphere_iff_norm, sub_zero] using hw
  have hden (k : ℕ) : R - E.upper ≤ ‖(E.rate k : ℂ) - w‖ := by
    calc
      R - E.upper ≤ R - E.rate k := sub_le_sub_left (E.le_upper k) R
      _ = ‖w‖ - ‖(E.rate k : ℂ)‖ := by rw [hwR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos k)]
      _ ≤ ‖w - (E.rate k : ℂ)‖ := norm_sub_norm_le _ _
      _ = ‖(E.rate k : ℂ) - w‖ := norm_sub_rev _ _
  have hf (k : ℕ) : ‖(E.rate k : ℂ) / ((E.rate k : ℂ) - w)‖ ≤ circleRatio E R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos k)]
    exact ((div_le_div_of_nonneg_left (E.rate_pos k).le (sub_pos.mpr hR) (hden k))).trans
      (div_le_div_of_nonneg_right (E.le_upper k) (sub_pos.mpr hR).le)
  unfold psi
  calc
    _ ≤ ∏ k ∈ Finset.range (y + 1), ‖(E.rate k : ℂ) / ((E.rate k : ℂ) - w)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _k ∈ Finset.range (y + 1), circleRatio E R :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hf k)
    _ = _ := by simp

theorem psi_tendsto_zero (E : Environment) (R : ℝ) (hR : 2 * E.upper < R)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) : Tendsto (fun y => psi E y w) atTop (𝓝 0) := by
  have hUR : E.upper < R := by linarith [E.upper_pos]
  have hq0 := circleRatio_nonneg E R hUR
  have hq1 := circleRatio_lt_one E R hR
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have ht : Tendsto (fun y => circleRatio E R ^ (y + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using hq.mul_const (circleRatio E R)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => psi_norm_le_geometric E R hUR y hw) ht

end DetStructures.CV
