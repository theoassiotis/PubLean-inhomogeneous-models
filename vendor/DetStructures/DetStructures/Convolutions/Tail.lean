module
public import DetStructures.Convolutions.Bounds

/-! The absolutely convergent rational tail behind Lemma 3.4. The lower bound
on rates and a geometric bound are explicit; the sum is a finite telescoping
limit, with repeated rates allowed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Filter
open scoped Topology BigOperators
namespace DetStructures.CV

theorem inv_rate_le (E : Environment) (y : ℕ) : (E.rate y)⁻¹ ≤ E.lower⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le E.lower_pos (E.lower_le y)

theorem psi_weighted_norm_le (E : Environment) (R : ℝ) (hR : E.upper < R)
    (y : ℕ) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) :
    ‖-(E.rate y : ℂ)⁻¹ * psi E y w‖ ≤ E.lower⁻¹ * circleRatio E R ^ (y + 1) := by
  rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos y)]
  exact mul_le_mul (inv_rate_le E y) (psi_norm_le_geometric E R hR y hw)
    (norm_nonneg _) (inv_nonneg.mpr E.lower_pos.le)

theorem psi_tail_majorant_summable (E : Environment) (R : ℝ) (hR : 2 * E.upper < R) (x : ℕ) :
    Summable (fun j : ℕ => E.lower⁻¹ * circleRatio E R ^ (x + j + 2)) := by
  have hUR : E.upper < R := by linarith [E.upper_pos]
  have hs := (summable_geometric_of_lt_one (circleRatio_nonneg E R hUR) (circleRatio_lt_one E R hR)).mul_left E.lower⁻¹
  simpa only [Nat.add_assoc, Nat.add_comm x] using
    (summable_nat_add_iff (x + 2)).mpr hs

theorem psi_tail_hasSum (E : Environment) (R : ℝ) (hR : 2 * E.upper < R) (x : ℕ)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) :
    HasSum (fun j : ℕ => -(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w) (psi E x w / w) := by
  have hUR : E.upper < R := by linarith [E.upper_pos]
  have hwR : ‖w‖ = R := by simpa only [mem_sphere_iff_norm, sub_zero] using hw
  have hwn := BO.sphere_ne_zero (E.upper_pos.trans hUR) hw
  have hn (j : ℕ) := psi_weighted_norm_le E R hUR (x + j + 1) hw
  have hs : Summable (fun j : ℕ => ‖-(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w‖) := by
    exact (psi_tail_majorant_summable E R hR x).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by simpa only [Nat.add_assoc] using hn j)
  have ht (j : ℕ) : -(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w =
      (psi E (x + j) w - psi E (x + (j + 1)) w) / w := by
    rw [show x + (j + 1) = x + j + 1 by omega, psi_succ]
    have hr := E.complex_rate_ne_zero (x + j + 1)
    have hp : (E.rate (x + j + 1) : ℂ) - w ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (outside_ne_rate E (by rwa [hwR]) _))
    field_simp
    ring
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  have hlim : Tendsto (fun j : ℕ => psi E (x + j) w) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm x] using
      (psi_tendsto_zero E R hR hw).comp (Filter.tendsto_add_atTop_nat x)
  have he (n : ℕ) : (∑ j ∈ Finset.range n, -(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w) =
      (psi E x w - psi E (x + n) w) / w := by
    simp_rw [ht]
    rw [← Finset.sum_div, Finset.sum_range_sub']
    simp only [Nat.add_zero]
  simp_rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hlim).div_const w

end DetStructures.CV
