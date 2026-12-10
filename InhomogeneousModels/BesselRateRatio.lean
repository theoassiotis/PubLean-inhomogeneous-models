module

public import InhomogeneousModels.BesselRateLimit

/-! Uniform ratio control for the first factor in (146), using (147). The
estimates hold on bounded disks in both variables, hence on the source's
fixed circles |v|=2 and |z|=1. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselRateLimit

def normalizedRatio (a : Rates) (ζ : ℝ) (N : ℕ) (vz : ℂ × ℂ) : ℂ :=
  normalizedProduct a ζ N vz.1 / normalizedProduct a ζ N vz.2

/-- Quantitative control of the ratio of (147)'s products. The logarithmic
proof avoids any unsupported interchange with a vanishing denominator. -/
theorem normalizedRatio_error (a : Rates) (ζ ā : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    (herr : 2 * errorBound a ζ ā ρ N < 1) {v z : ℂ} (hv : ‖v‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
    ‖normalizedRatio a ζ N (v, z) - Complex.exp ((v - z) * ((ζ * (ā - 1) : ℝ) : ℂ))‖ ≤
      (4 * Real.exp (2 * ρ * |ζ * (ā - 1)|)) * errorBound a ζ ā ρ N := by
  let c : ℂ := ((ζ * (ā - 1) : ℝ) : ℂ)
  let L := normalizedLog a ζ N v - normalizedLog a ζ N z
  have he : ‖L - (v - z) * c‖ ≤ 2 * errorBound a ζ ā ρ N := by
    have hh : L - (v - z) * c =
        (normalizedLog a ζ N v - v * c) - (normalizedLog a ζ N z - z * c) := by dsimp [L]; ring
    rw [hh]
    exact (norm_sub_le _ _).trans (by
      simpa only [two_mul] using add_le_add
        (normalizedLog_error_mean a ζ ā hN hρ hsmall hv)
        (normalizedLog_error_mean a ζ ā hN hρ hsmall hz))
  have hnorm : ‖(v - z) * c‖ ≤ 2 * ρ * |ζ * (ā - 1)| := by
    rw [norm_mul, show ‖c‖ = |ζ * (ā - 1)| by
      dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs]]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hExp : ‖Complex.exp ((v - z) * c)‖ ≤ Real.exp (2 * ρ * |ζ * (ā - 1)|) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hnorm)
  have hratio : normalizedRatio a ζ N (v, z) = Complex.exp L := by
    rw [normalizedRatio, ← exp_normalizedLog a ζ hN hρ hsmall hv,
      ← exp_normalizedLog a ζ hN hρ hsmall hz, ← Complex.exp_sub]
  rw [hratio]
  calc
    _ ≤ (1 + (1 : ℝ)) * ‖Complex.exp ((v - z) * c)‖ * ‖L - (v - z) * c‖ :=
      Complex.locally_lipschitz_exp (by norm_num) le_rfl _ _ (he.trans_lt herr)
    _ ≤ (2 * Real.exp (2 * ρ * |ζ * (ā - 1)|)) * (2 * errorBound a ζ ā ρ N) := by
      norm_num only [one_add_one_eq_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hExp (by norm_num)) he
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The uniform ratio limit used immediately after (147). -/
theorem normalizedRatio_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (normalizedRatio a ζ)
      (fun vz : ℂ × ℂ => Complex.exp ((vz.1 - vz.2) * ((ζ * (ā - 1) : ℝ) : ℂ)))
      atTop ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have herror := errorBound_tendsto a ζ ā hmean ρ
  have herr : Tendsto (fun N => 2 * errorBound a ζ ā ρ N) atTop (𝓝 0) := by
    simpa using herror.const_mul 2
  have hscaled : Tendsto (fun N => (4 * Real.exp (2 * ρ * |ζ * (ā - 1)|)) * errorBound a ζ ā ρ N)
      atTop (𝓝 0) := by simpa using herror.const_mul (4 * Real.exp (2 * ρ * |ζ * (ā - 1)|))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (ρ * coefficientBound a ζ)),
    herr.eventually_lt_const (by norm_num : (0 : ℝ) < 1), hscaled.eventually_lt_const hε] with N hN hsmall herr hbound
  intro vz hvz
  rw [dist_comm, dist_eq_norm]
  exact (normalizedRatio_error a ζ ā hN hρ hsmall herr
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hvz.1)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hvz.2)).trans_lt hbound

/-- Exact normalized form of the first factor in (146). It is valid even
when the product denominator vanishes, since division is total in ℂ. -/
theorem rescaled_p_ratio (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {v z : ℂ} (hv : v ≠ 0) (hz : z ≠ 0) :
    (v / z) ^ N * (p a N (1 - (N : ℂ) / ((ζ : ℂ) * v)) /
      p a N (1 - (N : ℂ) / ((ζ : ℂ) * z))) = normalizedRatio a ζ N (v, z) := by
  rw [rescaled_p a ζ hζ hN hv, rescaled_p a ζ hζ hN hz, normalizedRatio]
  have hζ' : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have ha : (∏ k ∈ Finset.range N, (a.atSite k : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact_mod_cast (a.atSite_pos k).ne'
  by_cases hP : normalizedProduct a ζ N z = 0
  · simp [hP]
  · simp only [div_pow, mul_pow]
    field_simp

end BesselRateLimit
end InhomogeneousModels
