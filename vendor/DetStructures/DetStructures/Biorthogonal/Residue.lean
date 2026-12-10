module
public import DetStructures.Biorthogonal.Contour

/-! The normalized monomial circle coefficient, including degree zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
namespace DetStructures.BO

theorem sphere_ne_zero {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ∈ sphere (0 : ℂ) r) : u ≠ 0 := by
  have hn : ‖u‖ = r := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
  intro he
  rw [he, norm_zero] at hn
  linarith

/-- The inner coefficient contour gives the Kronecker delta for all natural degrees. -/
theorem contour_monomial_quotient (r : ℝ) (hr : 0 < r) (i j : ℕ) :
    contour r (fun u => u ^ i / u ^ (j + 1)) = if i = j then 1 else 0 := by
  have he : (∮ u in C(0, r), u ^ i / u ^ (j + 1)) =
      ∮ u in C(0, r), (u - 0) ^ ((i : ℤ) - ((j + 1 : ℕ) : ℤ)) := by
    apply circleIntegral.integral_congr hr.le
    intro u hu
    change u ^ i / u ^ (j + 1) = (u - 0) ^ ((i : ℤ) - ((j + 1 : ℕ) : ℤ))
    rw [sub_zero, zpow_sub₀ (sphere_ne_zero hr hu), zpow_natCast, zpow_natCast]
  unfold contour
  rw [he]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    have hn : (i : ℤ) - ((j + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hn]
    have hI : (∮ u in C(0, r), (u - 0) ^ (-1 : ℤ)) = 2 * Real.pi * I := by
      simpa only [zpow_neg_one] using
        (circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := r) (mem_ball_self hr))
    rw [hI]
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact inv_mul_cancel₀ hpi
  · rw [ite_eq_right hij]
    have hn : (i : ℤ) - ((j + 1 : ℕ) : ℤ) ≠ -1 := by omega
    rw [circleIntegral.integral_sub_zpow_of_ne hn, mul_zero]

end DetStructures.BO
