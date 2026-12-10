module

public import InhomogeneousModels.BridgeRHPCauchyTriangular

/-! Uniform geometric error on contours fixed away from the two jump
circles. The estimates apply to the actual normalized Cauchy solution. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {r R : ℝ}

/-- If both conjugated jumps are exponentially small, the actual normalized
analytic solution is exponentially close to its value at infinity,
uniformly on every set with the given positive distance margins. -/
theorem eventually_eval_sub_norm_le_exp
    (hr : 0 < r) (h : r < R)
    {F : ℕ → Sections A r R} (d : ∀ n, AlternatingJumps (F n))
    {q BInner BOuter seedBound : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hInner : ∀ n, ‖(d n).wInner‖ ≤ BInner * q^n)
    (hOuter : ∀ n, ‖(d n).wOuter‖ ≤ BOuter * q^n)
    (hseed : ∀ n, ‖(d n).seed‖ ≤ seedBound)
    {δr δR : ℝ} (hdr : 0 < δr) (hdR : 0 < δR) :
    ∀ᶠ n in atTop, ∀ z : ℂ,
      (∀ s ∈ Circle r, δr ≤ ‖s-z‖) →
      (∀ s ∈ Circle R, δR ≤ ‖s-z‖) →
      ‖(F n).eval z - (F n).atInfinity‖ ≤
        (2 * seedBound * ((r/δr) * BInner + (R/δR) * BOuter)) * q^n := by
  let B := max ((R / (R-r)) * BOuter) ((r / (R-r)) * BInner)
  have hBa : ∀ n, crossSystemBound (d n).wInner (d n).wOuter ≤ B * q^n := by
    intro n

    dsimp only [B]
    rw [crossSystemBound, max_mul_of_nonneg _ _ (pow_nonneg hq0 n)]
    apply max_le_max
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hOuter n) (div_nonneg (hr.trans h).le (sub_nonneg.mpr h.le))
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hInner n) (div_nonneg hr.le (sub_nonneg.mpr h.le))
  have hlim : Tendsto (fun n : ℕ => B * q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B
  have hsmall : ∀ᶠ n in atTop, B * q^n < 1/2 :=
    (tendsto_order.1 hlim).2 (1/2) (by norm_num)
  have hseedPos : 0 ≤ seedBound := (norm_nonneg _).trans (hseed 0)
  filter_upwards [hsmall] with n hn z hir hoR
  have hi : 0 ≤ r / δr := div_nonneg hr.le hdr.le
  have ho : 0 ≤ R / δR := div_nonneg (hr.trans h).le hdR.le
  calc
    _ ≤ 2 * ‖(d n).seed‖ * ((r/δr) * ‖(d n).wInner‖ +
        (R/δR) * ‖(d n).wOuter‖) :=
      (d n).eval_sub_norm_le_of_distances hr h ((hBa n).trans hn.le) hdr hdR hir hoR
    _ ≤ 2 * seedBound * ((r/δr) * (BInner*q^n) + (R/δR) * (BOuter*q^n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hseed n) (by norm_num))
        (add_le_add (mul_le_mul_of_nonneg_left (hInner n) hi)
          (mul_le_mul_of_nonneg_left (hOuter n) ho))
        (add_nonneg (mul_nonneg hi (norm_nonneg _)) (mul_nonneg ho (norm_nonneg _)))
        (mul_nonneg (by norm_num) hseedPos)
    _ = _ := by ring

/-- Uniform exponential bound on two fixed evaluation circles, parameterized
independently of the jump circles. -/
theorem eventually_eval_sub_norm_le_on_two_circles
    (hr : 0 < r) (h : r < R)
    {F : ℕ → Sections A r R} (d : ∀ n, AlternatingJumps (F n))
    {q BInner BOuter seedBound : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hInner : ∀ n, ‖(d n).wInner‖ ≤ BInner * q^n)
    (hOuter : ∀ n, ‖(d n).wOuter‖ ≤ BOuter * q^n)
    (hseed : ∀ n, ‖(d n).seed‖ ≤ seedBound)
    {ρ σ : ℝ} (hρr : ρ ≠ r) (hρR : ρ ≠ R) (hσr : σ ≠ r) (hσR : σ ≠ R) :
    ∀ᶠ n in atTop, ∀ z ∈ Circle ρ ∪ Circle σ,
      ‖(F n).eval z - (F n).atInfinity‖ ≤
        (2 * seedBound * ((r / min |r-ρ| |r-σ|) * BInner +
          (R / min |R-ρ| |R-σ|) * BOuter)) * q^n := by
  have hδr : 0 < min |r-ρ| |r-σ| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hρr.symm)) (abs_pos.mpr (sub_ne_zero.mpr hσr.symm))
  have hδR : 0 < min |R-ρ| |R-σ| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hρR.symm)) (abs_pos.mpr (sub_ne_zero.mpr hσR.symm))
  have he := eventually_eval_sub_norm_le_exp hr h d hq0 hq1 hInner hOuter hseed hδr hδR
  filter_upwards [he] with n hn z hz
  apply hn z
  · intro s hs
    apply le_trans ?_ (norm_radius_gap_le hs z)
    rcases hz with hzρ | hzσ
    · have hzNorm : ‖z‖ = ρ := by simpa using hzρ
      rw [hzNorm]
      exact min_le_left _ _
    · have hzNorm : ‖z‖ = σ := by simpa using hzσ
      rw [hzNorm]
      exact min_le_right _ _
  · intro s hs
    apply le_trans ?_ (norm_radius_gap_le hs z)
    rcases hz with hzρ | hzσ
    · have hzNorm : ‖z‖ = ρ := by simpa using hzρ
      rw [hzNorm]
      exact min_le_left _ _
    · have hzNorm : ‖z‖ = σ := by simpa using hzσ
      rw [hzNorm]
      exact min_le_right _ _

end InhomogeneousModels.BridgeRHP.Cauchy
