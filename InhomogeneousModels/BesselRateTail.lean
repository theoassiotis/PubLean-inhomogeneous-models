module

public import InhomogeneousModels.BesselRateLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Uniform control of the finite-offset factors adjacent to (147), needed
for the second factor of (146). The estimate is independent of the starting
site, so it covers both positive and negative fixed offsets around N. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselRateLimit

/-- A fixed number of normalized factors, starting at an arbitrary site M. -/
def shortProduct (a : Rates) (ζ : ℝ) (N M l : ℕ) (v : ℂ) : ℂ :=
  ∏ j ∈ Finset.range l, (1 + v * ((ζ * (a.atSite (M + j) - 1) : ℝ) : ℂ) / N)

/-- The finite-offset factors approach 1 uniformly, with a bound independent
of their starting site. No Cesàro or pointwise limit hypothesis is needed. -/
theorem shortProduct_error (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N) (M l : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    ‖shortProduct a ζ N M l v - 1‖ ≤
      Real.exp ((l : ℝ) * (ρ * coefficientBound a ζ) / N) - 1 := by
  apply (Finset.norm_prod_one_add_sub_one_le (Finset.range l)
    (fun j => v * ((ζ * (a.atSite (M + j) - 1) : ℝ) : ℂ) / (N : ℂ))).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ _j ∈ Finset.range l, ρ * coefficientBound a ζ / N := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hv (coefficient_le a ζ _) (abs_nonneg _) hρ) (by positivity)
    _ = _ := by simp; ring

/-- Uniform convergence of every fixed finite-offset block, with completely
arbitrary N-dependent starting sites. This supplies all short products in (146). -/
theorem shortProduct_tendstoUniformlyOn (a : Rates) (ζ : ℝ) (start : ℕ → ℕ) (l : ℕ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N v => shortProduct a ζ N (start N) l v)
      (fun _ : ℂ => (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    ((l : ℝ) * (ρ * coefficientBound a ζ))
  have h₂ : Tendsto (fun N : ℕ => Real.exp ((l : ℝ) * (ρ * coefficientBound a ζ) / N) - 1)
      atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h₁).sub_const 1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, h₂.eventually_lt_const hε] with N hN hbound
  intro v hv
  rw [dist_comm, dist_eq_norm]
  exact (shortProduct_error a ζ hN (start N) l
    hρ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)).trans_lt hbound

/-- The exact leading factor for each finite-offset block in (146). -/
theorem rescaled_shortProduct (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (M l : ℕ) {v : ℂ} (hv : v ≠ 0) :
    (∏ j ∈ Finset.range l,
      (1 - (1 - (N : ℂ) / ((ζ : ℂ) * v)) / (a.atSite (M + j) : ℂ))) =
      (((N : ℂ) / ((ζ : ℂ) * v)) ^ l /
        (∏ j ∈ Finset.range l, (a.atSite (M + j) : ℂ))) * shortProduct a ζ N M l v := by
  unfold shortProduct
  simp_rw [rescaled_factor a ζ hζ hN hv]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [div_mul_eq_div_mul_one_div, one_div, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_inv_distrib]
  ring

/-- Division is uniformly stable for factors quantitatively close to 1. -/
theorem norm_div_sub_one_le {A B : ℂ} (hB : ‖B - 1‖ ≤ 1 / 2) :
    ‖A / B - 1‖ ≤ 2 * (‖A - 1‖ + ‖B - 1‖) := by
  have hnorm : (1 : ℝ) / 2 ≤ ‖B‖ := by
    have h := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hBpos : 0 < ‖B‖ := by linarith
  have hBne : B ≠ 0 := norm_pos_iff.mp hBpos
  rw [div_sub_one hBne, norm_div]
  apply (div_le_iff₀ hBpos).mpr
  calc
    ‖A - B‖ ≤ ‖A - 1‖ + ‖B - 1‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle A (1 : ℂ) B
    _ ≤ 2 * (‖A - 1‖ + ‖B - 1‖) * ‖B‖ := by
      nlinarith [norm_nonneg (A - 1), norm_nonneg (B - 1)]

/-- Every ratio of fixed finite-offset normalized products tends uniformly
to 1, even with unrelated N-dependent starting sites. This is the asymptotic
normalization asserted for the second factor of (146). -/
theorem shortRatio_tendstoUniformlyOn (a : Rates) (ζ : ℝ) (start₁ start₂ : ℕ → ℕ)
    (l₁ l₂ : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N v => shortProduct a ζ N (start₁ N) l₁ v /
      shortProduct a ζ N (start₂ N) l₂ v) (fun _ : ℂ => (1 : ℂ))
      atTop (Metric.closedBall (0 : ℂ) ρ) := by
  let E (l N : ℕ) : ℝ := Real.exp ((l : ℝ) * (ρ * coefficientBound a ζ) / N) - 1
  have hE (l : ℕ) : Tendsto (E l) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      ((l : ℝ) * (ρ * coefficientBound a ζ))
    simpa [E] using (Real.continuous_exp.tendsto 0 |>.comp h).sub_const 1
  have htotal : Tendsto (fun N => 2 * (E l₁ N + E l₂ N)) atTop (𝓝 0) := by
    simpa using ((hE l₁).add (hE l₂)).const_mul 2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, (hE l₂).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    htotal.eventually_lt_const hε] with N hN hhalf hbound
  intro v hv
  have hv' : ‖v‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have h₁ := shortProduct_error a ζ hN (start₁ N) l₁ hρ hv'
  have h₂ := shortProduct_error a ζ hN (start₂ N) l₂ hρ hv'
  rw [dist_comm, dist_eq_norm]
  exact ((norm_div_sub_one_le (h₂.trans hhalf.le)).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))).trans_lt hbound

private def twoRates : Rates where
  atSite := fun _ => 2
  boundedBelow := ⟨2, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  boundedAbove := ⟨2, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  lowerPositive := by norm_num [Set.range_const]

private theorem twoRates_mean : Tendsto (rateMean twoRates) atTop (𝓝 2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [rateMean, twoRates, hN']

/-- The other large-power factor adjacent to (147), uniformly on compact
contours: `(1 - ζ v/N)^N → exp(-ζ v)`. -/
theorem binomial_tendstoUniformlyOn (ζ : ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N : ℕ => fun v : ℂ => (1 - (ζ : ℂ) * v / N) ^ N)
      (fun v : ℂ => Complex.exp (-(ζ : ℂ) * v)) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have h := normalizedProduct_tendstoUniformlyOn twoRates (-ζ) 2 twoRates_mean ρ hρ
  have he : normalizedProduct twoRates (-ζ) =
      (fun N : ℕ => fun v : ℂ => (1 - (ζ : ℂ) * v / N) ^ N) := by
    funext N v
    simp only [normalizedProduct, twoRates]
    rw [Finset.prod_const, Finset.card_range]
    congr 1
    push_cast
    ring
  rw [he] at h
  convert h using 1
  funext v
  congr 1
  push_cast
  ring

end BesselRateLimit
end InhomogeneousModels
