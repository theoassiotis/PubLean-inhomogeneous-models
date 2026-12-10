module

public import InhomogeneousModels.ScalarToeplitz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! Quantitative finite-product input to Theorem 2.20, arXiv:2310.18055v2,
Section 14, equation (147). We use the literal displayed factors
`1 + v * ζ * (a_k - 1) / N`. The nearby prose's auxiliary-array formula
is not used: the displayed (147) fixes the normalization unambiguously.
Only the paper's bounded rate field and existence of its Cesàro mean are
assumed. The logarithm is used only where every factor lies within 1/2 of 1.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselRateLimit

/-- The Cesàro average in Theorem 2.20. Its value at zero is immaterial. -/
def rateMean (a : Rates) (N : ℕ) : ℝ := (∑ k ∈ Finset.range N, a.atSite k) / N

/-- Averaging preserves the uniform lower and upper rate bounds. -/
theorem rateMean_bounds (a : Rates) {N : ℕ} (hN : 0 < N) :
    a.lower ≤ rateMean a N ∧ rateMean a N ≤ a.upper := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · apply (le_div_iff₀ hN').mpr
    have h := Finset.sum_le_sum (s := Finset.range N) (fun k _ => a.lower_le k)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using h
  · apply (div_le_iff₀ hN').mpr
    have h := Finset.sum_le_sum (s := Finset.range N) (fun k _ => a.le_upper k)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using h

/-- The existing Cesàro average is positive and inherits the rate bounds. -/
theorem rateMean_limit_bounds (a : Rates) {ā : ℝ}
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) : a.lower ≤ ā ∧ ā ≤ a.upper := by
  have he : ∀ᶠ N : ℕ in atTop, a.lower ≤ rateMean a N ∧ rateMean a N ≤ a.upper :=
    (eventually_gt_atTop 0).mono (fun N hN => rateMean_bounds a hN)
  exact ⟨ge_of_tendsto hmean (he.mono (fun _ h => h.1)),
    le_of_tendsto hmean (he.mono (fun _ h => h.2))⟩

theorem rateMean_limit_pos (a : Rates) {ā : ℝ}
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) : 0 < ā :=
  a.lowerPositive.trans_le (rateMean_limit_bounds a hmean).1

/-- The normalized finite product in (147). -/
def normalizedProduct (a : Rates) (ζ : ℝ) (N : ℕ) (v : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, (1 + v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N)

/-- Principal logs are a proof device for the normalized finite product. -/
def normalizedLog (a : Rates) (ζ : ℝ) (N : ℕ) (v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, Complex.log (1 + v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N)

/-- A common bound for the numerator of every small factor. -/
def coefficientBound (a : Rates) (ζ : ℝ) : ℝ := |ζ| * (a.upper + 1)

theorem coefficientBound_nonneg (a : Rates) (ζ : ℝ) : 0 ≤ coefficientBound a ζ := by
  have hu : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  exact mul_nonneg (abs_nonneg _) (by positivity)

theorem coefficient_le (a : Rates) (ζ : ℝ) (k : ℕ) :
    |ζ * (a.atSite k - 1)| ≤ coefficientBound a ζ := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg ζ)
  calc
    |a.atSite k - 1| ≤ |a.atSite k| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ a.upper + 1 := by rw [abs_of_pos (a.atSite_pos k), abs_one]; linarith [a.le_upper k]

private theorem norm_small_factor (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {v : ℂ} (hv : ‖v‖ ≤ ρ) (k : ℕ) :
    ‖v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / (N : ℂ)‖ ≤ ρ * coefficientBound a ζ / N := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hv (coefficient_le a ζ k) (abs_nonneg _) hρ) (by positivity)

private theorem norm_log_remainder {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hz' : ‖z‖ < 1 := by linarith
  apply (Complex.norm_log_one_add_sub_self_le hz').trans
  have hinv : (1 - ‖z‖)⁻¹ ≤ (2 : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).mpr
    linarith
  nlinarith [sq_nonneg ‖z‖, mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z‖)]

/-- The sum of the linear terms records precisely the Cesàro mean. -/
theorem sum_small_factors (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N) (v : ℂ) :
    (∑ k ∈ Finset.range N, v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / (N : ℂ)) =
      v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hreal : (∑ k ∈ Finset.range N, ζ * (a.atSite k - 1)) / (N : ℝ) =
      ζ * (rateMean a N - 1) := by
    simp only [rateMean, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  congr 1
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast] using
    congrArg (fun r : ℝ => (r : ℂ)) hreal

/-- Uniform O(1/N) control of the logarithmic remainder on a bounded disk.
This is the square-summability estimate underlying (147). -/
theorem normalizedLog_error (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    ‖normalizedLog a ζ N v - v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ)‖ ≤
      (ρ * coefficientBound a ζ) ^ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac (k : ℕ) : ‖v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / (N : ℂ)‖ ≤
      ρ * coefficientBound a ζ / N := norm_small_factor a ζ hN hρ hv k
  have hhalf : ρ * coefficientBound a ζ / N ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hN').mpr
    linarith
  rw [← sum_small_factors a ζ hN v, normalizedLog, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        ‖Complex.log (1 + v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N) -
          v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (ρ * coefficientBound a ζ / N) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact (norm_log_remainder ((hfac k).trans hhalf)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hfac k) _)
    _ = (ρ * coefficientBound a ζ) ^ 2 / N := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

/-- For large N, exponentiating the sum of principal logs gives exactly
(147)'s finite product. The factor nonvanishing is checked quantitatively. -/
theorem exp_normalizedLog (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    Complex.exp (normalizedLog a ζ N v) = normalizedProduct a ζ N v := by
  rw [normalizedLog, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  apply Complex.exp_log
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnorm := norm_small_factor a ζ hN hρ hv k
  have hhalf : ρ * coefficientBound a ζ / N ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hN').mpr
    linarith
  intro he
  have hval : v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N = -1 := by linear_combination he
  rw [hval] at hnorm
  norm_num at hnorm
  linarith

/-- A quantitative error using only the Cesàro discrepancy and the uniform
O(1/N) remainder. It vanishes under exactly the paper's mean hypothesis. -/
def errorBound (a : Rates) (ζ ā ρ : ℝ) (N : ℕ) : ℝ :=
  (ρ * coefficientBound a ζ) ^ 2 / N + ρ * |ζ| * |rateMean a N - ā|

theorem normalizedLog_error_mean (a : Rates) (ζ ā : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    ‖normalizedLog a ζ N v - v * ((ζ * (ā - 1) : ℝ) : ℂ)‖ ≤ errorBound a ζ ā ρ N := by
  have hd : v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ) - v * ((ζ * (ā - 1) : ℝ) : ℂ) =
      v * ((ζ * (rateMean a N - ā) : ℝ) : ℂ) := by push_cast; ring
  have hl : ‖v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ) - v * ((ζ * (ā - 1) : ℝ) : ℂ)‖ ≤
      ρ * |ζ| * |rateMean a N - ā| := by
    rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (abs_nonneg ζ)) (abs_nonneg _)
  calc
    _ ≤ ‖normalizedLog a ζ N v - v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ)‖ +
        ‖v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ) - v * ((ζ * (ā - 1) : ℝ) : ℂ)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (normalizedLog a ζ N v)
        (v * ((ζ * (rateMean a N - 1) : ℝ) : ℂ)) (v * ((ζ * (ā - 1) : ℝ) : ℂ))
    _ ≤ _ := add_le_add (normalizedLog_error a ζ hN hρ hsmall hv) hl

theorem errorBound_tendsto (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (ρ : ℝ) :
    Tendsto (errorBound a ζ ā ρ) atTop (𝓝 0) := by
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    ((ρ * coefficientBound a ζ) ^ 2)
  have h₂ : Tendsto (fun N => |rateMean a N - ā|) atTop (𝓝 0) := by
    simpa using (hmean.sub_const ā).abs
  change Tendsto (fun N : ℕ => (ρ * coefficientBound a ζ) ^ 2 / N +
    ρ * |ζ| * |rateMean a N - ā|) atTop (𝓝 0)
  convert h₁.add (h₂.const_mul (ρ * |ζ|)) using 1; simp

/-- A uniform bound for the exact finite-product approximation to (147). -/
theorem normalizedProduct_error (a : Rates) (ζ ā : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    (herr : errorBound a ζ ā ρ N < 1) {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    ‖normalizedProduct a ζ N v - Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ))‖ ≤
      (2 * Real.exp (ρ * |ζ * (ā - 1)|)) * errorBound a ζ ā ρ N := by
  have he := normalizedLog_error_mean a ζ ā hN hρ hsmall hv
  have hnorm : ‖v * ((ζ * (ā - 1) : ℝ) : ℂ)‖ ≤ ρ * |ζ * (ā - 1)| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hExp : ‖Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ))‖ ≤ Real.exp (ρ * |ζ * (ā - 1)|) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hnorm)
  rw [← exp_normalizedLog a ζ hN hρ hsmall hv]
  calc
    _ ≤ (1 + (1 : ℝ)) * ‖Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ))‖ *
        ‖normalizedLog a ζ N v - v * ((ζ * (ā - 1) : ℝ) : ℂ)‖ :=
      Complex.locally_lipschitz_exp (by norm_num) le_rfl _ _ (he.trans_lt herr)
    _ ≤ (2 * Real.exp (ρ * |ζ * (ā - 1)|)) * errorBound a ζ ā ρ N := by
      norm_num only [one_add_one_eq_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hExp (by norm_num)) he
        (norm_nonneg _) (by positivity)

/-- Equation (147), uniformly on every bounded disk, from bounded rates and
existence of their Cesàro average. No rate of convergence of that average
and no convergence of individual rates are assumed. -/
theorem normalizedProduct_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (normalizedProduct a ζ)
      (fun v : ℂ => Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ)))
      atTop (Metric.closedBall (0 : ℂ) ρ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have herr := errorBound_tendsto a ζ ā hmean ρ
  have hscaled : Tendsto (fun N => (2 * Real.exp (ρ * |ζ * (ā - 1)|)) * errorBound a ζ ā ρ N)
      atTop (𝓝 0) := by simpa using herr.const_mul (2 * Real.exp (ρ * |ζ * (ā - 1)|))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (ρ * coefficientBound a ζ)),
    herr.eventually_lt_const (by norm_num : (0 : ℝ) < 1), hscaled.eventually_lt_const hε] with N hN hsmall herror hbound
  intro v hv
  rw [dist_comm, dist_eq_norm]
  exact (normalizedProduct_error a ζ ā hN hρ hsmall herror
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)).trans_lt hbound

/-- The bounded-set version used for fixed integration contours. -/
theorem normalizedProduct_tendstoUniformlyOn_of_isBounded (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (normalizedProduct a ζ)
      (fun v : ℂ => Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ))) atTop K := by
  obtain ⟨ρ, hρ, hKρ⟩ := hK.subset_closedBall_lt 0 (0 : ℂ)
  exact (normalizedProduct_tendstoUniformlyOn a ζ ā hmean ρ hρ.le).mono hKρ

/-- In particular, (147) holds uniformly on every compact set in ℂ. -/
theorem equation147 (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (normalizedProduct a ζ)
      (fun v : ℂ => Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ))) atTop K :=
  normalizedProduct_tendstoUniformlyOn_of_isBounded a ζ ā hmean hK.isBounded

/-- The exact scalar rearrangement preceding (147), with every denominator
condition explicit. No asymptotic equivalence is used for this identity. -/
theorem rescaled_factor (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {v : ℂ} (hv : v ≠ 0) (k : ℕ) :
    1 - (1 - (N : ℂ) / ((ζ : ℂ) * v)) / (a.atSite k : ℂ) =
      ((N : ℂ) / ((ζ : ℂ) * v * (a.atSite k : ℂ))) *
        (1 + v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N) := by
  have ha : (a.atSite k : ℂ) ≠ 0 := by exact_mod_cast (a.atSite_pos k).ne'
  have hζ' : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp
  ring

/-- Exact separation of the characteristic polynomial into its elementary
power/rate prefactor and the normalized product controlled in (147). -/
theorem rescaled_p (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {v : ℂ} (hv : v ≠ 0) :
    p a N (1 - (N : ℂ) / ((ζ : ℂ) * v)) =
      (((N : ℂ) / ((ζ : ℂ) * v)) ^ N / (∏ k ∈ Finset.range N, (a.atSite k : ℂ))) *
        normalizedProduct a ζ N v := by
  unfold p normalizedProduct
  simp_rw [rescaled_factor a ζ hζ hN hv]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [div_mul_eq_div_mul_one_div, one_div, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_inv_distrib]
  ring

/-- Every normalized factor is nonzero on the whole bounded disk once N
satisfies the same explicit threshold; this holds for every rate index. -/
theorem normalizedFactor_ne_zero (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) (k : ℕ) :
    1 + v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N ≠ 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : ρ * coefficientBound a ζ / N ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hN').mpr
    linarith
  have hf := (norm_small_factor a ζ hN hρ hv k).trans hh
  intro he
  have he' : v * ((ζ * (a.atSite k - 1) : ℝ) : ℂ) / N = -1 := by linear_combination he
  rw [he'] at hf
  norm_num at hf

/-- No characteristic-polynomial pole crosses a fixed rescaled contour,
for any prefix length, including all fixed offsets N+y. -/
theorem rescaled_p_ne_zero (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0)
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) (hv0 : v ≠ 0) (x : ℕ) :
    p a x (1 - (N : ℂ) / ((ζ : ℂ) * v)) ≠ 0 := by
  unfold p
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [rescaled_factor a ζ hζ hN.ne' hv0]
  apply mul_ne_zero
  · apply div_ne_zero
    · exact_mod_cast hN.ne'
    · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hζ) hv0)
        (by exact_mod_cast (a.atSite_pos k).ne')
  · exact normalizedFactor_ne_zero a ζ hN hρ hsmall hv k

end BesselRateLimit
end InhomogeneousModels
