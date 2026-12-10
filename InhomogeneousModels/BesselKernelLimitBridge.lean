module

public import InhomogeneousModels.BesselKernelLimitMobius
public import InhomogeneousModels.BesselKernelLimitAlgebra

                                                                       
                                                                             
                                                                           
                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology NNReal
open Filter Set MeasureTheory Complex
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

theorem largeCircle_correlationContours (a : Rates) (q : ℝ)
    (hq : 2 * (a.upper + 1) < q) :
    CorrelationContours a (circleContour 1 q (by
      have hu := a.atSite_pos 0 |>.trans_le (a.le_upper 0); linarith))
      (circleContour 1 (q / 2) (by
        have hu := a.atSite_pos 0 |>.trans_le (a.le_upper 0); linarith)) ∅ ∅ := by
  have hu : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hq0 : 0 < q := by linarith
  have hhalf : q / 2 < q := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [circleContour_inside, Metric.mem_ball, dist_eq_norm]
    have ha : ‖(a.atSite k : ℂ) - 1‖ ≤ a.upper + 1 := by
      have he : (a.atSite k : ℂ) - 1 = ((a.atSite k - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_pos (a.atSite_pos k), abs_one]; linarith [a.le_upper k])
    linarith
  · rw [circleContour_inside, Metric.mem_ball]
    norm_num
    linarith
  · rw [circleContour_inside, Metric.mem_ball]
    norm_num
    linarith
  · intro z hz
    rw [circleContour_inside, Metric.mem_ball]
    simp only [Set.mem_union, circleContour_trace, circleContour_inside, Metric.mem_sphere, Metric.mem_ball] at hz
    rcases hz with hz | hz <;> linarith
  · intro β hβ; exact hβ.elim
  · intro α hα; exact hα.elim

private theorem scalar_jacobian (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 0 < N)
    {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0) (hd : v - z ≠ 0) :
    -((q / z ^ 2) * (q / v ^ 2) * ((v / z) ^ N) / ((1 - q / z) - (1 - q / v))) =
      (v ^ (N - 1) / z ^ (N + 1)) / (v - z) * q := by
  cases N with
  | zero => omega
  | succ n =>
    have hdiff : (1 - q / z) - (1 - q / v) ≠ 0 := by
      intro he
      have hh : q * (v - z) = 0 := by
        field_simp at he
        linear_combination -he
      exact (mul_ne_zero hq hd) hh
    have hdet : -(q * v) + q * z ≠ 0 := by
      intro he
      apply mul_ne_zero hq hd
      linear_combination -he
    simp only [Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
    linear_combination mul_inv_cancel₀ hdet

/-- The exact exponential time factor after the Möbius substitution at t=ζ/N. -/
theorem birth_ratio_rescaled (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0) :
    birthSymbol (ζ / N) (1 - (N : ℂ) / ((ζ : ℂ) * z)) /
      birthSymbol (ζ / N) (1 - (N : ℂ) / ((ζ : ℂ) * v)) =
      Complex.exp (z⁻¹ - v⁻¹) := by
  simp only [birthSymbol, ← Complex.exp_sub]
  congr 1
  have hζ' : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp
  ring

/-- The exact large-power ratio after the Möbius substitution. -/
theorem power_ratio_rescaled (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0)
    (hbv : 1 - (ζ : ℂ) * v / N ≠ 0) :
    ((1 - (N : ℂ) / ((ζ : ℂ) * z)) ^ N /
      (1 - (N : ℂ) / ((ζ : ℂ) * v)) ^ N) =
      (v / z) ^ N * binomialRatio ζ N (z, v) := by
  have hζ' : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hu : 1 - (N : ℂ) / ((ζ : ℂ) * v) ≠ 0 := by
    intro he
    apply hbv
    field_simp at he ⊢
    linear_combination -he
  have hvn : (ζ : ℂ) * v - N ≠ 0 := by
    intro he
    apply hbv
    field_simp
    linear_combination -he
  have hnv : -((ζ : ℂ) * v) + N ≠ 0 := by
    intro he
    apply hvn
    linear_combination -he
  have hquot : (1 - (N : ℂ) / ((ζ : ℂ) * z)) /
      (1 - (N : ℂ) / ((ζ : ℂ) * v)) =
      (v / z) * ((1 - (ζ : ℂ) * z / N) / (1 - (ζ : ℂ) * v / N)) := by
    field_simp
    linear_combination -((ζ : ℂ) * z - N) * (mul_inv_cancel₀ hnv)
  rw [← div_pow, hquot, mul_pow]
  simp only [binomialRatio, binomialProduct, div_pow]

/-- The original equal-time density, in the Section 14 transposed position
order: x is the denominator/rate-prefactor position. -/
def originalDensity (a : Rates) (t : ℝ) (N X Y : ℕ) (wu : ℂ × ℂ) : ℂ :=
  (p a Y wu.2 * birthSymbol t wu.1) / (p a (X + 1) wu.1 * birthSymbol t wu.2) *
    (wu.1 ^ N / wu.2 ^ N) / (wu.1 - wu.2)

theorem doubleContourIntegral_const_mul (C I : Contour) (c : ℂ) (F : ℂ × ℂ → ℂ) :
    doubleContourIntegral C I (fun zv => c * F zv) = c * doubleContourIntegral C I F := by
  unfold doubleContourIntegral
  simp_rw [I.integral_const_mul]
  exact C.integral_const_mul c _

theorem doubleContourIntegral_congr (C I : Contour) {F G : ℂ × ℂ → ℂ}
    (h : EqOn F G (C.trace ×ˢ I.trace)) : doubleContourIntegral C I F = doubleContourIntegral C I G := by
  apply C.integral_congr
  intro z hz
  apply I.integral_congr
  intro v hv
  exact h ⟨hz, hv⟩

/-- Pointwise Jacobian, time, and power calculation in the rescaled density.
The negative kernel sign is cancelled by the transformed Cauchy denominator. -/
theorem mobius_originalDensity (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : 0 < N)
    (x y : ℤ) (hb : 2 * (2 * (|ζ| * 3)) ≤ (N : ℝ))
    {zv : ℂ × ℂ} (hzv : zv ∈ kernelTrace) :
    (-(a.atSite (shiftedSite N x) : ℂ)⁻¹) *
      (((N : ℂ) / (ζ : ℂ)) / zv.1 ^ 2) * (((N : ℂ) / (ζ : ℂ)) / zv.2 ^ 2) *
      originalDensity a (ζ / N) N (shiftedSite N x) (shiftedSite N y)
        (1 - ((N : ℂ) / (ζ : ℂ)) / zv.1, 1 - ((N : ℂ) / (ζ : ℂ)) / zv.2) =
      rawRescaledDensity a ζ N x y zv := by
  obtain ⟨hz, hv, hd⟩ := kernelTrace_ne_zero hzv
  have hv2 : ‖zv.2‖ ≤ (2 : ℝ) := (kernelTrace_norms hzv).2.le
  have hBP := binomialProduct_ne_zero ζ hN (by norm_num) hb hv2
  have hbv : 1 - (ζ : ℂ) * zv.2 / N ≠ 0 := by
    intro he
    apply hBP
    simp only [binomialProduct, he, zero_pow hN.ne']
  have hq : (N : ℂ) / (ζ : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hζ)
  have hE := birth_ratio_rescaled ζ hζ hN.ne' hz hv
  have hPow := power_ratio_rescaled ζ hζ hN.ne' hz hv hbv
  simp only [div_mul_eq_div_div] at hE hPow
  have hr (P Q E F : ℂ) : (P * E) / (Q * F) = (P / Q) * (E / F) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hJ := scalar_jacobian ((N : ℂ) / (ζ : ℂ)) hq hN hz hv hd
  unfold originalDensity
  rw [hr, hE, hPow]
  unfold rawRescaledDensity
  simp only [div_mul_eq_div_div]
  linear_combination hJ * ((a.atSite (shiftedSite N x) : ℂ)⁻¹ *
    (p a (shiftedSite N y) (1 - ((N : ℂ) / (ζ : ℂ)) / zv.2) /
      p a (shiftedSite N x + 1) (1 - ((N : ℂ) / (ζ : ℂ)) / zv.1)) *
    Complex.exp (zv.1⁻¹ - zv.2⁻¹) * binomialRatio ζ N zv)

/-- Physical time ζ/N as a nonnegative real, without a changed time domain. -/
def shortTime (ζ : ℝ) (hζ : 0 ≤ ζ) (N : ℕ) : ℝ≥0 :=
  ⟨ζ / N, div_nonneg hζ (Nat.cast_nonneg N)⟩

/-- Exact canonical-circle version of the Section 14 rescaled formula.
The argument order is explicitly transposed relative to equation (13). -/
theorem rowKernel_circles_eq_raw (a : Rates) (ζ : ℝ) (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N)
    (x y : ℤ) (hb : 2 * (2 * (|ζ| * 3)) ≤ (N : ℝ)) :
    rowKernel a
      (circleContour 1 ((N : ℝ) / ζ) (div_pos (by exact_mod_cast hN) hζ))
      (circleContour 1 (((N : ℝ) / ζ) / 2) (by positivity)) continuousSymbol N
      (shortTime ζ hζ.le N, shiftedSite N y) (shortTime ζ hζ.le N, shiftedSite N x) =
      doubleContourIntegral zContour vContour (rawRescaledDensity a ζ N x y) := by
  let q : ℝ := (N : ℝ) / ζ
  have hq : 0 < q := div_pos (by exact_mod_cast hN) hζ
  have hk : rowKernel a (circleContour 1 q hq) (circleContour 1 (q / 2) (by positivity))
      continuousSymbol N (shortTime ζ hζ.le N, shiftedSite N y) (shortTime ζ hζ.le N, shiftedSite N x) =
      (-(a.atSite (shiftedSite N x) : ℂ)⁻¹) *
        doubleContourIntegral (circleContour 1 q hq) (circleContour 1 (q / 2) (by positivity))
          (originalDensity a (ζ / N) N (shiftedSite N x) (shiftedSite N y)) := by
    simp only [rowKernel, continuousSymbol, lt_self_iff_false, ite_false, neg_zero, NNReal.coe_zero,
      sub_zero, zero_sub, shortTime, originalDensity, doubleContourIntegral, neg_mul]
    rfl
  rw [hk, doubleContourIntegral_mobius q hq, ← doubleContourIntegral_const_mul]
  apply doubleContourIntegral_congr zContour vContour
  intro zv hzv
  have hzv' : zv ∈ kernelTrace := by
    simpa only [zContour, vContour, circleContour_trace, kernelTrace] using hzv
  have hh := mobius_originalDensity a ζ hζ.ne' hN x y hb hzv'
  simpa only [q, Complex.ofReal_div, Complex.ofReal_natCast, mul_assoc] using hh

/-- The raw rescaled formula for every admissible Figure 4 contour pair,
using exact contour deformation followed by both Möbius substitutions. -/
theorem rowKernel_eq_raw {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N) (x y : ℤ)
    (hq : 2 * (a.upper + 1) < (N : ℝ) / ζ)
    (hb : 2 * (2 * (|ζ| * 3)) ≤ (N : ℝ)) :
    rowKernel a C I continuousSymbol N
      (shortTime ζ hζ.le N, shiftedSite N y) (shortTime ζ hζ.le N, shiftedSite N x) =
      doubleContourIntegral zContour vContour (rawRescaledDensity a ζ N x y) := by
  have hc := largeCircle_correlationContours a ((N : ℝ) / ζ) hq
  rw [rowKernel_continuous_contour_eq hCI hc N]
  exact rowKernel_circles_eq_raw a ζ hζ hN x y hb

                                                                          
                                                              
def gaugedRowKernel (a : Rates) (C I : Contour) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (N : ℕ) (x y : ℤ) : ℂ :=
  (conjugatingWeight a ζ N x / conjugatingWeight a ζ N y) *
    rowKernel a C I continuousSymbol N
      (shortTime ζ hζ N, shiftedSite N y) (shortTime ζ hζ N, shiftedSite N x)

/-- Exact equality between the original kernel after conjugation and the
concrete rescaled double integral, for all sufficiently large N. -/
theorem gaugedRowKernel_eq_rescaledIntegral {a : Rates} {C I : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (ζ : ℝ) (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N)
    (x y : ℤ) (hx : 0 ≤ (N : ℤ) + x) (hy : 0 ≤ (N : ℤ) + y)
    (hq : 2 * (a.upper + 1) < (N : ℝ) / ζ)
    (ha : 2 * (2 * coefficientBound a ζ) ≤ (N : ℝ))
    (hb : 2 * (2 * (|ζ| * 3)) ≤ (N : ℝ)) :
    gaugedRowKernel a C I ζ hζ.le N x y = rescaledIntegral a ζ N x y := by
  unfold gaugedRowKernel
  rw [rowKernel_eq_raw hCI ζ hζ hN x y hq hb, ← doubleContourIntegral_const_mul]
  apply doubleContourIntegral_congr zContour vContour
  intro zv hzv
  exact gauged_rawRescaledDensity_eq a ζ hζ.ne' hN x y hx hy ha
    (by simpa only [zContour, vContour, circleContour_trace, kernelTrace] using hzv)

/-- The Section 14 kernel limit for every fixed pair of integer centered
positions and every Figure 4 contour pair. Every contour substitution and
large-N support condition is proved, with no conditional analytic bridge. -/
theorem gaugedRowKernel_tendsto {a : Rates} {C I : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (x y : ℤ) :
    Tendsto (fun N => gaugedRowKernel a C I ζ hζ.le N x y)
      atTop (𝓝 (limitingIntegral ζ ā x y)) := by
  apply (rescaledIntegral_tendsto a ζ ā hmean x y).congr'
  have hq : Tendsto (fun N : ℕ => (N : ℝ) / ζ) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hζ
  have hi : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hi.eventually_ge_atTop (-x), hi.eventually_ge_atTop (-y),
    hq.eventually_gt_atTop (2 * (a.upper + 1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (2 * coefficientBound a ζ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (2 * (|ζ| * 3)))] with N hN hx hy hq ha hb
  exact (gaugedRowKernel_eq_rescaledIntegral hCI ζ hζ hN x y (by omega) (by omega) hq ha hb).symm

end BesselKernelLimit
end InhomogeneousModels
