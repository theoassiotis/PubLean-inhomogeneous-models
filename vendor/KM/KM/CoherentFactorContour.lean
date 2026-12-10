module

public import KM.CoherentFactorKernelAlgebra
public import KM.LocalTaylorContour

/-! The literal support-enclosing contour (97) on the separated
parameter range. Compact Fubini is verified for the actual row measure.
The source Taylor cancellation only uses the quotient on a disk
where the multiplier is nonzero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Complex Filter
open scoped BigOperators
namespace KM.CoherentFactorKernel
open BoundedPaths TaylorKernelRemainder

theorem differentiable_tildeP (R : Rates) (z : Point) :
    Differentiable ℂ (tildeP R z.1 z.2) := by
  unfold tildeP polyValue
  simp_rw [eval₂_eq_eval_map]
  fun_prop

theorem differentiableOn_quotient (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point)
    {r : ℝ} (h : ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0) :
    DifferentiableOn ℂ (quotient R t p w) (Metric.closedBall 0 r) :=
  (differentiable_tildeP R w).differentiableOn.div
    (differentiable_multiplier t p).differentiableOn h

theorem localCoeff_eq_iteratedDeriv (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point)
    {r : ℝ} (hr : 0 < r) (h : ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0)
    (m : ℕ) :
    localCoeff R t p w m = iteratedDeriv m (quotient R t p w) 0 / (m.factorial : ℂ) :=
  LocalTaylorContour.remainder_zero_eq_iteratedDeriv (differentiableOn_quotient R t p w h) hr m

theorem exists_local_radius (t : ℝ) (p : ℝ[X]) (hp : p.eval 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0 := by
  have h0 : multiplier t p 0 ≠ 0 := by
    simpa only [multiplier_zero, Complex.ofReal_ne_zero] using hp
  have ho : IsOpen {u | multiplier t p u ≠ 0} :=
    isOpen_ne_fun (differentiable_multiplier t p).continuous continuous_const
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨r/2, half_pos hr, ?_⟩
  intro u hu
  exact hs (Metric.closedBall_subset_ball (by linarith : r/2 < r) hu)

/-- The coefficients in (94) and (95) require only the nonzero
constant term. Their small-circle meaning is independent of support. -/
theorem dualBasis_eq_local_contour (R : Rates) (t : ℝ) (p : ℝ[X]) (z : Point)
    {r : ℝ} (hr : 0 < r) (h : ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0)
    (m : ℕ) :
    dualBasis R t p z m = (-1 : ℂ)^m *
      SpectralCoefficients.coefficientContour m r (quotient R t p z) := by
  unfold dualBasis localCoeff
  rw [LocalTaylorContour.remainder_zero_eq_coefficientContour
    (differentiableOn_quotient R t p z h) hr]

private theorem rowMeasure_eq_active (E : Environment) (z : Point) :
    rowMeasure E.rates (BoundedSpectralMeasure.measure E) z.1 =
      BoundedSpectralMeasure.activeMeasure E z.1.isDual := by
  cases z.1 <;> rfl

private theorem active_goodRadius (E : Environment) (z : Point)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    GoodRadius (BoundedSpectralMeasure.activeMeasure E z.1.isDual) r := by
  cases z.1
  · exact hr
  · exact hr.dualSpectralMeasure

/-- Cauchy's formula on a separated disk for the actual double
integral. The spectral atom at zero is included by the derivative
remainder. -/
theorem contourKernel_eq_remainder (E : Environment) (t : ℝ) (p : ℝ[X])
    (z w : Point) {r : ℝ} (hr : SeparatedRadius (BoundedSpectralMeasure.measure E) t p r) :
    contourKernel E.rates (BoundedSpectralMeasure.measure E) t p r z w =
      -rowMoment E.rates (BoundedSpectralMeasure.measure E) z
        (fun x => x^z.1.second * multiplier t p x * remainder (quotient E.rates t p w) w.1.second x) +
      if w.1.height ≤ z.1.height then rowMoment E.rates (BoundedSpectralMeasure.measure E) z
        (fun x => x^(z.1.second-w.1.second) * tildeP E.rates w.1 w.2 x) else 0 := by
  let ν := BoundedSpectralMeasure.activeMeasure E z.1.isDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E z.1.isDual).1
  have hν := active_goodRadius E z hr.1
  let F (x : ℝ) (u : ℂ) :=
    barP E.rates z.1 z.2 (x : ℂ) *
      (tildeP E.rates w.1 w.2 u * ((x : ℂ)^z.1.second / u^w.1.second) *
        (multiplier t p (x : ℂ) / (((x : ℂ)-u) * multiplier t p u)))
  let num (q : ℝ × ℝ) :=
    deriv (circleMap 0 r) q.1 * barP E.rates z.1 z.2 (q.2 : ℂ) *
      tildeP E.rates w.1 w.2 (circleMap 0 r q.1) *
      (q.2 : ℂ)^z.1.second * multiplier t p (q.2 : ℂ)
  let den (q : ℝ × ℝ) :=
    (circleMap 0 r q.1)^w.1.second * (((q.2 : ℂ)-circleMap 0 r q.1) *
      multiplier t p (circleMap 0 r q.1))
  have hnum : Continuous num := by
    dsimp [num, barP, tildeP, polyValue, multiplier]
    simp_rw [deriv_circleMap, eval₂_eq_eval_map]
    fun_prop
  have hden : Continuous den := by
    dsimp [den, multiplier]
    simp_rw [eval₂_eq_eval_map]
    fun_prop
  have hF : (fun q : ℝ × ℝ => deriv (circleMap 0 r) q.1 • F q.2 (circleMap 0 r q.1)) =
      fun q => num q / den q := by
    funext q
    dsimp [F, num, den]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hden_ne (q : ℝ × ℝ) (hx : q.2 ∈ ν.support) : den q ≠ 0 := by
    have hc : ‖circleMap 0 r q.1‖ = r := by
      rw [norm_circleMap_zero, abs_of_pos hr.1.1]
    have hx' : ‖(q.2 : ℂ)‖ < r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hν.2 q.2 hx
    have huc : circleMap 0 r q.1 ∈ Metric.closedBall (0 : ℂ) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hc] using le_rfl (a := r)
    apply mul_ne_zero
    · apply pow_ne_zero
      apply norm_ne_zero_iff.mp
      simpa only [hc] using hr.1.1.ne'
    · apply mul_ne_zero _ (hr.2 _ huc)
      apply sub_ne_zero.mpr
      intro he
      rw [he, hc] at hx'
      exact lt_irrefl _ hx'
  have hswap := SameLevelKernel.circle_integral_swap
    (BoundedSpectralMeasure.isCompact_support_activeMeasure E z.1.isDual) F
    (by rw [hF]; exact (hnum.measurable.div hden.measurable).stronglyMeasurable)
    (by rw [hF]; exact hnum.continuousOn.div hden.continuousOn fun q hq => hden_ne q hq.2)
  have hq := differentiableOn_quotient E.rates t p w hr.2
  have hi : ∀ᵐ x ∂ν, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), F x u) =
      -(barP E.rates z.1 z.2 (x : ℂ) * ((x : ℂ)^z.1.second *
        multiplier t p (x : ℂ) * remainder (quotient E.rates t p w) w.1.second (x : ℂ))) := by
    filter_upwards [ν.support_mem_ae] with x hx
    have hx' : ‖(x : ℂ)‖ < r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hν.2 x hx
    let c := barP E.rates z.1 z.2 (x : ℂ) * (x : ℂ)^z.1.second * multiplier t p (x : ℂ)
    have he : F x = fun u => c *
        (quotient E.rates t p w u / (u^w.1.second * ((x : ℂ)-u))) := by
      funext u
      dsimp [F, c, quotient]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he, circleIntegral.integral_const_mul]
    calc
      _ = c * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ u in C(0,r), quotient E.rates t p w u / (u^w.1.second * ((x : ℂ)-u)))) := by ring
      _ = _ := by rw [LocalTaylorContour.cauchy_remainder hq w.1.second hx']; dsimp [c]; ring
  unfold contourKernel rowMoment
  rw [rowMeasure_eq_active E z]
  change ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (∮ u in C(0,r), ∫ x, F x u ∂ν)) + _ = _
  rw [hswap, ← integral_const_mul, integral_congr_ae hi, integral_neg]

end KM.CoherentFactorKernel
