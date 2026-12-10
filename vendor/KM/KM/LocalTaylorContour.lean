module

public import KM.TaylorKernelRemainder
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.RCLike.Lemmas

/-! Taylor remainders and normalized Cauchy coefficients on a local complex
disk. In the endpoint form of Theorem 10.4, the reciprocal multiplier need
only be regular near the origin for extracting these coefficients. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate
namespace KM.LocalTaylorContour
open SpectralCoefficients TaylorKernelRemainder

/-- Successive divided differences retain differentiability on the same
closed disk. The disk is a neighborhood of the removable point. -/
theorem differentiableOn_remainder {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (m : ℕ) :
    DifferentiableOn ℂ (remainder f m) (Metric.closedBall 0 r) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact (Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds 0 hr)).2 ih

private theorem dslope_eqOn {f g : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (h : Set.EqOn f g (Metric.closedBall 0 r)) :
    Set.EqOn (dslope f 0) (dslope g 0) (Metric.closedBall 0 r) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    have he : f =ᶠ[𝓝 (0 : ℂ)] g :=
      mem_of_superset (Metric.closedBall_mem_nhds 0 hr) fun _ hv => h hv
    simpa only [dslope_same] using he.deriv_eq
  · have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr.le
    rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope, slope, h hz, h h0]

/-- The actual divided-difference remainders respect equality on the
closed disk, including their germ-dependent values at zero. -/
theorem remainder_eqOn {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Set.EqOn f g (Metric.closedBall 0 r)) (m : ℕ) :
    Set.EqOn (remainder f m) (remainder g m) (Metric.closedBall 0 r) := by
  induction m with
  | zero => exact h
  | succ m ih => exact dslope_eqOn hr ih

private theorem dslope_id_mul {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    dslope (fun z => z * f z) 0 = f := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [dslope_same, Pi.mul_def, id_eq, mul_one, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℂ)).mul hf.hasDerivAt).deriv
  · rw [dslope_of_ne _ hz]
    simp [slope, hz]

/-- Removing leading powers only needs differentiability of the remaining
factor at the origin. The identity holds at every argument. -/
theorem remainder_pow_mul_of_le_at {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (a m : ℕ) (hma : m ≤ a) :
    remainder (fun z => z^a * f z) m = fun z => z^(a-m) * f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [remainder_succ, ih (by omega)]
    have hd : DifferentiableAt ℂ (fun z => z^(a-(m+1)) * f z) 0 :=
      (differentiableAt_id.pow _).mul hf
    have he : (fun z : ℂ => z^(a-m) * f z) = fun z => z * (z^(a-(m+1)) * f z) := by
      funext z
      rw [show a-m = a-(m+1)+1 by omega, pow_succ]
      ring
    rw [he, dslope_id_mul hd]

theorem remainder_pow_mul_of_le {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (a m : ℕ) (hma : m ≤ a) :
    Set.EqOn (remainder (fun z => z^a * f z) m) (fun z => z^(a-m) * f z)
      (Metric.closedBall 0 r) := by
  have he := remainder_pow_mul_of_le_at (hf.differentiableAt (Metric.closedBall_mem_nhds 0 hr)) a m hma
  exact fun z _ => congrFun he z

private theorem dslope_sub {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) :
    dslope (fun z => f z - g z) 0 = fun z => dslope f 0 z - dslope g 0 z := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [dslope_same, Pi.sub_def] using deriv_sub hf hg
  · simp only [dslope_of_ne _ hz, slope, sub_zero, smul_eq_mul, vsub_eq_sub]
    ring

/-- Subtraction commutes with the actual remainder on a disk. At zero the
remainder is the derivative, so both local differentiability premises enter. -/
theorem remainder_sub {f g : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r))
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 r)) (hr : 0 < r) (m : ℕ) :
    Set.EqOn (remainder (fun z => f z - g z) m) (fun z => remainder f m z - remainder g m z)
      (Metric.closedBall 0 r) := by
  suffices h : remainder (fun z => f z - g z) m = fun z => remainder f m z - remainder g m z by
    exact fun z _ => congrFun h z
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : Metric.closedBall (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 hr
    rw [remainder_succ, ih, dslope_sub
      ((differentiableOn_remainder hf hr m).differentiableAt h0)
      ((differentiableOn_remainder hg hr m).differentiableAt h0)]
    rfl

private theorem dslope_conj_conj (f : ℂ → ℂ) :
    dslope (conj ∘ f ∘ conj) 0 = conj ∘ dslope f 0 ∘ conj := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [Function.comp_apply, map_zero, dslope_same] using
      congrFun (deriv_conj_conj (f := f)) (0 : ℂ)
  · have hc : conj z ≠ 0 := (map_ne_zero _).2 hz
    simp only [Function.comp_apply, dslope_of_ne _ hz, dslope_of_ne _ hc, slope, sub_zero,
      smul_eq_mul, vsub_eq_sub, map_zero, map_mul, map_inv₀, map_sub, Complex.conj_conj]

theorem remainder_conj_conj (f : ℂ → ℂ) (m : ℕ) :
    remainder (conj ∘ f ∘ conj) m = conj ∘ remainder f m ∘ conj := by
  induction m with
  | zero => rfl
  | succ m ih => rw [remainder_succ, ih, dslope_conj_conj, remainder_succ]

/-- A real Taylor germ has a real removable coefficient, even when the
same complex function has poles away from the disk. -/
theorem remainder_zero_real_of_eqOn_conj {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Set.EqOn (conj ∘ f ∘ conj) f (Metric.closedBall 0 r)) (m : ℕ) :
    ((remainder f m 0).re : ℂ) = remainder f m 0 := by
  apply Complex.conj_eq_iff_re.mp
  have he := remainder_eqOn hr h m (Metric.mem_closedBall_self (x := (0 : ℂ)) hr.le)
  simpa only [remainder_conj_conj, Function.comp_apply, map_zero] using he

/-- Polynomials with real coefficients divided by an exponential times
a real polynomial have real removable Taylor coefficients at zero. -/
theorem realPolynomial_quotient_remainder_re (q p : Polynomial ℝ) (t : ℝ) (m : ℕ) :
    let f : ℂ → ℂ := fun u => q.eval₂ (algebraMap ℝ ℂ) u /
      (Complex.exp ((t : ℂ)*u) * p.eval₂ (algebraMap ℝ ℂ) u)
    ((remainder f m 0).re : ℂ) = remainder f m 0 := by
  let f : ℂ → ℂ := fun u => q.eval₂ (algebraMap ℝ ℂ) u /
      (Complex.exp ((t : ℂ)*u) * p.eval₂ (algebraMap ℝ ℂ) u)
  change ((remainder f m 0).re : ℂ) = remainder f m 0
  apply remainder_zero_real_of_eqOn_conj (r := 1) (by norm_num) _ m
  intro u _
  have eval_conj (a : Polynomial ℝ) :
      a.eval₂ (algebraMap ℝ ℂ) (conj u) = conj (a.eval₂ (algebraMap ℝ ℂ) u) :=
    Polynomial.aeval_conj a u
  simp only [f, Function.comp_apply, eval_conj, map_div₀, map_mul, Complex.conj_conj,
    ← Complex.exp_conj, Complex.conj_ofReal]

private theorem sphere_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [show ‖z‖ = r by simpa only [Metric.mem_sphere, dist_zero_right] using hz]
  exact hr.ne'

private theorem inside_ne_on_sphere {r : ℝ} {x z : ℂ} (hx : ‖x‖ < r)
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : x ≠ z := by
  intro h
  have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  exact hx.ne (h ▸ hn)

private theorem integrable_coefficient {f : ℂ → ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) (hr : 0 < r) (j : ℕ) :
    CircleIntegrable (fun z => f z / z^(j+1)) 0 r :=
  (hf.div (continuous_id.pow _).continuousOn
    (fun _ hz => pow_ne_zero _ (sphere_ne_zero hr hz))).circleIntegrable hr.le

/-- A divided difference shifts the normalized contour coefficient. This
identity only uses continuity on the circle being integrated. -/
theorem coefficientContour_dslope {f : ℂ → ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) (hr : 0 < r) (j : ℕ) :
    coefficientContour j r (dslope f 0) = coefficientContour (j+1) r f := by
  have he : Set.EqOn (fun z => dslope f 0 z / z^(j+1))
      (fun z => f z / z^((j+1)+1) - f 0 / z^((j+1)+1)) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    dsimp only
    rw [dslope_of_ne _ (sphere_ne_zero hr hz), slope]
    simp only [sub_zero, smul_eq_mul, vsub_eq_sub]
    field_simp [sphere_ne_zero hr hz]
    ring
  have hc : coefficientContour (j+1) r (fun _ => f 0) = 0 := by
    have h := contour_polynomial_coeff (Polynomial.C (f 0)) (j+1) hr
    simpa only [Polynomial.eval_C, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false] using h
  unfold coefficientContour at hc ⊢
  rw [circleIntegral.integral_congr hr.le he,
    circleIntegral.integral_sub (integrable_coefficient hf hr (j+1))
      (integrable_coefficient continuous_const.continuousOn hr (j+1)), mul_sub, hc, sub_zero]

theorem coefficientContour_remainder {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (m j : ℕ) :
    coefficientContour j r (remainder f m) = coefficientContour (j+m) r f := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hc := (differentiableOn_remainder hf hr m).continuousOn.mono Metric.sphere_subset_closedBall
    rw [remainder_succ, coefficientContour_dslope hc hr j, ih]
    congr 1
    omega

/-- The local contour coefficient is the normalized iterated derivative. -/
theorem coefficientContour_eq_iteratedDeriv {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (m : ℕ) :
    coefficientContour m r f = iteratedDeriv m f 0 / (m.factorial : ℂ) := by
  have hc := hf.circleIntegral_one_div_sub_center_pow_smul hr m
  simp only [sub_zero, smul_eq_mul] at hc
  have he : (fun z => f z / z^(m+1)) = (fun z => (1 / z^(m+1)) * f z) := by
    funext z
    ring
  rw [coefficientContour, he, hc]
  field_simp [Complex.two_pi_I_ne_zero]

/-- The actual removable value at zero is the local contour coefficient. -/
theorem remainder_zero_eq_coefficientContour {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (m : ℕ) :
    remainder f m 0 = coefficientContour m r f := by
  calc
    _ = coefficientContour 0 r (remainder f m) := by
      simp only [coefficientContour_eq_iteratedDeriv (differentiableOn_remainder hf hr m) hr 0,
        iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    _ = _ := by simpa only [zero_add] using coefficientContour_remainder hf hr m 0

theorem remainder_zero_eq_iteratedDeriv {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (hr : 0 < r) (m : ℕ) :
    remainder f m 0 = iteratedDeriv m f 0 / (m.factorial : ℂ) :=
  (remainder_zero_eq_coefficientContour hf hr m).trans (coefficientContour_eq_iteratedDeriv hf hr m)

private theorem integrable_cauchy {f : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) (hx : ‖x‖ < r) (m : ℕ) :
    CircleIntegrable (fun z => f z / (z^m * (x-z))) 0 r := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  exact (hf.div ((continuous_id.pow _).mul (continuous_const.sub continuous_id)).continuousOn
    (fun _ hz => mul_ne_zero (pow_ne_zero _ (sphere_ne_zero hr hz))
      (sub_ne_zero.mpr (inside_ne_on_sphere hx hz)))).circleIntegrable hr.le

/-- The Cauchy remainder formula on a local disk, including the removable
value at zero. The sign is for the source denominator `x-u`. -/
theorem cauchy_remainder {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) (m : ℕ)
    {x : ℂ} (hx : ‖x‖ < r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), f u / (u^m * (x-u))) = -remainder f m x := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  have hcont := hf.continuousOn.mono Metric.sphere_subset_closedBall
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, remainder_zero]
    have h := hf.circleIntegral_sub_inv_smul
      (show x ∈ Metric.ball (0 : ℂ) r by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    simp only [smul_eq_mul] at h
    have he : (fun u => f u / (x-u)) = fun u => (-1 : ℂ) * ((u-x)⁻¹ * f u) := by
      ext u
      rw [show x-u = -(u-x) by ring, div_eq_mul_inv, inv_neg]
      ring
    rw [he, circleIntegral.integral_const_mul, h]
    field_simp [Complex.two_pi_I_ne_zero]
  | succ m ih =>
    by_cases hx0 : x = 0
    · subst x
      have he : (fun u => f u / (u^(m+1) * ((0 : ℂ)-u))) =
          fun u => (-1 : ℂ) * (f u / u^((m+1)+1)) := by
        ext u
        simp only [zero_sub, pow_succ, div_eq_mul_inv, mul_inv_rev, inv_neg]
        ring
      rw [he, circleIntegral.integral_const_mul]
      have hc := remainder_zero_eq_coefficientContour hf hr (m+1)
      unfold coefficientContour at hc
      linear_combination hc
    · have he : Set.EqOn (fun u => x * (f u / (u^(m+1) * (x-u))))
          (fun u => f u / (u^m * (x-u)) + f u / u^(m+1)) (Metric.sphere (0 : ℂ) r) := by
        intro u hu
        dsimp only
        field_simp [sphere_ne_zero hr hu, sub_ne_zero.mpr (inside_ne_on_sphere hx hu)]
        ring
      have hi : x * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ u in C(0,r), f u / (u^(m+1) * (x-u)))) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∮ u in C(0,r), f u / (u^m * (x-u))) + coefficientContour m r f := by
        rw [show x * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∮ u in C(0,r), f u / (u^(m+1) * (x-u)))) =
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∮ u in C(0,r), x * (f u / (u^(m+1) * (x-u)))) by
                rw [circleIntegral.integral_const_mul]; ring]
        rw [circleIntegral.integral_congr hr.le he,
          circleIntegral.integral_add (integrable_cauchy hcont hx m)
            (integrable_coefficient hcont hr m), mul_add]
        rfl
      apply mul_left_cancel₀ hx0
      rw [hi, ih, ← remainder_zero_eq_coefficientContour hf hr m]
      have hs := sub_smul_dslope (remainder f m) (0 : ℂ) x
      simp only [sub_zero, smul_eq_mul, ← remainder_succ] at hs
      linear_combination hs

#print axioms differentiableOn_remainder
#print axioms remainder_eqOn
#print axioms remainder_pow_mul_of_le
#print axioms remainder_sub
#print axioms realPolynomial_quotient_remainder_re
#print axioms coefficientContour_eq_iteratedDeriv
#print axioms remainder_zero_eq_coefficientContour
#print axioms remainder_zero_eq_iteratedDeriv
#print axioms cauchy_remainder
end KM.LocalTaylorContour
