module

public import KM.FiniteSpectralGram
public import Mathlib.MeasureTheory.Integral.Prod

                                                                            
                                                                      
                                                                

                                                                            
                                                                     
                                                                         
                                                                            
                                                                         
                                                                      
                                                                          
                                                                         
                                                                        
                                                                             
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology
namespace KM.SameLevelKernel
open BoundedPaths SpectralCoefficients

/-- Finite geometric decomposition of the actual same-level Cauchy factor.
It does not divide by x and is valid at x=0. -/
theorem cauchy_power_decomposition (x u : ℂ) (hu : u ≠ 0) (hxu : x ≠ u) (N : ℕ) :
    x ^ N / (u ^ N * (x - u)) = 1 / (x - u) +
      ∑ j ∈ Finset.range N, x ^ j / u ^ (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : (∑ j ∈ Finset.range N, x ^ j / u ^ (j + 1)) =
        x ^ N / (u ^ N * (x - u)) - 1 / (x - u) := by linear_combination -ih
    rw [Finset.sum_range_succ, hs]
    field_simp [hu, sub_ne_zero.mpr hxu]
    ring

private theorem circle_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_circleMap_zero, abs_of_pos hr]
  exact hr.ne'

/-- Compact-support Fubini for an actual circle integral. Joint integrability
is proved from continuity on the compact parameter/support product and a
finite measure; the measurable integrand is not assumed integrable. -/
theorem circle_integral_swap {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hc : IsCompact ν.support) {r : ℝ} (F : ℝ → ℂ → ℂ)
    (hm : StronglyMeasurable (fun θx : ℝ × ℝ =>
      deriv (circleMap 0 r) θx.1 • F θx.2 (circleMap 0 r θx.1)))
    (hcont : ContinuousOn (fun θx : ℝ × ℝ =>
      deriv (circleMap 0 r) θx.1 • F θx.2 (circleMap 0 r θx.1))
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ ν.support)) :
    (∮ u in C(0, r), ∫ x, F x u ∂ν) = ∫ x, (∮ u in C(0, r), F x u) ∂ν := by
  let G : ℝ × ℝ → ℂ := fun θx => deriv (circleMap 0 r) θx.1 • F θx.2 (circleMap 0 r θx.1)
  let μθ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hc).bddAbove_image hcont.norm
  have hrect : ∀ᵐ θx ∂μθ.prod ν, θx ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ ν.support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod ν.isClosed_support.measurableSet)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    filter_upwards [ν.support_mem_ae] with x hx
    exact ⟨⟨hθ.1.le, hθ.2⟩, hx⟩
  have hb : ∀ᵐ θx ∂μθ.prod ν, ‖G θx‖ ≤ C := by
    filter_upwards [hrect] with θx hθx
    exact hC (Set.mem_image_of_mem _ hθx)
  have hi : Integrable G (μθ.prod ν) := (integrable_const C).mono' hm.aestronglyMeasurable hb
  calc
    (∮ u in C(0, r), ∫ x, F x u ∂ν) = ∫ θ, ∫ x, G (θ,x) ∂ν ∂μθ := by
      unfold circleIntegral
      simp_rw [← integral_smul]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    _ = ∫ x, ∫ θ, G (θ,x) ∂μθ ∂ν := integral_integral_swap hi
    _ = ∫ x, (∮ u in C(0, r), F x u) ∂ν := by
      simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      rfl

private theorem polyValue_differentiable (R : Rates) (dual : Bool) (y : ℕ) :
    Differentiable ℂ (fun u => polyValue R dual y u) := by
  simpa only [polyValue, eval₂_eq_eval_map] using
    ((Q R dual y).map (algebraMap ℝ ℂ)).differentiable

/-- Actual Cauchy cancellation term, including x=0. -/
theorem cauchy_exp_polyValue (E : Environment) (dual : Bool) (t : ℝ) (y : ℕ)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ < r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0, r), Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u / (x - u)) =
      -(Complex.exp ((t : ℂ) * x) * polyValue E.rates dual y x) := by
  have hexp : Differentiable ℂ (fun u => Complex.exp ((t : ℂ) * u)) := by fun_prop
  have hg : Differentiable ℂ (fun u => Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u) :=
    hexp.mul (polyValue_differentiable E.rates dual y)
  have h := hg.differentiableOn.circleIntegral_sub_inv_smul
    (show x ∈ Metric.ball (0 : ℂ) r by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  simp only [smul_eq_mul] at h
  have he : (fun u => Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u / (x - u)) =
      (fun u => (-1 : ℂ) * ((u - x)⁻¹ * (Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u))) := by
    ext u
    rw [show x - u = -(u - x) by ring, div_eq_mul_inv, inv_neg]
    ring
  rw [he, circleIntegral.integral_const_mul, h]
  field_simp [Complex.two_pi_I_ne_zero]

/-- The entire inner same-level contour is a finite Taylor-coefficient sum
plus its explicit Cauchy cancellation term. -/
theorem cauchy_power_exp_polyValue (E : Environment) (dual : Bool) (t : ℝ) (y N : ℕ)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ < r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0, r), Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u *
        x ^ N / (u ^ N * (x - u))) =
      -(Complex.exp ((t : ℂ) * x) * polyValue E.rates dual y x) +
        ∑ j ∈ Finset.range N, x ^ j * (dualCoeff E dual t j y : ℂ) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg x) hx
  let g : ℂ → ℂ := fun u => Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u
  have hexp : Continuous (fun u => Complex.exp ((t : ℂ) * u)) := by fun_prop
  have hg : Continuous g := hexp.mul (polyValue_differentiable E.rates dual y).continuous
  have hnz (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) : u ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hn : ‖u‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
    rw [hn]; exact hr.ne'
  have hxu (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) : x ≠ u := by
    intro he
    have hn : ‖u‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
    rw [← he] at hn
    exact hx.ne hn
  have hci : CircleIntegrable (fun u => g u / (x - u)) 0 r :=
    (hg.continuousOn.div (continuous_const.sub continuous_id).continuousOn
      (fun u hu => sub_ne_zero.mpr (hxu u hu))).circleIntegrable hr.le
  have hcj (j : ℕ) : CircleIntegrable (fun u => x ^ j * (g u / u^(j+1))) 0 r :=
    (continuous_const.continuousOn.mul (hg.continuousOn.div (continuous_id.pow _).continuousOn
      (fun u hu => pow_ne_zero _ (hnz u hu)))).circleIntegrable hr.le
  have he : Set.EqOn (fun u => g u * x ^ N / (u^N * (x-u)))
      (fun u => g u / (x-u) + ∑ j ∈ Finset.range N, x^j * (g u / u^(j+1)))
      (Metric.sphere (0 : ℂ) r) := by
    intro u hu
    calc
      _ = g u * (x ^ N / (u^N * (x-u))) := by ring
      _ = g u * (1 / (x-u) + ∑ j ∈ Finset.range N, x^j / u^(j+1)) := by
        rw [cauchy_power_decomposition x u (hnz u hu) (hxu u hu) N]
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j hj
          ring
  have hcs : CircleIntegrable (fun u => ∑ j ∈ Finset.range N, x^j * (g u / u^(j+1))) 0 r := by
    have h := CircleIntegrable.sum (Finset.range N) (fun j hj => hcj j)
    convert h using 1
    ext u
    simp only [Finset.sum_apply]
  change _ * (∮ u in C(0,r), g u * x^N / (u^N * (x-u))) = _
  rw [circleIntegral.integral_congr hr.le he,
    circleIntegral.integral_add hci hcs,
    circleIntegral.integral_fun_sum (fun j hj => hcj j), mul_add, Finset.mul_sum]
  rw [cauchy_exp_polyValue E dual t y hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [circleIntegral.integral_const_mul]
  have hc := contour_exp_polyValue E dual t j y hr
  change _ * (∮ u in C(0,r), g u / u^(j+1)) = (dualCoeff E dual t j y : ℂ) at hc
  rw [← hc]
  ring

/-- The actual same-level contour integrand after cancelling its nonzero
exponential denominator. -/
def contourIntegrand (E : Environment) (dual : Bool) (t : ℝ) (N x y : ℕ) (s : ℝ) (u : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u *
    (((weight (activeRates E.rates dual) x : ℝ) : ℂ) * polyValue E.rates dual x (s : ℂ) *
      Complex.exp (-(t : ℂ) * s)) * (s : ℂ)^N / (u^N * ((s : ℂ) - u))

private theorem active_goodRadius (E : Environment) (dual : Bool) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    GoodRadius (BoundedSpectralMeasure.activeMeasure E dual) r := by
  cases dual
  · exact hr
  · exact hr.dualSpectralMeasure

/-- The literal compact spectral integrand satisfies the actual joint
integrability needed for exchanging its spectral and circle integrals. -/
theorem contourIntegrand_swap (E : Environment) (dual : Bool) (t : ℝ) (N x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    (∮ u in C(0,r), ∫ s, contourIntegrand E dual t N x y s u
      ∂BoundedSpectralMeasure.activeMeasure E dual) =
    ∫ s, (∮ u in C(0,r), contourIntegrand E dual t N x y s u)
      ∂BoundedSpectralMeasure.activeMeasure E dual := by
  let ν := BoundedSpectralMeasure.activeMeasure E dual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E dual).1
  have hrν := active_goodRadius E dual hr
  let num : ℝ × ℝ → ℂ := fun p => deriv (circleMap 0 r) p.1 *
    (Complex.exp ((t : ℂ) * circleMap 0 r p.1) * polyValue E.rates dual y (circleMap 0 r p.1) *
      (((weight (activeRates E.rates dual) x : ℝ) : ℂ) * polyValue E.rates dual x (p.2 : ℂ) *
        Complex.exp (-(t : ℂ) * p.2)) * (p.2 : ℂ)^N)
  let den : ℝ × ℝ → ℂ := fun p => (circleMap 0 r p.1)^N * ((p.2 : ℂ) - circleMap 0 r p.1)
  have hn : Continuous num := by
    dsimp [num]
    simp_rw [deriv_circleMap, polyValue, eval₂_eq_eval_map]
    fun_prop
  have hd : Continuous den := by dsimp [den]; fun_prop
  have heq : (fun p : ℝ × ℝ => deriv (circleMap 0 r) p.1 •
      contourIntegrand E dual t N x y p.2 (circleMap 0 r p.1)) = fun p => num p / den p := by
    ext p
    dsimp [num,den,contourIntegrand]
    ring
  apply circle_integral_swap (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual)
  · rw [heq]
    exact (hn.measurable.div hd.measurable).stronglyMeasurable
  · rw [heq]
    apply hn.continuousOn.div hd.continuousOn
    intro p hp
    apply mul_ne_zero (pow_ne_zero _ (circle_ne_zero hr.1 p.1))
    apply sub_ne_zero.mpr
    intro he
    have hs : ‖(p.2 : ℂ)‖ < r := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hrν.2 p.2 hp.2
    have hu : ‖circleMap 0 r p.1‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
    rw [he,hu] at hs
    exact lt_irrefl r hs

private theorem integrable_continuous_complex (E : Environment) (dual : Bool) {f : ℝ → ℂ}
    (hf : Continuous f) : Integrable f (BoundedSpectralMeasure.activeMeasure E dual) := by
  let : IsProbabilityMeasure (BoundedSpectralMeasure.activeMeasure E dual) :=
    (BoundedSpectralMeasure.active_specification E dual).1
  obtain ⟨C,hC⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual).bddAbove_image hf.norm.continuousOn
  have hb : ∀ᵐ s ∂BoundedSpectralMeasure.activeMeasure E dual, ‖f s‖ ≤ C := by
    filter_upwards [(BoundedSpectralMeasure.activeMeasure E dual).support_mem_ae] with s hs
    exact hC (Set.mem_image_of_mem _ hs)
  exact (integrable_const C).mono' hf.aestronglyMeasurable hb

private theorem polyValue_real (R : Rates) (dual : Bool) (n : ℕ) (s : ℝ) :
    polyValue R dual n (s : ℂ) = (((Q R dual n).eval s : ℝ) : ℂ) :=
  Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) s

/-- The actual spectral factor on the integration row. -/
def spectralFactor (E : Environment) (dual : Bool) (t : ℝ) (x : ℕ) (s : ℝ) : ℂ :=
  ((weight (activeRates E.rates dual) x : ℝ) : ℂ) * polyValue E.rates dual x (s : ℂ) *
    Complex.exp (-(t : ℂ) * s)

private theorem spectralFactor_continuous (E : Environment) (dual : Bool) (t : ℝ) (x : ℕ) :
    Continuous (spectralFactor E dual t x) := by
  unfold spectralFactor
  simp_rw [polyValue, eval₂_eq_eval_map]
  fun_prop

private theorem integral_spectralFactor_pow (E : Environment) (dual : Bool) (t : ℝ) (x j : ℕ) :
    (∫ s, spectralFactor E dual t x s * (s : ℂ)^j ∂BoundedSpectralMeasure.activeMeasure E dual) =
      (moment E dual t (X^j) x : ℂ) := by
  unfold moment
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    simp only [spectralFactor, polyValue_real, eval_pow, eval_X, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
    ring

private theorem spectralFactor_cancel (E : Environment) (dual : Bool) (t : ℝ) (x y : ℕ) (s : ℝ) :
    spectralFactor E dual t x s *
      (Complex.exp ((t : ℂ) * s) * polyValue E.rates dual y (s : ℂ)) =
      ((weight (activeRates E.rates dual) x : ℝ) : ℂ) *
        polyValue E.rates dual x (s : ℂ) * polyValue E.rates dual y (s : ℂ) := by
  have he : Complex.exp (-(t : ℂ) * s) * Complex.exp ((t : ℂ) * s) = 1 := by
    rw [← Complex.exp_add]
    simp only [show -(t : ℂ) * (s : ℂ) + (t : ℂ) * s = 0 by ring, Complex.exp_zero]
  unfold spectralFactor
  calc
    _ = ((((weight (activeRates E.rates dual) x : ℝ) : ℂ) * polyValue E.rates dual x (s : ℂ)) *
      polyValue E.rates dual y (s : ℂ)) *
      (Complex.exp (-(t : ℂ) * s) * Complex.exp ((t : ℂ) * s)) := by ring
    _ = _ := by rw [he, mul_one]

/-- Actual simplified same-level expression, with the literal plus second
term retained for its subsequent Cauchy cancellation. -/
def sameLevelCore (E : Environment) (dual : Bool) (t r : ℝ) (N x y : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (∮ u in C(0,r), ∫ s, contourIntegrand E dual t N x y s u
      ∂BoundedSpectralMeasure.activeMeasure E dual) +
    ∫ s, (((weight (activeRates E.rates dual) x : ℝ) : ℂ) *
      polyValue E.rates dual x (s : ℂ) * polyValue E.rates dual y (s : ℂ))
      ∂BoundedSpectralMeasure.activeMeasure E dual

/-- The compact Fubini and Cauchy calculations reduce the actual same-level
expression to the finite ascending-monomial spectral kernel. -/
theorem sameLevelCore_eq_limitingKernel (E : Environment) (dual : Bool) (t : ℝ) (N x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    sameLevelCore E dual t r N x y = (FiniteSpectralGram.limitingKernel E dual t N x y : ℂ) := by
  let ν := BoundedSpectralMeasure.activeMeasure E dual
  let P : ℝ → ℂ := fun s => (((weight (activeRates E.rates dual) x : ℝ) : ℂ) *
    polyValue E.rates dual x (s : ℂ) * polyValue E.rates dual y (s : ℂ))
  have hP : Integrable P ν := integrable_continuous_complex E dual (by
    dsimp only [P]; simp_rw [polyValue, eval₂_eq_eval_map]; fun_prop)
  have hj (j : ℕ) : Integrable (fun s => spectralFactor E dual t x s * (s : ℂ)^j *
      (dualCoeff E dual t j y : ℂ)) ν :=
    integrable_continuous_complex E dual (((spectralFactor_continuous E dual t x).mul
      (by fun_prop)).mul continuous_const)
  have hs : Integrable (fun s => ∑ j ∈ Finset.range N,
      spectralFactor E dual t x s * (s : ℂ)^j * (dualCoeff E dual t j y : ℂ)) ν :=
    integrable_finsetSum _ (fun j hj' => hj j)
  have hi : ∀ᵐ s ∂ν, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), contourIntegrand E dual t N x y s u) =
        -P s + ∑ j ∈ Finset.range N, spectralFactor E dual t x s * (s : ℂ)^j *
          (dualCoeff E dual t j y : ℂ) := by
    filter_upwards [ν.support_mem_ae] with s hs
    have hx : ‖(s : ℂ)‖ < r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (active_goodRadius E dual hr).2 s hs
    have he : (fun u => contourIntegrand E dual t N x y s u) =
        (fun u => spectralFactor E dual t x s *
          (Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u * (s : ℂ)^N /
            (u^N * ((s : ℂ)-u)))) := by
      ext u; dsimp [contourIntegrand,spectralFactor]; ring
    rw [he, circleIntegral.integral_const_mul]
    calc
      _ = spectralFactor E dual t x s * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ u in C(0,r), Complex.exp ((t : ℂ) * u) * polyValue E.rates dual y u * (s : ℂ)^N /
          (u^N * ((s : ℂ)-u)))) := by ring
      _ = _ := by
        rw [cauchy_power_exp_polyValue E dual t y N hx, mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_neg, spectralFactor_cancel]
        · apply Finset.sum_congr rfl
          intro j hj'
          ring
  unfold sameLevelCore
  rw [contourIntegrand_swap E dual t N x y hr, ← integral_const_mul, integral_congr_ae hi]
  have hneg : Integrable (fun s => -P s) ν := hP.neg
  rw [integral_add hneg hs, integral_neg]
  rw [integral_finsetSum _ (fun j hj' => hj j)]
  simp only [ν]
  simp_rw [integral_mul_const, integral_spectralFactor_pow]
  rw [show (∫ s, (((weight (activeRates E.rates dual) x : ℝ) : ℂ) *
      polyValue E.rates dual x (s : ℂ) * polyValue E.rates dual y (s : ℂ))
      ∂BoundedSpectralMeasure.activeMeasure E dual) = ∫ s, P s ∂ν by rfl]
  rw [neg_add_cancel_comm]
  simp only [FiniteSpectralGram.limitingKernel, Complex.ofReal_sum, Complex.ofReal_mul]
  symm
  exact Fin.sum_univ_eq_sum_range (fun j => (moment E dual t (X^j) x : ℂ) * (dualCoeff E dual t j y : ℂ)) N

private theorem source_integrand_eq (E : Environment) (dual : Bool) (t : ℝ) (N x y : ℕ)
    (s : ℝ) (u : ℂ) :
    polyValue E.rates dual y u *
      (((weight (activeRates E.rates dual) x : ℝ) : ℂ) * polyValue E.rates dual x (s : ℂ)) *
      ((s : ℂ)^N / u^N) *
      (Complex.exp (-(t : ℂ) * s) / (((s : ℂ)-u) * Complex.exp (-(t : ℂ)*u))) =
      contourIntegrand E dual t N x y s u := by
  have he : (Complex.exp (-(t : ℂ)*u))⁻¹ = Complex.exp ((t : ℂ)*u) := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  unfold contourIntegrand
  simp only [div_eq_mul_inv, mul_inv_rev, he]
  ring

private theorem rowMeasure_eq_active (E : Environment) (l : Level) :
    rowMeasure E.rates (BoundedSpectralMeasure.measure E) l =
      BoundedSpectralMeasure.activeMeasure E l.isDual := by
  cases l <;> rfl

private theorem barP_eq_active (R : Rates) (l : Level) (x : ℕ) (z : ℂ) :
    barP R l x z = ((weight (activeRates R l.isDual) x : ℝ) : ℂ) * polyValue R l.isDual x z := by
  cases l <;> rfl

/-- Algebraic identification of the literal source same-level contour with
the core expression; no support assumption is needed for this rewrite. -/
theorem kernel_sameLevel_eq_core (E : Environment) (l : Level) (t r : ℝ) (x y : ℕ) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (l,x) (l,y) =
      sameLevelCore E l.isDual t r l.second x y := by
  unfold KM.kernel
  dsimp only
  simp only [le_refl, ite_true, Nat.sub_self, pow_zero, mul_one,
    rowMeasure_eq_active, barP_eq_active, tildeP]
  simp_rw [source_integrand_eq]
  rfl

/-- Both literal same-level source kernel parities equal the actual finite
spectral Gram limit. Compact support/Fubini is supplied by GoodRadius;
no atom-at-zero exclusion or outside spectral-measure premise is present. -/
theorem kernel_sameLevel_eq_limitingKernel (E : Environment) (l : Level) (t : ℝ) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (l,x) (l,y) =
      (FiniteSpectralGram.limitingKernel E l.isDual t l.second x y : ℂ) := by
  rw [kernel_sameLevel_eq_core]
  exact sameLevelCore_eq_limitingKernel E l.isDual t l.second x y hr

/-- Original row (n,n+1) specialization. -/
theorem kernel_original_eq_limitingKernel (E : Environment) (n : ℕ) (t : ℝ) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.original n,x) (.original n,y) =
      (FiniteSpectralGram.limitingKernel E false t (n+1) x y : ℂ) :=
  kernel_sameLevel_eq_limitingKernel E (.original n) t x y hr

/-- Dual row (n+1,n+1) specialization, retaining its actual dual density. -/
theorem kernel_dual_eq_limitingKernel (E : Environment) (n : ℕ) (t : ℝ) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.dual n,x) (.dual n,y) =
      (FiniteSpectralGram.limitingKernel E true t (n+1) x y : ℂ) :=
  kernel_sameLevel_eq_limitingKernel E (.dual n) t x y hr

/-- Same-level contour-radius independence follows from the actual finite
spectral expression, whenever both circles enclose the constructed support. -/
theorem kernel_sameLevel_radius_independent (E : Environment) (l : Level) (t : ℝ) (x y : ℕ)
    {r s : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hs : GoodRadius (BoundedSpectralMeasure.measure E) s) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (l,x) (l,y) =
      KM.kernel E.rates (BoundedSpectralMeasure.measure E) t s (l,x) (l,y) := by
  rw [kernel_sameLevel_eq_limitingKernel E l t x y hr,
    kernel_sameLevel_eq_limitingKernel E l t x y hs]

end KM.SameLevelKernel
