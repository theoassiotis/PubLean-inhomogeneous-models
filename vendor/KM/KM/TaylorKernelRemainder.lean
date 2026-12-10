module

public import KM.MixedLevelKernel
public import Mathlib.Analysis.Complex.RemovableSingularity

                                                                      
                                                                           
                                                                        
                                        

                                                                    
                                                                   
                                                                    
                                                                       
                                                                            
                                                                            
                                                               
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology
namespace KM.TaylorKernelRemainder
open BoundedPaths SpectralCoefficients SameLevelKernel

/-- Successive entire divided differences, including their derivative value
at the origin. -/
def remainder (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | m+1 => dslope (remainder f m) 0

@[simp] theorem remainder_zero (f : ℂ → ℂ) : remainder f 0 = f := rfl
@[simp] theorem remainder_succ (f : ℂ → ℂ) (m : ℕ) :
    remainder f (m+1) = dslope (remainder f m) 0 := rfl

/-- Mathlib's removable-singularity theorem preserves entire functions under
the actual divided difference. -/
theorem differentiable_remainder {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) :
    Differentiable ℂ (remainder f m) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).2
      ih.differentiableOn

/-- Exact Taylor decomposition with actual divided-difference coefficients,
valid even at the origin. -/
theorem remainder_decomposition (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    f z = (∑ j ∈ Finset.range m, remainder f j 0 * z^j) + z^m * remainder f m z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := sub_smul_dslope (remainder f m) (0 : ℂ) z
    simp only [sub_zero, smul_eq_mul, ← remainder_succ] at hs
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih - z^m * hs

private theorem sphere_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  have he : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  rw [he]
  exact hr.ne'

private theorem integrable_coefficient {f : ℂ → ℂ} (hf : Continuous f) (j : ℕ)
    {r : ℝ} (hr : 0 < r) : CircleIntegrable (fun z => f z / z^(j+1)) 0 r :=
  (hf.continuousOn.div (continuous_id.pow _).continuousOn
    (fun _z hz => pow_ne_zero _ (sphere_ne_zero hr hz))).circleIntegrable hr.le

/-- A divided difference shifts the actual contour coefficient by one. -/
theorem coefficientContour_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (j : ℕ) {r : ℝ} (hr : 0 < r) :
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
    have h := contour_polynomial_coeff (C (f 0)) (j+1) hr
    simpa only [eval_C, coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using h
  unfold coefficientContour at hc ⊢
  rw [circleIntegral.integral_congr hr.le he,
    circleIntegral.integral_sub (integrable_coefficient hf.continuous (j+1) hr)
      (integrable_coefficient continuous_const (j+1) hr), mul_sub, hc, sub_zero]

/-- Iterating the actual removable remainder shifts contour coefficients. -/
theorem coefficientContour_remainder {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (m j : ℕ) {r : ℝ} (hr : 0 < r) :
    coefficientContour j r (remainder f m) = coefficientContour (j+m) r f := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [remainder_succ, coefficientContour_dslope (differentiable_remainder hf m) j hr, ih]
    congr 1
    omega

/-- The value of the entire remainder at zero is the genuine contour Taylor
coefficient, rather than the totalized quotient value. -/
theorem remainder_zero_eq_coefficientContour {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    remainder f m 0 = coefficientContour m r f := by
  have hd : DifferentiableOn ℂ (remainder f m) (Metric.closedBall (0 : ℂ) r) :=
    (differentiable_remainder hf m).differentiableOn
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr 0
  simp only [sub_zero, Nat.zero_add, pow_one, smul_eq_mul, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one] at hc
  rw [← zero_add m, ← coefficientContour_remainder hf m 0 hr]
  unfold coefficientContour
  have he : (fun z => remainder f m z / z^(0+1)) =
      (fun z => (1/z) * remainder f m z) := by ext z; simp [div_eq_mul_inv, mul_comm]
  rw [he, hc]
  field_simp [Complex.two_pi_I_ne_zero]
  simp only [zero_add]

private theorem integrable_cauchy {f : ℂ → ℂ} (hf : Continuous f) (m : ℕ)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ < r) :
    CircleIntegrable (fun z => f z / (z^m * (x-z))) 0 r := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  apply (hf.continuousOn.div ((continuous_id.pow _).mul
    (continuous_const.sub continuous_id)).continuousOn ?_).circleIntegrable hr.le
  intro z hz
  refine mul_ne_zero (pow_ne_zero _ (sphere_ne_zero hr hz)) (sub_ne_zero.mpr ?_)
  intro he
  change x = z at he
  have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  rw [← he] at hn
  exact hx.ne hn

/-- Universal Cauchy formula for the actual entire Taylor remainder,
including evaluation at the origin. -/
theorem cauchy_remainder {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ < r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), f u / (u^m * (x-u))) = -remainder f m x := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, remainder_zero]
    have hd : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) := hf.differentiableOn
    have h := hd.circleIntegral_sub_inv_smul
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
      have hc := remainder_zero_eq_coefficientContour hf (m+1) hr
      unfold coefficientContour at hc
      linear_combination hc
    · have he : Set.EqOn (fun u => x * (f u / (u^(m+1) * (x-u))))
          (fun u => f u / (u^m * (x-u)) + f u / u^(m+1)) (Metric.sphere (0 : ℂ) r) := by
        intro u hu
        dsimp only
        have hxu : x ≠ u := by
          intro h
          have hn : ‖u‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
          rw [← h] at hn
          exact hx.ne hn
        field_simp [sphere_ne_zero hr hu, sub_ne_zero.mpr hxu]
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
          circleIntegral.integral_add (integrable_cauchy hf.continuous m hx)
            (integrable_coefficient hf.continuous m hr), mul_add]
        rfl
      apply mul_left_cancel₀ hx0
      rw [hi, ih, ← remainder_zero_eq_coefficientContour hf m hr]
      have hs := sub_smul_dslope (remainder f m) (0 : ℂ) x
      simp only [sub_zero, smul_eq_mul, ← remainder_succ] at hs
      linear_combination hs

/-- Actual entire exponential-polynomial function on the source column. -/
def columnFunction (E : Environment) (dual : Bool) (t : ℝ) (y : ℕ) (u : ℂ) : ℂ :=
  Complex.exp ((t : ℂ)*u) * polyValue E.rates dual y u

theorem differentiable_columnFunction (E : Environment) (dual : Bool) (t : ℝ) (y : ℕ) :
    Differentiable ℂ (columnFunction E dual t y) := by
  have hq : Differentiable ℂ (fun u => polyValue E.rates dual y u) := by
    simpa only [polyValue, eval₂_eq_eval_map] using
      ((Q E.rates dual y).map (algebraMap ℝ ℂ)).differentiable
  exact (by fun_prop : Differentiable ℂ (fun u => Complex.exp ((t : ℂ)*u))).mul hq

                                                                       
                                              
theorem remainder_column_zero (E : Environment) (dual : Bool) (t : ℝ) (y m : ℕ) :
    remainder (columnFunction E dual t y) m 0 = (dualCoeff E dual t m y : ℂ) := by
  rw [remainder_zero_eq_coefficientContour (differentiable_columnFunction E dual t y) m
    (by norm_num : (0 : ℝ) < 1)]
  exact contour_exp_polyValue E dual t m y (by norm_num : (0 : ℝ) < 1)

/-- Actual source Taylor decomposition at every complex coordinate. -/
theorem column_decomposition (E : Environment) (dual : Bool) (t : ℝ) (y m : ℕ) (u : ℂ) :
    columnFunction E dual t y u =
      (∑ j ∈ Finset.range m, (dualCoeff E dual t j y : ℂ) * u^j) +
        u^m * remainder (columnFunction E dual t y) m u := by
  simpa only [remainder_column_zero] using remainder_decomposition (columnFunction E dual t y) m u

/-- Actual all-sector spectral remainder integrand. It contains only a
nonnegative integral power of the spectral coordinate. -/
def remainderIntegrand (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) (s : ℝ) : ℂ :=
  spectralFactor E rowDual t x s * (s : ℂ)^N *
    remainder (columnFunction E colDual t y) M (s : ℂ)

/-- Actual spectral remainder integral on the source row measure. -/
def remainderIntegral (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) : ℂ :=
  ∫ s, remainderIntegrand E rowDual colDual t N M x y s
    ∂BoundedSpectralMeasure.activeMeasure E rowDual

theorem continuous_remainderIntegrand (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) : Continuous (remainderIntegrand E rowDual colDual t N M x y) := by
  have hc := (differentiable_remainder (differentiable_columnFunction E colDual t y) M).continuous
  have hs : Continuous (fun s : ℝ => spectralFactor E rowDual t x s * (s : ℂ)^N) := by
    unfold spectralFactor
    simp_rw [polyValue, eval₂_eq_eval_map]
    fun_prop
  exact hs.mul (hc.comp Complex.continuous_ofReal)

/-- Compactness supplies actual integrability for the all-sector remainder,
including any mass of the constructed spectral measure at zero. -/
theorem integrable_remainderIntegrand (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) :
    Integrable (remainderIntegrand E rowDual colDual t N M x y)
      (BoundedSpectralMeasure.activeMeasure E rowDual) := by
  let ν := BoundedSpectralMeasure.activeMeasure E rowDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E rowDual).1
  have hc := continuous_remainderIntegrand E rowDual colDual t N M x y
  obtain ⟨C,hC⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E rowDual).bddAbove_image
    hc.norm.continuousOn
  have hb : ∀ᵐ s ∂ν, ‖remainderIntegrand E rowDual colDual t N M x y s‖ ≤ C := by
    filter_upwards [ν.support_mem_ae] with s hs
    exact hC (Set.mem_image_of_mem _ hs)
  exact (integrable_const C).mono' hc.aestronglyMeasurable hb

private theorem active_goodRadius (E : Environment) (dual : Bool) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    GoodRadius (BoundedSpectralMeasure.activeMeasure E dual) r := by
  cases dual
  · exact hr
  · exact hr.dualSpectralMeasure

/-- The literal mixed contour part equals the actual entire-remainder
integral for all row and column exponents and all four parity pairs. -/
theorem contourPart_eq_neg_remainderIntegral (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    MixedLevelKernel.contourPart E rowDual colDual t r N M x y =
      -remainderIntegral E rowDual colDual t N M x y := by
  let ν := BoundedSpectralMeasure.activeMeasure E rowDual
  have hi : ∀ᵐ s ∂ν, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), MixedLevelKernel.contourIntegrand E rowDual colDual t N M x y s u) =
      -remainderIntegrand E rowDual colDual t N M x y s := by
    filter_upwards [ν.support_mem_ae] with s hs
    have hx : ‖(s : ℂ)‖ < r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (active_goodRadius E rowDual hr).2 s hs
    have he : (fun u => MixedLevelKernel.contourIntegrand E rowDual colDual t N M x y s u) =
        fun u => (spectralFactor E rowDual t x s * (s : ℂ)^N) *
          (columnFunction E colDual t y u / (u^M * ((s : ℂ)-u))) := by
      ext u
      dsimp [MixedLevelKernel.contourIntegrand, columnFunction]
      ring
    rw [he, circleIntegral.integral_const_mul]
    calc
      _ = (spectralFactor E rowDual t x s * (s : ℂ)^N) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∮ u in C(0,r), columnFunction E colDual t y u / (u^M * ((s : ℂ)-u)))) := by ring
      _ = _ := by
        rw [cauchy_remainder (differentiable_columnFunction E colDual t y) M hx]
        exact mul_neg _ _
  unfold MixedLevelKernel.contourPart
  rw [MixedLevelKernel.contourIntegrand_swap E rowDual colDual t N M x y hr, ← integral_const_mul,
    integral_congr_ae hi, integral_neg]
  rfl

/-- All-sector representation of the actual literal source kernel. Its
vertical-order correction is retained exactly as defined in the source. -/
theorem kernel_eq_remainderIntegral (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      -remainderIntegral E n.isDual m.isDual t n.second m.second x y +
        if m.height ≤ n.height then
          MixedLevelKernel.crossIntegral E n.isDual m.isDual (n.second-m.second) x y else 0 := by
  rw [MixedLevelKernel.kernel_eq_contourPart,
    contourPart_eq_neg_remainderIntegral E n.isDual m.isDual t n.second m.second x y hr]

/-- In the larger-column-power sector, the literal
vertical correction vanishes and the kernel is the negative remainder integral. -/
theorem kernel_higher_column_eq (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    (hNM : n.second < m.second) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      -remainderIntegral E n.isDual m.isDual t n.second m.second x y := by
  have horder : ¬ m.height ≤ n.height := by
    intro h
    exact (not_lt_of_ge (MixedLevelKernel.second_le_of_height_le n m h)) hNM
  rw [kernel_eq_remainderIntegral E n m t x y hr]
  simp only [horder, ite_false, add_zero]

/-- Radius independence of the literal source kernel for every pair of
levels, with no exponent restriction and no removed spectral atom. -/
theorem kernel_radius_independent (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    {r s : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hs : GoodRadius (BoundedSpectralMeasure.measure E) s) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      KM.kernel E.rates (BoundedSpectralMeasure.measure E) t s (n,x) (m,y) := by
  rw [kernel_eq_remainderIntegral E n m t x y hr, kernel_eq_remainderIntegral E n m t x y hs]

end KM.TaylorKernelRemainder
