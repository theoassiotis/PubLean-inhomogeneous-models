module

public import KM.SameLevelKernel

                                                                       
                                                                        
                                                                           
                                  

                                                                           
                                                                              
                                                                            
                                                                             
                                                                      
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology
namespace KM.MixedLevelKernel
open BoundedPaths SpectralCoefficients SameLevelKernel

/-- Actual mixed-parity integrand after the exponential denominator rewrite. -/
def contourIntegrand (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) (s : ℝ) (u : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * u) * polyValue E.rates colDual y u *
    spectralFactor E rowDual t x s * (s : ℂ)^N / (u^M * ((s : ℂ)-u))

/-- Actual normalized mixed contour part of the literal kernel. -/
def contourPart (E : Environment) (rowDual colDual : Bool) (t r : ℝ) (N M x y : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ u in C(0,r), ∫ s, contourIntegrand E rowDual colDual t N M x y s u
      ∂BoundedSpectralMeasure.activeMeasure E rowDual

/-- Actual mixed polynomial correction on the source row measure. -/
def crossIntegral (E : Environment) (rowDual colDual : Bool) (d x y : ℕ) : ℂ :=
  ∫ s, (((weight (activeRates E.rates rowDual) x : ℝ) : ℂ) * polyValue E.rates rowDual x (s : ℂ) *
    (s : ℂ)^d * polyValue E.rates colDual y (s : ℂ)) ∂BoundedSpectralMeasure.activeMeasure E rowDual

/-- Finite ascending-monomial mixed-parity spectral sum. -/
def finiteSum (E : Environment) (rowDual colDual : Bool) (t : ℝ) (N M x y : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, moment E rowDual t (X ^ (N - M + j)) x * dualCoeff E colDual t j y

private theorem active_goodRadius (E : Environment) (dual : Bool) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    GoodRadius (BoundedSpectralMeasure.activeMeasure E dual) r := by
  cases dual
  · exact hr
  · exact hr.dualSpectralMeasure

private theorem circle_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_circleMap_zero, abs_of_pos hr]
  exact hr.ne'

/-- Actual compact Fubini for the mixed row/column parity integrand. -/
theorem contourIntegrand_swap (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    (∮ u in C(0,r), ∫ s, contourIntegrand E rowDual colDual t N M x y s u
      ∂BoundedSpectralMeasure.activeMeasure E rowDual) =
    ∫ s, (∮ u in C(0,r), contourIntegrand E rowDual colDual t N M x y s u)
      ∂BoundedSpectralMeasure.activeMeasure E rowDual := by
  let ν := BoundedSpectralMeasure.activeMeasure E rowDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E rowDual).1
  have hrν := active_goodRadius E rowDual hr
  let num : ℝ × ℝ → ℂ := fun p => deriv (circleMap 0 r) p.1 *
    (Complex.exp ((t : ℂ) * circleMap 0 r p.1) * polyValue E.rates colDual y (circleMap 0 r p.1) *
      spectralFactor E rowDual t x p.2 * (p.2 : ℂ)^N)
  let den : ℝ × ℝ → ℂ := fun p => (circleMap 0 r p.1)^M * ((p.2 : ℂ) - circleMap 0 r p.1)
  have hn : Continuous num := by
    dsimp [num,spectralFactor]
    simp_rw [deriv_circleMap, polyValue, eval₂_eq_eval_map]
    fun_prop
  have hd : Continuous den := by dsimp [den]; fun_prop
  have heq : (fun p : ℝ × ℝ => deriv (circleMap 0 r) p.1 •
      contourIntegrand E rowDual colDual t N M x y p.2 (circleMap 0 r p.1)) = fun p => num p / den p := by
    ext p
    dsimp [num,den,contourIntegrand]
    ring
  apply circle_integral_swap (BoundedSpectralMeasure.isCompact_support_activeMeasure E rowDual)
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

private theorem spectralFactor_cancel (E : Environment) (rowDual colDual : Bool) (t : ℝ) (x y : ℕ) (s : ℝ) :
    spectralFactor E rowDual t x s *
      (Complex.exp ((t : ℂ) * s) * polyValue E.rates colDual y (s : ℂ)) =
      ((weight (activeRates E.rates rowDual) x : ℝ) : ℂ) *
        polyValue E.rates rowDual x (s : ℂ) * polyValue E.rates colDual y (s : ℂ) := by
  have he : Complex.exp (-(t : ℂ) * s) * Complex.exp ((t : ℂ) * s) = 1 := by
    rw [← Complex.exp_add]
    simp only [show -(t : ℂ) * (s : ℂ) + (t : ℂ) * s = 0 by ring, Complex.exp_zero]
  unfold spectralFactor
  calc
    _ = ((((weight (activeRates E.rates rowDual) x : ℝ) : ℂ) * polyValue E.rates rowDual x (s : ℂ)) *
      polyValue E.rates colDual y (s : ℂ)) *
      (Complex.exp (-(t : ℂ) * s) * Complex.exp ((t : ℂ) * s)) := by ring
    _ = _ := by rw [he, mul_one]

/-- Cauchy decomposition for all four parities when the row power is no
smaller than the column power. No division by the spectral coordinate occurs. -/
theorem contourPart_eq_finiteSum_sub_cross (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) (hMN : M ≤ N) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    contourPart E rowDual colDual t r N M x y =
      (finiteSum E rowDual colDual t N M x y : ℂ) - crossIntegral E rowDual colDual (N-M) x y := by
  let ν := BoundedSpectralMeasure.activeMeasure E rowDual
  let P : ℝ → ℂ := fun s => (((weight (activeRates E.rates rowDual) x : ℝ) : ℂ) *
    polyValue E.rates rowDual x (s : ℂ) * (s : ℂ)^(N-M) * polyValue E.rates colDual y (s : ℂ))
  have hP : Integrable P ν := integrable_continuous_complex E rowDual (by
    dsimp only [P]; simp_rw [polyValue, eval₂_eq_eval_map]; fun_prop)
  have hj (j : ℕ) : Integrable (fun s => spectralFactor E rowDual t x s * (s : ℂ)^(N-M+j) *
      (dualCoeff E colDual t j y : ℂ)) ν := integrable_continuous_complex E rowDual (by
    unfold spectralFactor; simp_rw [polyValue, eval₂_eq_eval_map]; fun_prop)
  have hs : Integrable (fun s => ∑ j ∈ Finset.range M,
      spectralFactor E rowDual t x s * (s : ℂ)^(N-M+j) * (dualCoeff E colDual t j y : ℂ)) ν :=
    integrable_finsetSum _ (fun j hj' => hj j)
  have hi : ∀ᵐ s ∂ν, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ u in C(0,r), contourIntegrand E rowDual colDual t N M x y s u) =
        -P s + ∑ j ∈ Finset.range M, spectralFactor E rowDual t x s * (s : ℂ)^(N-M+j) *
          (dualCoeff E colDual t j y : ℂ) := by
    filter_upwards [ν.support_mem_ae] with s hs
    have hx : ‖(s : ℂ)‖ < r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (active_goodRadius E rowDual hr).2 s hs
    have he : (fun u => contourIntegrand E rowDual colDual t N M x y s u) =
        (fun u => (spectralFactor E rowDual t x s * (s : ℂ)^(N-M)) *
          (Complex.exp ((t : ℂ) * u) * polyValue E.rates colDual y u * (s : ℂ)^M /
            (u^M * ((s : ℂ)-u)))) := by
      ext u
      dsimp [contourIntegrand]
      conv_lhs => rw [show N = N-M+M by omega, pow_add]
      ring
    rw [he, circleIntegral.integral_const_mul]
    calc
      _ = (spectralFactor E rowDual t x s * (s : ℂ)^(N-M)) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ u in C(0,r), Complex.exp ((t : ℂ) * u) * polyValue E.rates colDual y u * (s : ℂ)^M /
            (u^M * ((s : ℂ)-u)))) := by ring
      _ = _ := by
        rw [cauchy_power_exp_polyValue E colDual t y M hx, mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_neg]
          have hc := spectralFactor_cancel E rowDual colDual t x y s
          dsimp only [P]
          linear_combination -(s : ℂ)^(N-M) * hc
        · apply Finset.sum_congr rfl
          intro j hj'
          rw [pow_add]
          ring
  unfold contourPart
  rw [contourIntegrand_swap E rowDual colDual t N M x y hr, ← integral_const_mul, integral_congr_ae hi]
  have hneg : Integrable (fun s => -P s) ν := hP.neg
  rw [integral_add hneg hs, integral_neg, integral_finsetSum _ (fun j hj' => hj j)]
  simp only [ν]
  simp_rw [integral_mul_const, integral_spectralFactor_pow]
  simp only [finiteSum, Complex.ofReal_sum, Complex.ofReal_mul, crossIntegral]
  change -_ + _ = _ - _
  ring

private theorem source_integrand_eq (E : Environment) (rowDual colDual : Bool) (t : ℝ)
    (N M x y : ℕ) (s : ℝ) (u : ℂ) :
    polyValue E.rates colDual y u *
      (((weight (activeRates E.rates rowDual) x : ℝ) : ℂ) * polyValue E.rates rowDual x (s : ℂ)) *
      ((s : ℂ)^N / u^M) *
      (Complex.exp (-(t : ℂ) * s) / (((s : ℂ)-u) * Complex.exp (-(t : ℂ)*u))) =
      contourIntegrand E rowDual colDual t N M x y s u := by
  have he : (Complex.exp (-(t : ℂ)*u))⁻¹ = Complex.exp ((t : ℂ)*u) := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  unfold contourIntegrand spectralFactor
  simp only [div_eq_mul_inv, mul_inv_rev, he]
  ring

private theorem rowMeasure_eq_active (E : Environment) (l : Level) :
    rowMeasure E.rates (BoundedSpectralMeasure.measure E) l =
      BoundedSpectralMeasure.activeMeasure E l.isDual := by
  cases l <;> rfl

private theorem barP_eq_active (R : Rates) (l : Level) (x : ℕ) (z : ℂ) :
    barP R l x z = ((weight (activeRates R l.isDual) x : ℝ) : ℂ) * polyValue R l.isDual x z := by
  cases l <;> rfl

/-- Algebraic identification with the exact literal source integrand and
its actual vertical-order correction term. -/
theorem kernel_eq_contourPart (E : Environment) (n m : Level) (t r : ℝ) (x y : ℕ) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      contourPart E n.isDual m.isDual t r n.second m.second x y +
        if m.height ≤ n.height then crossIntegral E n.isDual m.isDual (n.second-m.second) x y else 0 := by
  unfold KM.kernel
  dsimp only
  simp only [rowMeasure_eq_active, barP_eq_active, tildeP]
  simp_rw [source_integrand_eq]
  rfl

/-- All four parity combinations in the row-power≥column-power sector of
the literal source kernel. The residual correction is kept explicitly,
including the opposite-order adjacent equal-power case. -/
theorem kernel_eq_finiteSum_add_residual (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    (hMN : m.second ≤ n.second) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      (finiteSum E n.isDual m.isDual t n.second m.second x y : ℂ) +
        ((if m.height ≤ n.height then (1 : ℂ) else 0) - 1) *
          crossIntegral E n.isDual m.isDual (n.second-m.second) x y := by
  rw [kernel_eq_contourPart, contourPart_eq_finiteSum_sub_cross E n.isDual m.isDual t
    n.second m.second x y hMN hr]
  split_ifs <;> ring

/-- The actual row exponent is monotone in the source vertical ordering. -/
theorem second_le_of_height_le (n m : Level) (h : m.height ≤ n.height) : m.second ≤ n.second := by
  cases n <;> cases m <;> dsimp [Level.height, Level.second] at h ⊢ <;> omega

/-- For downward or equal vertical order the Cauchy term cancels the literal
plus correction, leaving precisely the finite mixed spectral sum. -/
theorem kernel_down_eq_finiteSum (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    (horder : m.height ≤ n.height) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      (finiteSum E n.isDual m.isDual t n.second m.second x y : ℂ) := by
  rw [kernel_eq_finiteSum_add_residual E n m t x y (second_le_of_height_le n m horder) hr]
  simp only [ite_eq_left horder, sub_self, zero_mul, add_zero]

/-- The opposite-order adjacent pair has equal powers and retains its
negative mixed spectral correction, exactly as the literal kernel requires. -/
theorem kernel_adjacent_up_eq (E : Environment) (n : ℕ) (t : ℝ) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.original n,x) (.dual n,y) =
      (finiteSum E false true t (n+1) (n+1) x y : ℂ) - crossIntegral E false true 0 x y := by
  have h := kernel_eq_finiteSum_add_residual E (.original n) (.dual n) t x y (by rfl) hr
  simpa only [Level.isDual, Level.second, Level.height, Nat.sub_self,
    show ¬ (2*n+1 ≤ 2*n) by omega, ite_false, zero_sub, zero_add, neg_mul, one_mul, sub_eq_add_neg] using h

/-- Contour-radius independence throughout the proved mixed-power sector. -/
theorem kernel_radius_independent (E : Environment) (n m : Level) (t : ℝ) (x y : ℕ)
    (hMN : m.second ≤ n.second) {r s : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hs : GoodRadius (BoundedSpectralMeasure.measure E) s) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (n,x) (m,y) =
      KM.kernel E.rates (BoundedSpectralMeasure.measure E) t s (n,x) (m,y) := by
  rw [kernel_eq_finiteSum_add_residual E n m t x y hMN hr,
    kernel_eq_finiteSum_add_residual E n m t x y hMN hs]

end KM.MixedLevelKernel
