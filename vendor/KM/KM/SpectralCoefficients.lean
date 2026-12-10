module

public import KM.UniformSpectralExpansion
public import KM.PolynomialBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

                                                                  
                                                              

                                                                            
                                                                            
                                                                          
                                                    
                                                                         
                                                                           
                                                                          
                                                                          
                                                                            
                                                                           
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM.SpectralCoefficients
open BoundedPaths

/-- Finite Taylor convolution for exp(tz)Q_k(z), in ascending monomial order. -/
def dualCoeff (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (j + 1), t ^ (j - ℓ) / ((j - ℓ).factorial : ℝ) * (Q E.rates dual k).coeff ℓ

/-- Actual spectral coefficient of exp(−tu)p(u), with the constructed active
measure and the source symmetrizing weight. -/
def moment (E : Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  weight (activeRates E.rates dual) k *
    ∫ u, Real.exp (-t * u) * p.eval u * (Q E.rates dual k).eval u
      ∂BoundedSpectralMeasure.activeMeasure E dual

private theorem eval_as_sum (p : Polynomial ℂ) :
    (fun z => p.eval z) = fun z => ∑ ℓ ∈ p.support, p.coeff ℓ * z ^ ℓ := by
  ext z
  rw [eval_eq_sum, Polynomial.sum_def]

private theorem polynomial_contDiff (p : Polynomial ℂ) : ContDiff ℂ ⊤ (fun z => p.eval z) := by
  rw [eval_as_sum]
  fun_prop

private theorem iteratedDeriv_polynomial (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) = fun z => (derivative^[n] p).eval z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun z => Polynomial.deriv _

private theorem iteratedDeriv_polynomial_zero (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 = (n.factorial : ℂ) * p.coeff n := by
  rw [iteratedDeriv_polynomial]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]

private theorem normalized_iteratedDeriv_exp_polynomial (p : Polynomial ℂ) (t : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z => p.eval z * Complex.exp (t * z)) 0 / (j.factorial : ℂ) =
      ∑ ℓ ∈ Finset.range (j + 1), t ^ (j - ℓ) / ((j - ℓ).factorial : ℂ) * p.coeff ℓ := by
  have hd := iteratedDeriv_fun_mul (n := j) (x := (0 : ℂ))
    (f := fun z => p.eval z) (g := fun z => Complex.exp (t * z))
    ((polynomial_contDiff p).of_le (by simp)).contDiffAt (by fun_prop)
  simp only [iteratedDeriv_polynomial_zero, iteratedDeriv_cexp_const_mul,
    mul_zero, Complex.exp_zero, mul_one] at hd
  rw [hd, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hℓj : ℓ ≤ j := by simpa using (Finset.mem_range.mp hℓ)
  have hc : (j.choose ℓ : ℂ) * (ℓ.factorial : ℂ) * ((j - ℓ).factorial : ℂ) = (j.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hℓj
  have hratio : (j.choose ℓ : ℂ) * (ℓ.factorial : ℂ) / (j.factorial : ℂ) =
      1 / ((j - ℓ).factorial : ℂ) := by
    apply (div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero j)
      (by exact_mod_cast Nat.factorial_ne_zero (j - ℓ))).2
    simpa only [one_mul] using hc
  calc
    _ = ((j.choose ℓ : ℂ) * (ℓ.factorial : ℂ) / (j.factorial : ℂ)) *
        t ^ (j - ℓ) * p.coeff ℓ := by ring
    _ = _ := by rw [hratio]; ring

/-- Cauchy extraction of the genuine finite Taylor convolution of an
exponential and a complex polynomial, on any positive-radius circle. -/
theorem contour_exp_polynomial (p : Polynomial ℂ) (t : ℂ) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(0, r), Complex.exp (t * z) * p.eval z / z ^ (j + 1)) =
      ∑ ℓ ∈ Finset.range (j + 1), t ^ (j - ℓ) / ((j - ℓ).factorial : ℂ) * p.coeff ℓ := by
  have hd : DifferentiableOn ℂ (fun z => p.eval z * Complex.exp (t * z)) (Metric.closedBall 0 r) :=
    ((polynomial_contDiff p).differentiable (by simp)).mul (by fun_prop) |>.differentiableOn
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr j
  simp only [sub_zero, smul_eq_mul] at hc
  have heq : (fun z => Complex.exp (t * z) * p.eval z / z ^ (j + 1)) =
      (fun z => (1 / z ^ (j + 1)) * (p.eval z * Complex.exp (t * z))) := by
    ext z; ring
  rw [heq, hc]
  calc
    _ = iteratedDeriv j (fun z => p.eval z * Complex.exp (t * z)) 0 / (j.factorial : ℂ) := by
      field_simp [Complex.two_pi_I_ne_zero]
    _ = _ := normalized_iteratedDeriv_exp_polynomial p t j

/-- Actual normalized circle coefficient functional. -/
def coefficientContour (j : ℕ) (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, r), f z / z ^ (j + 1)

/-- The source dual coefficient is exactly its actual exponential-polynomial
circle integral, with positive radius and ascending monomial convention. -/
theorem contour_exp_polyValue (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    coefficientContour j r (fun z => Complex.exp ((t : ℂ) * z) * polyValue E.rates dual k z) =
      (dualCoeff E dual t j k : ℂ) := by
  have h := contour_exp_polynomial ((Q E.rates dual k).map (algebraMap ℝ ℂ)) (t : ℂ) j hr
  simp only [← eval₂_eq_eval_map, coeff_map] at h
  change coefficientContour j r (fun z => Complex.exp ((t : ℂ) * z) * polyValue E.rates dual k z) =
    ∑ ℓ ∈ Finset.range (j + 1), (t : ℂ) ^ (j - ℓ) / ((j - ℓ).factorial : ℂ) *
      ((Q E.rates dual k).coeff ℓ : ℂ) at h
  simpa only [dualCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast] using h

/-- The same coefficient functional extracts the actual coefficient of a
polynomial without an exponential factor. -/
theorem contour_polynomial_coeff (p : Polynomial ℂ) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    coefficientContour j r (fun z => p.eval z) = p.coeff j := by
  have h := contour_exp_polynomial p 0 j hr
  simp only [zero_mul, Complex.exp_zero, one_mul] at h
  change coefficientContour j r (fun z => p.eval z) = _ at h
  rw [h, Finset.sum_eq_single j]
  · simp
  · intro ℓ hℓ hne
    have hp : 0 < j - ℓ := by have := Finset.mem_range.mp hℓ; omega
    simp [zero_pow (ne_of_gt hp)]
  · simp

/-- Compactness of the actually constructed measure makes every continuous
real function integrable on its support. -/
theorem integrable_continuous_active (E : Environment) (dual : Bool) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (BoundedSpectralMeasure.activeMeasure E dual) := by
  let : IsProbabilityMeasure (BoundedSpectralMeasure.activeMeasure E dual) :=
    (BoundedSpectralMeasure.active_specification E dual).1
  obtain ⟨B, hB⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual).bddAbove_image
    hf.norm.continuousOn
  have hb : ∀ᵐ u ∂BoundedSpectralMeasure.activeMeasure E dual, ‖f u‖ ≤ B := by
    filter_upwards [(BoundedSpectralMeasure.activeMeasure E dual).support_mem_ae] with u hu
    exact hB (Set.mem_image_of_mem _ hu)
  have h := (integrable_const (1 : ℝ)).bdd_mul hf.aestronglyMeasurable hb
  simpa only [mul_one] using h

theorem integrable_moment (E : Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    Integrable (fun u => Real.exp (-t * u) * p.eval u * (Q E.rates dual k).eval u)
      (BoundedSpectralMeasure.activeMeasure E dual) :=
  integrable_continuous_active E dual (by fun_prop)

@[simp] theorem moment_zero (E : Environment) (dual : Bool) (t : ℝ) (k : ℕ) :
    moment E dual t 0 k = 0 := by simp [moment]

theorem moment_add (E : Environment) (dual : Bool) (t : ℝ) (p q : Polynomial ℝ) (k : ℕ) :
    moment E dual t (p + q) k = moment E dual t p k + moment E dual t q k := by
  simp only [moment, eval_add, mul_add, add_mul]
  rw [integral_add (integrable_moment E dual t p k) (integrable_moment E dual t q k), mul_add]

theorem moment_smul (E : Environment) (dual : Bool) (t a : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    moment E dual t (a • p) k = a * moment E dual t p k := by
  simp only [moment, eval_smul, smul_eq_mul]
  have he : (fun u => Real.exp (-t * u) * (a * p.eval u) * (Q E.rates dual k).eval u) =
      (fun u => a * (Real.exp (-t * u) * p.eval u * (Q E.rates dual k).eval u)) := by
    ext u; ring
  rw [he, integral_const_mul]
  ring

/-- Actual polynomial spectral expansion obtained by finite expansion in the
checked recurrence basis, without assuming a completeness package. -/
theorem spectral_polynomial_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (z : ℂ) :
    HasSum (fun k : ℕ => (moment E dual t p k : ℂ) * polyValue E.rates dual k z)
      (Complex.exp (-(t : ℂ) * z) * p.eval₂ (algebraMap ℝ ℂ) z) := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis E.rates E.positive dual)) := by
    rw [(PolynomialBasis.basis E.rates E.positive dual).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, rfl⟩ := hq
    simpa only [PolynomialBasis.basis_apply, moment, polyValue] using
      UniformSpectralExpansion.spectral_polyValue_hasSum E dual t ht i z
  | zero => simpa only [moment_zero, Complex.ofReal_zero, zero_mul, eval₂_zero, mul_zero] using hasSum_zero
  | add p q hp hq ihp ihq =>
    simpa only [moment_add, Complex.ofReal_add, add_mul, eval₂_add, mul_add] using ihp.add ihq
  | smul a p hp ih =>
    convert ih.mul_left (a : ℂ) using 1
    · ext k; rw [moment_smul, Complex.ofReal_mul]; ring
    · rw [eval₂_smul]
      change Complex.exp (-(t : ℂ) * z) * ((a : ℂ) * p.eval₂ (algebraMap ℝ ℂ) z) =
        (a : ℂ) * (Complex.exp (-(t : ℂ) * z) * p.eval₂ (algebraMap ℝ ℂ) z)
      ring

private theorem coefficientContour_const_mul (j : ℕ) (r : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    coefficientContour j r (fun z => a * f z) = a * coefficientContour j r f := by
  unfold coefficientContour
  simp_rw [mul_div_assoc]
  rw [circleIntegral.integral_const_mul]
  ring

/-- A summable uniform bound on a circle justifies applying the actual
coefficient contour functional to an unordered convergent series. -/
theorem coefficientContour_hasSum {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {M : ℕ → ℝ}
    (j : ℕ) {r : ℝ} (hr : 0 < r) (hF : ∀ k, Continuous (F k))
    (hM : Summable M) (hbound : ∀ k z, z ∈ Metric.sphere (0 : ℂ) r → ‖F k z‖ ≤ M k)
    (hsum : ∀ z ∈ Metric.sphere (0 : ℂ) r, HasSum (fun k => F k z) (g z)) :
    HasSum (fun k => coefficientContour j r (F k)) (coefficientContour j r g) := by
  have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero, abs_of_pos hr]
    exact hr.ne'
  have hc (k : ℕ) : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ •
      (F k (circleMap 0 r θ) / (circleMap 0 r θ)^(j+1))) := by
    rw [funext (deriv_circleMap 0 r)]
    have hd : Continuous (fun θ : ℝ => circleMap 0 r θ * Complex.I) := by fun_prop
    exact hd.smul ((hF k).comp (continuous_circleMap 0 r) |>.div
      ((continuous_circleMap 0 r).pow _) (fun θ => pow_ne_zero _ (hnz θ)))
  have hh := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := fun k θ => deriv (circleMap 0 r) θ •
      (F k (circleMap 0 r θ) / (circleMap 0 r θ)^(j+1)))
    (f := fun θ => deriv (circleMap 0 r) θ •
      (g (circleMap 0 r θ) / (circleMap 0 r θ)^(j+1)))
    (fun k _ => (r / r^(j+1)) * M k) (fun k => (hc k).aestronglyMeasurable)
    (by
      intro k
      exact Filter.Eventually.of_forall fun θ hθ => by
        rw [norm_smul, norm_div, norm_pow, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
          norm_circleMap_zero, abs_of_pos hr]
        calc
          _ ≤ r * (M k / r^(j+1)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hbound k _ (circleMap_mem_sphere _ hr.le _))
              (pow_nonneg hr.le _)) hr.le
          _ = _ := by ring)
    (Filter.Eventually.of_forall fun θ hθ => hM.mul_left _)
    (by simpa only [tsum_mul_left] using (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => (r / r^(j+1)) * ∑' k, M k) volume 0 (2 * Real.pi)))
    (by
      exact Filter.Eventually.of_forall fun θ hθ => by
        convert (hsum (circleMap 0 r θ) (circleMap_mem_sphere _ hr.le _)).mul_left
          (deriv (circleMap 0 r) θ / (circleMap 0 r θ)^(j+1)) using 1
        · ext k; simp only [smul_eq_mul]; ring
        · simp only [smul_eq_mul]; ring)
  exact hh.mul_left _

/-- Exact coefficient extraction from the actual transition expansion.
The contour interchange is an unordered HasSum justified by a summable
unit-circle majorant, not merely by convergence of ordered partial sums. -/
theorem transition_dualCoeff_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i j : ℕ) :
    HasSum (fun k => transition E.rates dual t (liveSite E i) (liveSite E k) * dualCoeff E dual t j k)
      ((Q E.rates dual i).coeff j) := by
  let F : ℕ → ℂ → ℂ := fun k z =>
    (transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) *
      (Complex.exp ((t : ℂ) * z) * polyValue E.rates dual k z)
  let M : ℕ → ℝ := fun k => Real.exp t *
    (transition E.rates dual t (liveSite E i) (liveSite E k) * (Q E.rates dual k).eval (-1))
  have hp (k : ℕ) : 0 ≤ transition E.rates dual t (liveSite E i) (liveSite E k) := ENNReal.toReal_nonneg
  have hcont (k : ℕ) : Continuous (F k) := by
    have hq : Continuous (fun z => polyValue E.rates dual k z) := by
      simpa only [polyValue, eval₂_eq_eval_map] using
        ((Q E.rates dual k).map (algebraMap ℝ ℂ)).continuous
    exact continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).mul hq)
  have hM : Summable M := by
    simpa only [M, mul_one] using
      (UniformSpectralExpansion.transition_Q_neg_hasSum E dual t ht i (r := 1) zero_le_one).summable.mul_left
        (Real.exp t)
  have hbound (k : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖F k z‖ ≤ M k := by
    have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have he : ‖Complex.exp ((t : ℂ) * z)‖ ≤ Real.exp t := by
      calc
        _ ≤ Real.exp ‖(t : ℂ) * z‖ := Complex.norm_exp_le_exp_norm _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hz', mul_one]
    have hq := PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual k z
    rw [hz'] at hq
    dsimp only [F, M]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp k)]
    calc
      _ ≤ transition E.rates dual t (liveSite E i) (liveSite E k) *
          (Real.exp t * (Q E.rates dual k).eval (-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hq (norm_nonneg _) (Real.exp_pos _).le) (hp k)
      _ = _ := by ring
  have hsum (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
      HasSum (fun k => F k z) (polyValue E.rates dual i z) := by
    convert (UniformSpectralExpansion.transition_polyValue_hasSum E dual t ht i z).mul_left
      (Complex.exp ((t : ℂ) * z)) using 1
    · ext k; dsimp only [F]; ring
    · rw [← mul_assoc, ← Complex.exp_add]
      simp only [show (t : ℂ) * z + (-(t : ℂ) * z) = 0 by ring, Complex.exp_zero, one_mul]
  have h := coefficientContour_hasSum j (by norm_num : (0 : ℝ) < 1) hcont hM hbound hsum
  have hg := contour_polynomial_coeff ((Q E.rates dual i).map (algebraMap ℝ ℂ)) j
    (by norm_num : (0 : ℝ) < 1)
  simp only [← eval₂_eq_eval_map, coeff_map] at hg
  change coefficientContour j 1 (fun z => polyValue E.rates dual i z) =
    ((Q E.rates dual i).coeff j : ℂ) at hg
  simp only [F, coefficientContour_const_mul, contour_exp_polyValue E dual t j _ (by norm_num : (0 : ℝ) < 1),
    hg, ← Complex.ofReal_mul] at h
  exact Complex.hasSum_ofReal.mp h

/-- Actual biorthogonality of the spectral moments and the finite Taylor
coefficient functionals, proved by contour extraction and finite expansion
in the genuine recurrence basis. -/
theorem moment_dualCoeff_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (j : ℕ) :
    HasSum (fun k => moment E dual t p k * dualCoeff E dual t j k) (p.coeff j) := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis E.rates E.positive dual)) := by
    rw [(PolynomialBasis.basis E.rates E.positive dual).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, rfl⟩ := hq
    simpa only [PolynomialBasis.basis_apply, moment,
      BoundedSpectralMeasure.transition_eq_integral E dual t ht] using
        transition_dualCoeff_hasSum E dual t ht i j
  | zero => simpa only [moment_zero, zero_mul, coeff_zero] using hasSum_zero
  | add p q hp hq ihp ihq =>
    simpa only [moment_add, add_mul, coeff_add] using ihp.add ihq
  | smul a p hp ih =>
    simpa only [moment_smul, coeff_smul, smul_eq_mul, mul_assoc] using ih.mul_left a

/-- Complex-valued form of the same actual coefficient identity. -/
theorem moment_dualCoeff_complex_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (j : ℕ) :
    HasSum (fun k => (moment E dual t p k : ℂ) * (dualCoeff E dual t j k : ℂ)) (p.coeff j : ℂ) := by
  simpa only [Complex.ofReal_mul] using
    Complex.hasSum_ofReal.mpr (moment_dualCoeff_hasSum E dual t ht p j)

/-- Ascending-monomial Gram identity, with no sign or birth-rate convention
silently absorbed into the coefficients. -/
theorem monomial_dualCoeff_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (a j : ℕ) :
    HasSum (fun k => moment E dual t (X ^ a) k * dualCoeff E dual t j k)
      (if a = j then 1 else 0) := by
  simpa only [coeff_X_pow, eq_comm] using moment_dualCoeff_hasSum E dual t ht (X ^ a) j

end KM.SpectralCoefficients
