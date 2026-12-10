module

public import KM.TaylorKernelRemainder
public import KM.SpectralCoefficientDecay
public import KM.BackwardMomentPropagation
public import Mathlib.Analysis.Complex.TaylorSeries

                                                                         
                                                                          
                                                                      
                                                            

                                                                    
                                                                         
                                                                      
                                                                            
                                                                    
                                                                       
                                                                            
                                                                           
                                                                            
                                                                         
                                                                                
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology
namespace KM.HeatRemainderExpansion
open BoundedPaths SpectralTransition UniformSpectralExpansion

/-- The entire function expressed in the actual holding multiplier. -/
def holdingFunction (E : Environment) (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  f ((E.clock : ℂ) * (1-v))

/-- Actual Taylor coefficients in the holding variable. -/
def holdingCoefficient (E : Environment) (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n (holdingFunction E f) 0

theorem differentiable_holdingFunction (E : Environment) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (holdingFunction E f) :=
  hf.comp (by fun_prop)

theorem holdingTaylor_hasSum (E : Environment) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (v : ℂ) :
    HasSum (fun n => holdingCoefficient E f n * v^n) (holdingFunction E f v) := by
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_holdingFunction E hf) 0 v
  simpa only [holdingCoefficient, sub_zero, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h

/-- Every finite holding-radius has a genuine summable Taylor norm majorant. -/
theorem holdingCoefficient_norm_summable (E : Environment) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun n => ‖holdingCoefficient E f n‖ * C^n) := by
  have h := (holdingTaylor_hasSum E hf (C : ℂ)).summable.norm
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using h

theorem holdingTaylor_at_spectral (E : Environment) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => holdingCoefficient E f n * (1-z/(E.clock : ℂ))^n) (f z) := by
  have h := holdingTaylor_hasSum E hf (1-z/(E.clock : ℂ))
  have he : (E.clock : ℂ) * (1-(1-z/(E.clock : ℂ))) = z := by
    field_simp [Complex.ofReal_ne_zero.mpr E.clock_pos.ne']
    ring
  simpa only [holdingFunction, he] using h

private theorem integrable_continuous_complex (E : Environment) (dual : Bool) {f : ℝ → ℂ}
    (hf : Continuous f) : Integrable f (BoundedSpectralMeasure.activeMeasure E dual) := by
  let : IsProbabilityMeasure (BoundedSpectralMeasure.activeMeasure E dual) :=
    (BoundedSpectralMeasure.active_specification E dual).1
  obtain ⟨C,hC⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual).bddAbove_image
    hf.norm.continuousOn
  have hb : ∀ᵐ u ∂BoundedSpectralMeasure.activeMeasure E dual, ‖f u‖ ≤ C := by
    filter_upwards [(BoundedSpectralMeasure.activeMeasure E dual).support_mem_ae] with u hu
    exact hC (Set.mem_image_of_mem _ hu)
  exact (integrable_const C).mono' hf.aestronglyMeasurable hb

/-- Actual entire functional calculus for a matrix element of the holding
operator, justified by dominated integration of its scalar Taylor series. -/
theorem holdingCoefficient_matrixPower_hasSum (E : Environment) (dual : Bool)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (i k : ℕ) :
    HasSum (fun m => holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m (some i) (some k) : ℂ))
      (((weight (activeRates E.rates dual) k : ℝ) : ℂ) *
        ∫ u, f (u : ℂ) * (((Q E.rates dual i).eval u * (Q E.rates dual k).eval u : ℝ) : ℂ)
          ∂BoundedSpectralMeasure.activeMeasure E dual) := by
  let ν := BoundedSpectralMeasure.activeMeasure E dual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E dual).1
  obtain ⟨C,hC,hb⟩ := exists_multiplier_bound E (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual)
  let q : ℝ → ℝ := fun u => (Q E.rates dual i).eval u * (Q E.rates dual k).eval u
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hs := holdingCoefficient_norm_summable E hf hC
  let F : ℕ → ℝ → ℂ := fun m u => holdingCoefficient E f m * (((1-u/E.clock)^m * q u : ℝ) : ℂ)
  have hm (m : ℕ) : AEStronglyMeasurable (F m) ν := by
    apply Continuous.aestronglyMeasurable
    dsimp [F]
    fun_prop
  have hbound (m : ℕ) : ∀ᵐ u ∂ν, ‖F m u‖ ≤
      (‖holdingCoefficient E f m‖ * C^m) * ‖q u‖ := by
    filter_upwards [hb] with u hu
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, norm_mul, norm_pow]
    calc
      _ ≤ ‖holdingCoefficient E f m‖ * (C^m * ‖q u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hu m) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hi := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := ν) (F := F)
    (f := fun u => f (u : ℂ) * (q u : ℂ))
    (fun m u => (‖holdingCoefficient E f m‖ * C^m) * ‖q u‖) hm hbound
    (Filter.Eventually.of_forall fun u => hs.mul_right ‖q u‖)
    (by
      simp only [tsum_mul_right]
      exact SpectralCoefficients.integrable_continuous_active E dual (continuous_const.mul hq.norm))
    (Filter.Eventually.of_forall fun u => by
      convert (holdingTaylor_at_spectral E hf (u : ℂ)).mul_right (q u : ℂ) using 1
      ext m
      simp only [F, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_div]
      ring)
  have he (m : ℕ) : (((weight (activeRates E.rates dual) k : ℝ) : ℂ) * ∫ u, F m u ∂ν) =
      holdingCoefficient E f m *
        (DetStructures.matrixPower (holding E dual) m (some i) (some k) : ℂ) := by
    rw [integral_const_mul]
    have hp := matrixPower_eq_integral E dual (BoundedSpectralMeasure.active_specification E dual)
      hC hb m (some i) k
    rw [hp, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [q_some]
    dsimp only [q]
    have heq : (∫ u, (((1-u/E.clock)^m *
        ((Q E.rates dual i).eval u * (Q E.rates dual k).eval u) : ℝ) : ℂ) ∂ν) =
        ∫ u, (((1-u/E.clock)^m * (Q E.rates dual i).eval u * (Q E.rates dual k).eval u : ℝ) : ℂ)
          ∂BoundedSpectralMeasure.activeMeasure E dual := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by simp only [mul_assoc]
    rw [heq]
    ring
  convert hi.mul_left ((weight (activeRates E.rates dual) k : ℝ) : ℂ) using 1
  exact funext fun m => (he m).symm

private theorem holding_joint_summable (E : Environment) (dual : Bool)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (i : BoundedPaths.State) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun ny : ℕ × BoundedPaths.State => ‖holdingCoefficient E f ny.1‖ *
      DetStructures.matrixPower (holding E dual) ny.1 i ny.2 * q E.rates dual ny.2 (-r)) := by
  have hq (a : BoundedPaths.State) : 0 ≤ q E.rates dual a (-r) := by
    cases a with
    | none => exact le_rfl
    | some k => exact (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual k hr).le
  apply (summable_prod_of_nonneg (fun ny => mul_nonneg
    (mul_nonneg (norm_nonneg _) ((DetStructures.matrixPower_countingProbability
      (holding_countingProbability E dual) ny.1 i).1 ny.2)) (hq ny.2))).2
  constructor
  · intro m
    simpa only [mul_assoc] using (matrixPower_q_neg_hasSum E dual m i hr).summable.mul_left
      ‖holdingCoefficient E f m‖
  · simp_rw [mul_assoc, tsum_mul_left, (matrixPower_q_neg_hasSum E dual _ i hr).tsum_eq]
    simpa only [mul_assoc] using (holdingCoefficient_norm_summable E hf
      (show 0 ≤ 1 + r/E.clock by exact add_nonneg zero_le_one (div_nonneg hr E.clock_pos.le))).mul_right (q E.rates dual i (-r))

/-- Entire functional calculus preserves the actual polynomial eigenfunction
expansion; the state/power double sum is absolutely convergent. -/
theorem holding_series_qComplex_hasSum (E : Environment) (dual : Bool)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (i : BoundedPaths.State) (z : ℂ) :
    HasSum (fun k : BoundedPaths.State => (∑' m, holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m i k : ℂ)) * qComplex E.rates dual k z)
      (f z * qComplex E.rates dual i z) := by
  let F : ℕ × BoundedPaths.State → ℂ := fun ny => holdingCoefficient E f ny.1 *
    (DetStructures.matrixPower (holding E dual) ny.1 i ny.2 : ℂ) * qComplex E.rates dual ny.2 z
  have hn (ny : ℕ × BoundedPaths.State) : ‖F ny‖ ≤ ‖holdingCoefficient E f ny.1‖ *
      DetStructures.matrixPower (holding E dual) ny.1 i ny.2 * q E.rates dual ny.2 (-‖z‖) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((DetStructures.matrixPower_countingProbability
        (holding_countingProbability E dual) ny.1 i).1 ny.2)]
    have hq : ‖qComplex E.rates dual ny.2 z‖ ≤ q E.rates dual ny.2 (-‖z‖) := by
      cases ny.2 with
      | none => simp [qComplex, q]
      | some k => exact PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual k z
    exact mul_le_mul_of_nonneg_left hq
      (mul_nonneg (norm_nonneg _) ((DetStructures.matrixPower_countingProbability
        (holding_countingProbability E dual) ny.1 i).1 ny.2))
  have hF : Summable F := (holding_joint_summable E dual hf i (norm_nonneg z)).of_norm_bounded hn
  have ht (k : BoundedPaths.State) : (∑' m, holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m i k : ℂ)) * qComplex E.rates dual k z =
      ∑' m, F (m,k) := by rw [← tsum_mul_right]
  have hr (m : ℕ) : (∑' k, F (m,k)) = holdingCoefficient E f m *
      ((1-z/(E.clock : ℂ))^m * qComplex E.rates dual i z) := by
    simp only [F, mul_assoc, tsum_mul_left, (matrixPower_qComplex_hasSum E dual m i z).tsum_eq]
  have ho := (holdingTaylor_at_spectral E hf z).mul_right (qComplex E.rates dual i z)
  have hs : Summable (fun k : BoundedPaths.State => (∑' m, holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m i k : ℂ)) * qComplex E.rates dual k z) :=
    hF.prod_symm.prod.congr (fun k => (ht k).symm)
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' k, ∑' m, F (m,k) := tsum_congr ht
    _ = ∑' m, ∑' k, F (m,k) := hF.tsum_comm
    _ = _ := by simpa only [hr, mul_assoc] using ho.tsum_eq

/-- Actual complex moment of an entire function on the constructed measure. -/
def entireMoment (E : Environment) (dual : Bool) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (((weight (activeRates E.rates dual) k : ℝ) : ℂ) *
    ∫ u, f (u : ℂ) * (((Q E.rates dual k).eval u : ℝ) : ℂ)
      ∂BoundedSpectralMeasure.activeMeasure E dual)

/-- Genuine actual entire spectral expansion for both parities, at every
complex point. -/
theorem entire_spectral_hasSum (E : Environment) (dual : Bool)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k : ℕ => entireMoment E dual f k * polyValue E.rates dual k z) (f z) := by
  have h := holding_series_qComplex_hasSum E dual hf (some 0) z
  have hn (k : BoundedPaths.State) (hk : k ∉ Set.range (some : ℕ → BoundedPaths.State)) :
      (∑' m, holdingCoefficient E f m *
        (DetStructures.matrixPower (holding E dual) m (some 0) k : ℂ)) * qComplex E.rates dual k z = 0 := by
    cases k with
    | none => simp [qComplex]
    | some k => exact False.elim (hk ⟨k,rfl⟩)
  have hl := ((Option.some_injective ℕ).hasSum_iff hn).2 h
  have hm (k : ℕ) : (∑' m, holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m (some 0) (some k) : ℂ)) = entireMoment E dual f k := by
    simpa only [entireMoment, Q_zero, eval_one, one_mul] using
      (holdingCoefficient_matrixPower_hasSum E dual hf 0 k).tsum_eq
  simpa only [Function.comp_def, hm, qComplex, polyValue, Q_zero, eval₂_one, mul_one] using hl

/-- Raw entire-function coefficients vanish along the original spatial
index. Finite propagation and a summable Taylor norm majorant supply decay. -/
theorem tendsto_raw_entire_coefficient (E : Environment) (dual : Bool)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Tendsto (fun n : ℕ => ∫ u, (((Q E.rates dual n).eval u : ℝ) : ℂ) * f (u : ℂ)
      ∂BoundedSpectralMeasure.activeMeasure E dual) atTop (𝓝 0) := by
  have hs : Summable (fun m => ‖holdingCoefficient E f m‖) := by
    simpa only [one_pow, mul_one] using holdingCoefficient_norm_summable E hf (C := 1) zero_le_one
  have hp (m : ℕ) : Tendsto (fun n : ℕ => holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m (some n) (some 0) : ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.tendsto (0 : ℝ) |>.comp
      (SpectralCoefficientDecay.tendsto_matrixPower E dual m 0)
    simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using h.const_mul (holdingCoefficient E f m)
  have h := tendsto_tsum_of_dominated_convergence hs hp
    (Filter.Eventually.of_forall fun n m => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((DetStructures.matrixPower_countingProbability
          (holding_countingProbability E dual) m (some n)).1 (some 0))]
      exact mul_le_of_le_one_right (norm_nonneg _) (DetStructures.countingProbability_le_one
        (DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) m (some n)) (some 0)))
  have he (n : ℕ) : (∑' m, holdingCoefficient E f m *
      (DetStructures.matrixPower (holding E dual) m (some n) (some 0) : ℂ)) =
      ∫ u, (((Q E.rates dual n).eval u : ℝ) : ℂ) * f (u : ℂ)
        ∂BoundedSpectralMeasure.activeMeasure E dual := by
    have hi := (holdingCoefficient_matrixPower_hasSum E dual hf n 0).tsum_eq
    simp only [Nat.cast_zero, weight_zero, Complex.ofReal_one, one_mul, Q_zero, eval_one, mul_one] at hi
    rw [hi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by dsimp only; ring
  simpa only [he, tsum_zero] using h

/-- Actual real test function supplied by an entire function. -/
def realTest (f : ℂ → ℂ) (u : ℝ) : ℝ := (f (u : ℂ)).re

/-- Actual real spectral coefficient, on either constructed active measure. -/
def realMoment (E : Environment) (dual : Bool) (f : ℂ → ℂ) (k : ℕ) : ℝ :=
  weight (activeRates E.rates dual) k *
    ∫ u, realTest f u * (Q E.rates dual k).eval u ∂BoundedSpectralMeasure.activeMeasure E dual

theorem realTest_continuous {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Continuous (realTest f) :=
  Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)

theorem realTest_memLp_two (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : MemLp (realTest f) 2 (BoundedSpectralMeasure.activeMeasure E dual) := by
  apply (memLp_two_iff_integrable_sq (realTest_continuous hf).aestronglyMeasurable).2
  exact SpectralCoefficients.integrable_continuous_active E dual ((realTest_continuous hf).pow 2)

theorem entireMoment_re (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (k : ℕ) : (entireMoment E dual f k).re = realMoment E dual f k := by
  have hi : Integrable (fun u : ℝ => f (u : ℂ) * (((Q E.rates dual k).eval u : ℝ) : ℂ))
      (BoundedSpectralMeasure.activeMeasure E dual) := integrable_continuous_complex E dual
        ((hf.continuous.comp Complex.continuous_ofReal).mul (by fun_prop))
  unfold entireMoment realMoment realTest
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have h := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h
  change (∫ u, (f (u : ℂ) * (((Q E.rates dual k).eval u : ℝ) : ℂ)).re
    ∂BoundedSpectralMeasure.activeMeasure E dual) = _ at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h.symm

/-- Actual real spectral expansion at zero for the real part of every entire
function. This is a genuine unordered sum. -/
theorem real_expansion_zero (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    HasSum (fun k => realMoment E dual f k * (Q E.rates dual k).eval 0) (realTest f 0) := by
  have h := Complex.hasSum_re (entire_spectral_hasSum E dual hf 0)
  have he (k : ℕ) : polyValue E.rates dual k 0 = (((Q E.rates dual k).eval (0 : ℝ) : ℝ) : ℂ) := by
    have h := (Q E.rates dual k).eval₂_at_apply (algebraMap ℝ ℂ) 0
    change polyValue E.rates dual k ((0 : ℝ) : ℂ) = (((Q E.rates dual k).eval (0 : ℝ) : ℝ) : ℂ) at h
    simpa only [Complex.ofReal_zero] using h
  simpa only [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    entireMoment_re E dual hf, realTest, Complex.ofReal_zero] using h

/-- Actual raw coefficient decay for the real part of every entire function. -/
theorem tendsto_raw_real_coefficient (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Tendsto (fun n : ℕ => ∫ u, (Q E.rates dual n).eval u * realTest f u
      ∂BoundedSpectralMeasure.activeMeasure E dual) atTop (𝓝 0) := by
  have h := Complex.continuous_re.tendsto (0 : ℂ) |>.comp (tendsto_raw_entire_coefficient E dual hf)
  have he (n : ℕ) : (∫ u, (Q E.rates dual n).eval u * realTest f u
      ∂BoundedSpectralMeasure.activeMeasure E dual) =
      (∫ u, (((Q E.rates dual n).eval u : ℝ) : ℂ) * f (u : ℂ)
        ∂BoundedSpectralMeasure.activeMeasure E dual).re := by
    have hi : Integrable (fun u : ℝ => (((Q E.rates dual n).eval u : ℝ) : ℂ) * f (u : ℂ))
        (BoundedSpectralMeasure.activeMeasure E dual) := integrable_continuous_complex E dual
          ((by fun_prop : Continuous (fun u : ℝ => (((Q E.rates dual n).eval u : ℝ) : ℂ))).mul
            (hf.continuous.comp Complex.continuous_ofReal))
    have h := integral_re hi
    simp only [RCLike.re_eq_complex_re] at h
    change (∫ u, ((((Q E.rates dual n).eval u : ℝ) : ℂ) * f (u : ℂ)).re
      ∂BoundedSpectralMeasure.activeMeasure E dual) = _ at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, realTest] using h
  simpa only [Function.comp_def, Complex.zero_re, ← he] using h

/-- Actual absolute spectral-moment summability for every entire real test. -/
theorem realMoment_summable (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Summable (realMoment E dual f) := by
  have hs := (real_expansion_zero E dual hf).summable
  cases dual with
  | false => simpa only [Q_false_eval_zero E.positive E.halfLine, mul_one] using hs
  | true =>
    apply hs.norm.of_norm_bounded
    intro k
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg
      (le_trans zero_le_one (BackwardMomentPropagation.Q_true_zero_ge_one E k))]
    exact le_mul_of_one_le_right (abs_nonneg _) (BackwardMomentPropagation.Q_true_zero_ge_one E k)

/-- Actual heat polynomial, prior to removable Taylor division. -/
def heatFunction (t : ℝ) (j : ℕ) (z : ℂ) : ℂ := Complex.exp (-(t : ℂ)*z) * z^j

/-- Actual iterated heat Taylor remainder. -/
def heatRemainder (t : ℝ) (j k : ℕ) : ℂ → ℂ := TaylorKernelRemainder.remainder (heatFunction t j) k

def heatTest (t : ℝ) (j k : ℕ) : ℝ → ℝ := realTest (heatRemainder t j k)

theorem differentiable_heatFunction (t : ℝ) (j : ℕ) : Differentiable ℂ (heatFunction t j) := by
  unfold heatFunction
  fun_prop

theorem differentiable_heatRemainder (t : ℝ) (j k : ℕ) : Differentiable ℂ (heatRemainder t j k) :=
  TaylorKernelRemainder.differentiable_remainder (differentiable_heatFunction t j) k

/-- All heat remainders satisfy the actual L² premise on either parity. -/
theorem heatTest_memLp_two (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ) :
    MemLp (heatTest t j k) 2 (BoundedSpectralMeasure.activeMeasure E dual) :=
  realTest_memLp_two E dual (differentiable_heatRemainder t j k)

/-- Actual origin expansion supplied for every heat remainder. -/
theorem heat_expansion_zero (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ) :
    HasSum (fun n => realMoment E dual (heatRemainder t j k) n * (Q E.rates dual n).eval 0)
      (heatTest t j k 0) :=
  real_expansion_zero E dual (differentiable_heatRemainder t j k)

/-- Actual raw decay supplied for every heat remainder, with no extra decay
hypothesis. Analytic validity here holds for every real time. -/
theorem tendsto_raw_heat_coefficient (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ) :
    Tendsto (fun n : ℕ => ∫ u, (Q E.rates dual n).eval u * heatTest t j k u
      ∂BoundedSpectralMeasure.activeMeasure E dual) atTop (𝓝 0) :=
  tendsto_raw_real_coefficient E dual (differentiable_heatRemainder t j k)

/-- The actual derivative-defined heat remainder at zero is its finite
Taylor coefficient, retaining any zero atom of the spectral measure. -/
theorem heatRemainder_zero (t : ℝ) (j k : ℕ) :
    heatRemainder t j k 0 =
      ((if j ≤ k then (-t)^(k-j) / ((k-j).factorial : ℝ) else 0 : ℝ) : ℂ) := by
  rw [heatRemainder, TaylorKernelRemainder.remainder_zero_eq_coefficientContour
    (differentiable_heatFunction t j) k (by norm_num : (0 : ℝ) < 1)]
  have h := SpectralCoefficients.contour_exp_polynomial (X^j : Polynomial ℂ) (-(t : ℂ)) k
    (by norm_num : (0 : ℝ) < 1)
  simp only [eval_pow, eval_X] at h
  change SpectralCoefficients.coefficientContour k 1 (heatFunction t j) = _ at h
  rw [h]
  simp only [coeff_X_pow]
  by_cases hj : j ≤ k <;> simp [Finset.sum_ite_eq', Finset.mem_range, hj]

private theorem original_coefficient_eq_realMoment (E : Environment) (f : ℂ → ℂ) (k : ℕ) :
    (∫ u, (weight E.rates k * (Q E.rates false k).eval u) * realTest f u
      ∂BoundedSpectralMeasure.measure E) = realMoment E false f k := by
  unfold realMoment BoundedSpectralMeasure.activeMeasure
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [activeRates]; ring

private theorem dual_coefficient_eq_realMoment (E : Environment) (f : ℂ → ℂ) (k : ℕ) :
    (∫ u, (dualWeight E.rates k * (Q E.rates true k).eval u) * realTest f u
      ∂dualSpectralMeasure E.rates (BoundedSpectralMeasure.measure E)) = realMoment E true f k := by
  unfold realMoment BoundedSpectralMeasure.activeMeasure BoundedSpectralMeasure.dualMeasure
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [activeRates, dualWeight]; ring

/-- Proposition 6.3(3), now supplied for every actual entire real test. -/
theorem original_ordered_tail (E : Environment) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (a : ℕ) :
    Tendsto (fun m => ∑ b ∈ Finset.Ico (a+1) m, realMoment E false f b) atTop
      (𝓝 (∫ u, (Q E.rates true a).eval u * (realTest f 0 - realTest f u)
        ∂BoundedSpectralMeasure.measure E)) := by
  have hz : Tendsto (fun m => ∑ k ∈ Finset.range m,
      (∫ u, (weight E.rates k * (Q E.rates false k).eval u) * realTest f u
        ∂BoundedSpectralMeasure.measure E) * (Q E.rates false k).eval 0)
      atTop (𝓝 (realTest f 0)) := by
    simp_rw [original_coefficient_eq_realMoment]
    exact (real_expansion_zero E false hf).tendsto_sum_nat
  have h := tendsto_ordered_original_spectral_tail E.positive E.halfLine
    (BoundedSpectralMeasure.specification E) (realTest_memLp_two E false hf) hz a
  simp_rw [original_coefficient_eq_realMoment] at h
  exact h

/-- Corrected Proposition 6.3(4), with the actual entire raw decay supplied. -/
theorem dual_ordered_tail (E : Environment) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (a : ℕ) :
    Tendsto (fun m => ∑ b ∈ Finset.Ico a m, realMoment E true f b) atTop
      (𝓝 (∫ u, (Q E.rates false a).eval u * realTest f u ∂BoundedSpectralMeasure.measure E)) := by
  have h := tendsto_ordered_dual_spectral_tail E.positive E.halfLine
    (BoundedSpectralMeasure.specification E) (realTest_memLp_two E false hf)
    (tendsto_raw_real_coefficient E false hf) a
  simp_rw [dual_coefficient_eq_realMoment] at h
  exact h

/-- Genuine Same propagation for every actual entire real test. -/
theorem same_hasSum (E : Environment) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℕ) :
    HasSum (fun b => BackwardMomentPropagation.sameCoefficient E.rates a b * realMoment E true f b)
      (realMoment E false f a) := by
  have ht := (dual_ordered_tail E hf a).const_mul (weight E.rates a)
  simp_rw [Finset.mul_sum] at ht
  have he : weight E.rates a *
      (∫ u, (Q E.rates false a).eval u * realTest f u ∂BoundedSpectralMeasure.measure E) =
        realMoment E false f a := by
    unfold realMoment
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by dsimp only; ring
  rw [he] at ht
  have h := BackwardMomentPropagation.hasSum_tail_of_ordered_limit
    ((realMoment_summable E true hf).mul_left (weight E.rates a)) a ht
  simpa only [BackwardMomentPropagation.sameCoefficient, ite_mul, zero_mul] using h

private theorem up_integral_identity (E : Environment) (f : ℂ → ℂ) (a : ℕ) :
    (-dualWeight E.rates a) *
      (∫ u, (Q E.rates true a).eval u * (realTest f 0 - realTest f u)
        ∂BoundedSpectralMeasure.measure E) =
      E.rates.birth 0 * realMoment E true (dslope f 0) a := by
  unfold realMoment BoundedSpectralMeasure.activeMeasure BoundedSpectralMeasure.dualMeasure
  simp only [ite_true, activeRates]
  rw [integral_dualSpectralMeasure E.positive (BoundedSpectralMeasure.specification E)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    have hs := congrArg Complex.re (sub_smul_dslope f (0 : ℂ) (u : ℂ))
    simp only [sub_zero, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re] at hs
    have hb : E.rates.birth 0 ≠ 0 := by simpa using ne_of_gt (E.positive.birth_nat_pos 0)
    dsimp only [realTest]
    simp only [Complex.ofReal_zero]
    field_simp [hb]
    simp only [dualWeight]
    linear_combination -weight (dualRates E.rates) a * (Q E.rates true a).eval u * hs

/-- Genuine backward Up propagation of an actual entire test to its actual
removable divided difference. The origin value is its derivative. -/
theorem up_hasSum (E : Environment) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℕ) :
    HasSum (fun b => BackwardMomentPropagation.upCoefficient E.rates a b * realMoment E false f b)
      (E.rates.birth 0 * realMoment E true (dslope f 0) a) := by
  have ht := (original_ordered_tail E hf a).const_mul (-dualWeight E.rates a)
  simp_rw [Finset.mul_sum] at ht
  rw [up_integral_identity] at ht
  have h := BackwardMomentPropagation.hasSum_tail_of_ordered_limit
    ((realMoment_summable E false hf).mul_left (-dualWeight E.rates a)) (a+1) ht
  simpa only [BackwardMomentPropagation.upCoefficient, Nat.add_one_le_iff, ite_mul, zero_mul] using h

/-- Actual Same propagation of every heat Taylor remainder. -/
theorem heat_same_hasSum (E : Environment) (t : ℝ) (j k a : ℕ) :
    HasSum (fun b => BackwardMomentPropagation.sameCoefficient E.rates a b *
      realMoment E true (heatRemainder t j k) b) (realMoment E false (heatRemainder t j k) a) :=
  same_hasSum E (differentiable_heatRemainder t j k) a

/-- Actual Up propagation increments the removable heat-remainder index by
one, retaining the exact positive wall birth scalar. -/
theorem heat_up_hasSum (E : Environment) (t : ℝ) (j k a : ℕ) :
    HasSum (fun b => BackwardMomentPropagation.upCoefficient E.rates a b *
      realMoment E false (heatRemainder t j k) b)
      (E.rates.birth 0 * realMoment E true (heatRemainder t j (k+1)) a) :=
  up_hasSum E (differentiable_heatRemainder t j k) a

/-- Actual entire real moments are absolutely summable with every
nonnegative-radius polynomial weight. -/
theorem weighted_realMoment_summable (E : Environment) (dual : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k => |realMoment E dual f k| * (Q E.rates dual k).eval (-r)) := by
  have hn := (entire_spectral_hasSum E dual hf ((-r : ℝ) : ℂ)).summable.norm
  have he (k : ℕ) : polyValue E.rates dual k ((-r : ℝ) : ℂ) =
      (((Q E.rates dual k).eval (-r) : ℝ) : ℂ) :=
    (Q E.rates dual k).eval₂_at_apply (algebraMap ℝ ℂ) (-r)
  have hs : Summable (fun k => ‖entireMoment E dual f k‖ * (Q E.rates dual k).eval (-r)) := by
    simpa only [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual _ hr)] using hn
  apply hs.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
    (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual k hr).le),
    ← entireMoment_re E dual hf]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
    (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual k hr).le

theorem heat_weighted_moment_summable (E : Environment) (dual : Bool) (t : ℝ) (j k : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n => |realMoment E dual (heatRemainder t j k) n| * (Q E.rates dual n).eval (-r)) :=
  weighted_realMoment_summable E dual (differentiable_heatRemainder t j k) hr

/-- Heat remainders really take real values on the entire real spectral
line, including the derivative-defined origin. -/
theorem heatRemainder_im (t : ℝ) (j k : ℕ) (u : ℝ) :
    (heatRemainder t j k (u : ℂ)).im = 0 := by
  induction k with
  | zero =>
    have he : heatRemainder t j 0 (u : ℂ) = ((Real.exp (-t*u) * u^j : ℝ) : ℂ) := by
      simp only [heatRemainder, TaylorKernelRemainder.remainder_zero, heatFunction,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    rw [he]
    exact Complex.ofReal_im _
  | succ k ih =>
    by_cases hu : u = 0
    · subst u
      rw [Complex.ofReal_zero, heatRemainder_zero]
      exact Complex.ofReal_im _
    · have he : heatRemainder t j (k+1) (u : ℂ) =
          (heatRemainder t j k (u : ℂ) - heatRemainder t j k 0) / (u : ℂ) := by
        change dslope (heatRemainder t j k) 0 (u : ℂ) = _
        rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hu), slope]
        simp only [sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [he, Complex.div_im]
      simp only [Complex.sub_im, ih, heatRemainder_zero, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self, zero_div]

/-- The real test used in the actual L²/tail statements is exactly the
complex heat remainder on real inputs. -/
theorem heatRemainder_ofReal (t : ℝ) (j k : ℕ) (u : ℝ) :
    ((heatTest t j k u : ℝ) : ℂ) = heatRemainder t j k (u : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (heatRemainder_im t j k u).symm

theorem heatTest_zero (t : ℝ) (j k : ℕ) :
    heatTest t j k 0 = if j ≤ k then (-t)^(k-j) / ((k-j).factorial : ℝ) else 0 := by
  unfold heatTest realTest
  rw [Complex.ofReal_zero, heatRemainder_zero, Complex.ofReal_re]

end KM.HeatRemainderExpansion
