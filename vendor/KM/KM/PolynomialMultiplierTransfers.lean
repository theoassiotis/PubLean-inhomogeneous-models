module

public import KM.BackwardHeatRemainder
public import KM.CoherentFactorKernel
public import KM.ElementaryGramLimit

/-! Terminal moments and bounded backward transfer for the multiplier
(e^{-t u}p(u)). The exact coefficient pairings use the constructed spectral
measures. Absolute summability and finite-window convergence reuse the
checked weighted/Tannery argument without any positivity assumption on (p).
The remainder retains its derivative value at spectral zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.PolynomialMultiplierTransfers
open SpectralCoefficients TaylorKernelRemainder HeatRemainderExpansion
open FiniteTransferPropagation WeightedTransferBounds CountableBackwardPropagation
open BackwardHeatRemainder CoherentFactorKernel

/-- The actual terminal column indexed by degree (b). -/
def terminalMoment (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (b k : ℕ) : ℝ :=
  moment E dual t (X^b * p) k

theorem terminalMoment_eq_integral (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (b k : ℕ) :
    terminalMoment E dual t p b k = weight (activeRates E.rates dual) k *
      ∫ u, u^b * (Real.exp (-t*u) * p.eval u) * (Q E.rates dual k).eval u
        ∂BoundedSpectralMeasure.activeMeasure E dual := by
  unfold terminalMoment moment
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp only [eval_mul, eval_pow, eval_X]; ring

theorem multiplier_ofReal (t : ℝ) (p : Polynomial ℝ) (u : ℝ) :
    multiplier t p (u : ℂ) = ((Real.exp (-t*u) * p.eval u : ℝ) : ℂ) := by
  have he := p.eval₂_at_apply (algebraMap ℝ ℂ) u
  change p.eval₂ (algebraMap ℝ ℂ) (u : ℂ) = ((p.eval u : ℝ) : ℂ) at he
  rw [multiplier, he]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

theorem realMoment_multiplier (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (k : ℕ) :
    realMoment E dual (multiplier t p) k = moment E dual t p k := by
  simp only [realMoment, realTest, multiplier_ofReal, Complex.ofReal_re, moment]

/-- Absolute spectral moment summability for every fixed nonnegative radius.
The weight is the same-parity recurrence polynomial on the negative axis. -/
theorem terminalMoment_weighted_summable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) (b : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k => |terminalMoment E dual t p b k| * (Q E.rates dual k).eval (-r)) := by
  simpa only [realMoment_multiplier, terminalMoment] using
    weighted_realMoment_summable E dual (differentiable_multiplier t (X^b*p)) hr

/-- The terminal path sum is genuinely absolutely convergent. -/
theorem backward_column_hasSum (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (b x : ℕ) :
    HasSum (fun k => natProduct E.rates l m x k *
      terminalMoment E (parity (l+m)) t p b k)
      (backward E l m t (X^b*p) x) :=
  backward_hasSum E l m t ht (X^b*p) x

/-- The finite-window column converges to the actual countable path sum. -/
theorem finiteBackward_column_tendsto (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (b x : ℕ) :
    Tendsto (fun B => finiteBackward E B l m t (X^b*p) x) atTop
      (𝓝 (backward E l m t (X^b*p) x)) :=
  finiteBackward_tendsto E l m t ht (X^b*p) x

/-- The untruncated backward transfer acts on an arbitrary heat-polynomial
test by one removable divided difference and one wall birth factor per Up
step. Same steps preserve the test. -/
theorem backward_eq_remainder (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    backward E l m t p x =
      E.rates.birth 0 ^ numberUp l m *
        realMoment E (parity l) (remainder (multiplier t p) (numberUp l m)) x := by
  induction m generalizing l x with
  | zero =>
    rw [backward_zero, numberUp_zero, pow_zero, one_mul, remainder_zero, realMoment_multiplier]
  | succ m ih =>
    rw [backward_succ E l m t ht]
    simp_rw [ih]
    let f := remainder (multiplier t p) (numberUp (l+1) m)
    have hf : Differentiable ℂ f :=
      differentiable_remainder (differentiable_multiplier t p) _
    by_cases hl : (l + 1) % 2 = 1
    · have hl0 : l % 2 = 0 := by omega
      have hp0 : parity l = false := by simp [parity, hl0]
      have hp1 : parity (l + 1) = true := by simp [parity, hl]
      rw [numberUp_succ_same l m hl, hp0]
      calc
        _ = ∑' z, E.rates.birth 0 ^ numberUp (l+1) m *
            (BackwardMomentPropagation.sameCoefficient E.rates x z * realMoment E true f z) := by
          apply tsum_congr
          intro z
          rw [hp1]
          by_cases hxz : x ≤ z
          · simp only [natStep, hl, ite_true, BackwardMomentPropagation.sameCoefficient, hxz, mul_one, f]
            ring
          · simp [natStep, hl, BackwardMomentPropagation.sameCoefficient, hxz]
        _ = _ := ((same_hasSum E hf x).mul_left _).tsum_eq
    · have hl1 : l % 2 = 1 := by omega
      have hl0 : (l + 1) % 2 = 0 := by omega
      have hp0 : parity l = true := by simp [parity, hl1]
      have hp1 : parity (l + 1) = false := by simp [parity, hl0]
      rw [numberUp_succ_up l m hl, hp0, pow_succ, remainder_succ]
      calc
        _ = ∑' z, E.rates.birth 0 ^ numberUp (l+1) m *
            (BackwardMomentPropagation.upCoefficient E.rates x z * realMoment E false f z) := by
          apply tsum_congr
          intro z
          rw [hp1]
          by_cases hxz : x < z
          · simp only [natStep, hl, ite_false, BackwardMomentPropagation.upCoefficient, hxz, ite_true, mul_one, f]
            ring
          · simp [natStep, hl, BackwardMomentPropagation.upCoefficient, hxz]
        _ = E.rates.birth 0 ^ numberUp (l+1) m *
            (E.rates.birth 0 * realMoment E true (dslope f 0) x) :=
          ((up_hasSum E hf x).mul_left _).tsum_eq
        _ = _ := by rw [← mul_assoc]

/-- The same finite-window limit with the literal derivative-defined
remainder as its target. -/
theorem finiteBackward_column_tendsto_remainder (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (b x : ℕ) :
    Tendsto (fun B => finiteBackward E B l m t (X^b*p) x) atTop
      (𝓝 (E.rates.birth 0 ^ numberUp l m *
        realMoment E (parity l) (remainder (multiplier t (X^b*p)) (numberUp l m)) x)) := by
  rw [← backward_eq_remainder E l m t ht]
  exact finiteBackward_column_tendsto E l m t ht p b x

/-- Coefficients of the Taylor series of the actual entire multiplier. -/
def multiplierCoeff (t : ℝ) (p : Polynomial ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (j+1), (-t)^(j-a) / ((j-a).factorial : ℝ) * p.coeff a

@[simp] theorem multiplierCoeff_zero (t : ℝ) (p : Polynomial ℝ) :
    multiplierCoeff t p 0 = p.eval 0 := by
  simp [multiplierCoeff, coeff_zero_eq_eval_zero]

/-- The coefficient formula agrees with the actual removable Taylor
coefficient of the entire multiplier, including order zero. -/
theorem remainder_multiplier_zero (t : ℝ) (p : Polynomial ℝ) (j : ℕ) :
    remainder (multiplier t p) j 0 = (multiplierCoeff t p j : ℂ) := by
  have hr : (0 : ℝ) < 1 := by norm_num
  rw [remainder_zero_eq_coefficientContour (differentiable_multiplier t p) j hr]
  have h := contour_exp_polynomial (p.map (algebraMap ℝ ℂ)) (-(t : ℂ)) j hr
  simp only [← eval₂_eq_eval_map, coeff_map] at h
  change coefficientContour j 1 (multiplier t p) = _ at h
  rw [h]
  simp only [multiplierCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast]
  rfl

/-- Shifting the terminal monomial shifts the Taylor index of the full
multiplier. This is a finite coefficient identity. -/
theorem multiplierCoeff_shift (t : ℝ) (p : Polynomial ℝ) (j b : ℕ) :
    multiplierCoeff t (X^b*p) j =
      if b ≤ j then multiplierCoeff t p (j-b) else 0 := by
  by_cases h : b ≤ j
  · rw [ite_eq_left h]
    unfold multiplierCoeff
    have hb : j+1 = b + (j-b+1) := by omega
    conv_lhs => rw [hb, Finset.sum_range_add]
    have hz : (∑ a ∈ Finset.range b,
        (-t)^(j-a) / ((j-a).factorial : ℝ) * (X^b*p).coeff a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hba : ¬ b ≤ a := by have := Finset.mem_range.mp ha; omega
      rw [coeff_X_pow_mul', ite_eq_right hba, mul_zero]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro a ha
    rw [show b+a=a+b by omega, coeff_X_pow_mul, show j-(a+b)=j-b-a by omega]
  · rw [ite_eq_right h]
    unfold multiplierCoeff
    apply Finset.sum_eq_zero
    intro a ha
    have hba : ¬ b ≤ a := by have := Finset.mem_range.mp ha; omega
    rw [coeff_X_pow_mul', ite_eq_right hba, mul_zero]

/-- The actual remainder stays real at every real input, including the
derivative-defined origin. -/
theorem remainder_multiplier_im (t : ℝ) (p : Polynomial ℝ) (j : ℕ) (u : ℝ) :
    (remainder (multiplier t p) j (u : ℂ)).im = 0 := by
  induction j with
  | zero => rw [remainder_zero, multiplier_ofReal, Complex.ofReal_im]
  | succ j ih =>
    by_cases hu : u = 0
    · subst u
      rw [Complex.ofReal_zero, remainder_multiplier_zero, Complex.ofReal_im]
    · rw [remainder_succ, dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hu), slope]
      simp only [sub_zero, smul_eq_mul, vsub_eq_sub, Complex.mul_im, Complex.inv_re,
        Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div, Complex.sub_im,
        ih, remainder_multiplier_zero, sub_zero, mul_zero, zero_mul, add_zero]

/-- The genuine countable sum has the literal complex spectral pairing,
with the full derivative-defined atom at zero. -/
theorem ofReal_backward_eq_remainder (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    (backward E l m t p x : ℂ) =
      (E.rates.birth 0 : ℂ) ^ numberUp l m *
        entireMoment E (parity l) (remainder (multiplier t p) (numberUp l m)) x := by
  rw [backward_eq_remainder E l m t ht, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  unfold realMoment entireMoment
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    simp only [Complex.ofReal_mul]
    congr 1
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, remainder_multiplier_im]

/-- The plain coefficient pairing is the true coefficient of the terminal
test and is an unordered, hence absolutely convergent, series. -/
theorem terminalMoment_coeff_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j b : ℕ) :
    HasSum (fun k => terminalMoment E dual t p b k * (Q E.rates dual k).coeff j)
      (multiplierCoeff t (X^b*p) j) :=
  ElementaryGramLimit.moment_coeff_hasSum E dual t ht (X^b*p) j

/-- The exponential coefficient pairing removes heat and leaves the actual
shifted polynomial coefficient. -/
theorem terminalMoment_dualCoeff_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j b : ℕ) :
    HasSum (fun k => terminalMoment E dual t p b k * dualCoeff E dual t j k)
      (if b ≤ j then p.coeff (j-b) else 0) := by
  rw [← Polynomial.coeff_X_pow_mul' p b j]
  exact moment_dualCoeff_hasSum E dual t ht (X^b*p) j

end KM.PolynomialMultiplierTransfers
