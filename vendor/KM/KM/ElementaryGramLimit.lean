module

public import KM.ActualGramLimit

/-! Elementary entries of the actual infinite coefficient-moment Gram matrix.
Coefficient extraction is applied to the checked actual transition expansion
on the unit circle, using its proved nonnegative summable majorant. The exact
Cauchy formula is `SpectralCoefficients.contour_exp_polynomial`; no desired
coefficient formula or limiting matrix is supplied as an assumption. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology Matrix
namespace KM.ElementaryGramLimit
open BoundedPaths SpectralCoefficients

private theorem coefficientContour_const_mul (j : ℕ) (r : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    coefficientContour j r (fun z => a * f z) = a * coefficientContour j r f := by
  unfold coefficientContour
  simp_rw [mul_div_assoc]
  rw [circleIntegral.integral_const_mul]
  ring

/-- Untwisted Taylor extraction from the actual transition expansion. -/
theorem transition_coeff_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i j : ℕ) :
    HasSum (fun k => transition E.rates dual t (liveSite E i) (liveSite E k) *
      (Q E.rates dual k).coeff j)
      (∑ l ∈ Finset.range (j + 1), (-t) ^ (j-l) / ((j-l).factorial : ℝ) *
        (Q E.rates dual i).coeff l) := by
  let F : ℕ → ℂ → ℂ := fun k z =>
    (transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) * polyValue E.rates dual k z
  let M : ℕ → ℝ := fun k =>
    transition E.rates dual t (liveSite E i) (liveSite E k) * (Q E.rates dual k).eval (-1)
  have hp (k : ℕ) : 0 ≤ transition E.rates dual t (liveSite E i) (liveSite E k) := ENNReal.toReal_nonneg
  have hcont (k : ℕ) : Continuous (F k) := by
    have hq : Continuous (fun z => polyValue E.rates dual k z) := by
      simpa only [polyValue, eval₂_eq_eval_map] using
        ((Q E.rates dual k).map (algebraMap ℝ ℂ)).continuous
    exact continuous_const.mul hq
  have hM : Summable M :=
    (UniformSpectralExpansion.transition_Q_neg_hasSum E dual t ht i (r := 1) zero_le_one).summable
  have hbound (k : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖F k z‖ ≤ M k := by
    have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hq := PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual k z
    rw [hz'] at hq
    dsimp only [F, M]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp k)]
    exact mul_le_mul_of_nonneg_left hq (hp k)
  have hsum (z : ℂ) (_hz : z ∈ Metric.sphere (0 : ℂ) 1) :
      HasSum (fun k => F k z)
        (Complex.exp (-(t : ℂ) * z) * polyValue E.rates dual i z) :=
    UniformSpectralExpansion.transition_polyValue_hasSum E dual t ht i z
  have h := coefficientContour_hasSum j (by norm_num : (0 : ℝ) < 1) hcont hM hbound hsum
  have hq (k : ℕ) : coefficientContour j 1 (fun z => polyValue E.rates dual k z) =
      ((Q E.rates dual k).coeff j : ℂ) := by
    have h := contour_polynomial_coeff ((Q E.rates dual k).map (algebraMap ℝ ℂ)) j
      (by norm_num : (0 : ℝ) < 1)
    simp only [← eval₂_eq_eval_map, coeff_map] at h
    exact h
  have hg := contour_exp_polynomial ((Q E.rates dual i).map (algebraMap ℝ ℂ))
    (-(t : ℂ)) j (by norm_num : (0 : ℝ) < 1)
  simp only [← eval₂_eq_eval_map, coeff_map] at hg
  change coefficientContour j 1 (fun z => Complex.exp (-(t : ℂ) * z) * polyValue E.rates dual i z) =
    ∑ l ∈ Finset.range (j+1), (-(t : ℂ)) ^ (j-l) / ((j-l).factorial : ℂ) *
      ((Q E.rates dual i).coeff l : ℂ) at hg
  simp only [F, coefficientContour_const_mul, hq] at h
  rw [hg] at h
  apply Complex.hasSum_ofReal.mp
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast] using h

/-- Every polynomial has its actual untwisted coefficient-moment sum,
obtained by finite expansion in the genuine recurrence-polynomial basis. -/
theorem moment_coeff_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (j : ℕ) :
    HasSum (fun k => moment E dual t p k * (Q E.rates dual k).coeff j)
      (∑ l ∈ Finset.range (j+1), (-t) ^ (j-l) / ((j-l).factorial : ℝ) * p.coeff l) := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis E.rates E.positive dual)) := by
    rw [(PolynomialBasis.basis E.rates E.positive dual).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    simpa only [PolynomialBasis.basis_apply, moment,
      BoundedSpectralMeasure.transition_eq_integral E dual t ht] using
      transition_coeff_hasSum E dual t ht i j
  | zero => simpa only [moment_zero, zero_mul, coeff_zero, mul_zero, Finset.sum_const_zero] using hasSum_zero
  | add p q hp hq ihp ihq =>
    simpa only [moment_add, add_mul, coeff_add, mul_add, Finset.sum_add_distrib] using ihp.add ihq
  | smul a p hp ih =>
    convert ih.mul_left a using 1
    · ext k; rw [moment_smul]; ring
    · simp only [coeff_smul, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring

/-- Closed elementary form of every actual coefficient-moment Gram entry. -/
theorem coefficientMoment_eq (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (j b : ℕ) :
    ActualGramLimit.coefficientMoment E dual t j b =
      if b ≤ j then (-t) ^ (j-b) / ((j-b).factorial : ℝ) else 0 := by
  have he := (ActualGramLimit.coefficientMoment_hasSum E dual t ht j b).unique
    (moment_coeff_hasSum E dual t ht (X^b) j)
  rw [he]
  simp [coeff_X_pow, Finset.sum_ite_eq', Finset.mem_range]

/-- Elementary lower triangular exponential coefficient. -/
def exponentialEntry (t : ℝ) (j b : ℕ) : ℝ :=
  if b ≤ j then (-t) ^ (j-b) / ((j-b).factorial : ℝ) else 0

/-- Closed whole padded Gram matrix, including birth-rate powers, alternating
virtual signs, and the permanent dummy permutation in actual insertion order. -/
def elementaryGram (E : Environment) (t : ℝ) (n d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ActualGramLimit.gramFromPairing E n d (exponentialEntry t)

theorem coefficientMomentGram_eq (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (n d : ℕ) :
    ActualGramLimit.coefficientMomentGram E dual t n d = elementaryGram E t n d := by
  unfold ActualGramLimit.coefficientMomentGram elementaryGram
  congr 1
  funext j b
  exact coefficientMoment_eq E dual t ht j b

theorem coefficientMomentGram_parity_independent (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (n d : ℕ) :
    ActualGramLimit.coefficientMomentGram E false t n d =
      ActualGramLimit.coefficientMomentGram E true t n d := by
  rw [coefficientMomentGram_eq E false t ht, coefficientMomentGram_eq E true t ht]

/-- Explicit entries of the whole padded limiting matrix. -/
theorem elementaryGram_apply (E : Environment) (t : ℝ) (n d : ℕ) (i j : Fin d) :
    elementaryGram E t n d i j =
      if i.val % 2 = 0 then
        if j.val < n + 1 then
          ((-1 : ℝ) ^ (i.val / 2) * E.rates.birth 0 ^ (n - i.val / 2)) *
            (if j.val ≤ n - i.val / 2 then
              (-t) ^ (n - i.val / 2 - j.val) / ((n - i.val / 2 - j.val).factorial : ℝ) else 0)
        else 0
      else if j.val < n + 1 then 0 else if i.val / 2 = j.val - (n + 1) then 1 else 0 := rfl

theorem originalGram_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Q : ℕ) (hQ : 2*n+1 ≤ Q) :
    Tendsto (fun B => FiniteAlternatingEnsemble.originalGram E t B Q n) atTop
      (𝓝 (elementaryGram E t n (2*n+1))) := by
  simpa only [coefficientMomentGram_eq E false t ht] using
    ActualGramLimit.originalGram_tendsto E n t ht Q hQ

theorem dualGram_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Q : ℕ) (hQ : 2*n+2 ≤ Q) :
    Tendsto (fun B => FiniteAlternatingEnsemble.dualGram E t B Q n) atTop
      (𝓝 (elementaryGram E t n (2*n+2))) := by
  simpa only [coefficientMomentGram_eq E true t ht] using
    ActualGramLimit.dualGram_tendsto E n t ht Q hQ

theorem original_inverse_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Q : ℕ) (hQ : 2*n+1 ≤ Q) :
    Tendsto (fun B => (FiniteAlternatingEnsemble.originalGram E t B Q n)⁻¹) atTop
      (𝓝 (elementaryGram E t n (2*n+1))⁻¹) := by
  simpa only [coefficientMomentGram_eq E false t ht] using
    ActualGramLimit.original_inverse_tendsto E n t ht Q hQ

theorem dual_inverse_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Q : ℕ) (hQ : 2*n+2 ≤ Q) :
    Tendsto (fun B => (FiniteAlternatingEnsemble.dualGram E t B Q n)⁻¹) atTop
      (𝓝 (elementaryGram E t n (2*n+2))⁻¹) := by
  simpa only [coefficientMomentGram_eq E true t ht] using
    ActualGramLimit.dual_inverse_tendsto E n t ht Q hQ

end KM.ElementaryGramLimit
