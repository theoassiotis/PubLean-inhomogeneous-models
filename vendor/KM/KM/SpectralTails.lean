module

public import KM.DualSpectralMeasure
public import KM.CompactSpectralUniqueness
public import Mathlib.MeasureTheory.Function.L2Space

                                                                         
                                                                           
                                                              
                                                                         

                                                                             
                                                                           
                                                                              
                                                                         
                                                                      
                                                                          
                                                                    

                                                                           
                                                                   
                                                                            
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM

/-- Every polynomial is in L² of any actual spectral measure. -/
theorem memLp_two_polynomial_of_spectralMeasureSpec {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (p : Polynomial ℝ) :
    MemLp (fun x => p.eval x) 2 w := by
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).2
  have h := integrable_polynomial_of_spectralMeasureSpec hR hw (p ^ 2)
  simpa only [eval_pow] using h

/-- The original polynomial coefficient of an L² function is an actual
integrable product. -/
theorem integrable_polynomial_mul_of_memLp_two {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ}
    (hf : MemLp f 2 w) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * f x) w := by
  exact (memLp_two_polynomial_of_spectralMeasureSpec hR hw p).integrable_mul hf

/-- Density form of (66), with the rate weights cancelled. It holds at zero
as a polynomial identity, so no division by the spectral coordinate occurs. -/
theorem dualWeight_mul_density_Q_true {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : ℝ) :
    (x / R.birth 0) * (dualWeight R n * (Q R true n).eval x) =
      (Q R false n).eval x - (Q R false (n + 1)).eval x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_dual_increment hR hL n)
  simp only [eval_mul, eval_neg, eval_X, eval_C, eval_sub] at h
  have hw := dualWeight_birth_weight_nat hR n
  have hb : R.birth 0 ≠ 0 := by simpa using ne_of_gt (hR.birth_nat_pos 0)
  apply (mul_left_cancel₀ hb)
  field_simp
  linear_combination -dualWeight R n * h +
    ((Q R false n).eval x - (Q R false (n + 1)).eval x) * hw

/-- L² of the original measure suffices for all weighted dual coefficient
products to be integrable against the actual dual density measure. -/
theorem integrable_weighted_Q_true_mul_dual_of_memLp_two {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (n : ℕ) :
    Integrable (fun x => (dualWeight R n * (Q R true n).eval x) * f x)
      (dualSpectralMeasure R w) := by
  rw [integrable_dualSpectralMeasure_iff hR hw]
  have h := integrable_polynomial_mul_of_memLp_two hR hw hf
    (Q R false n - Q R false (n + 1))
  apply h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_sub]
  rw [← mul_assoc, dualWeight_mul_density_Q_true hR hL]

/-- One weighted dual coefficient is the difference of adjacent original
coefficients, using the actual density measure. -/
theorem integral_weighted_Q_true_mul_dual_eq {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (n : ℕ) :
    (∫ x, (dualWeight R n * (Q R true n).eval x) * f x ∂dualSpectralMeasure R w) =
      (∫ x, (Q R false n).eval x * f x ∂w) -
        ∫ x, (Q R false (n + 1)).eval x * f x ∂w := by
  rw [integral_dualSpectralMeasure hR hw]
  calc
    (∫ x, (x / R.birth 0) * ((dualWeight R n * (Q R true n).eval x) * f x) ∂w) =
        ∫ x, (Q R false n).eval x * f x - (Q R false (n + 1)).eval x * f x ∂w := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [← mul_assoc, dualWeight_mul_density_Q_true hR hL, sub_mul]
    _ = _ := integral_sub (integrable_polynomial_mul_of_memLp_two hR hw hf _)
      (integrable_polynomial_mul_of_memLp_two hR hw hf _)

/-- Finite telescoping identity used in the proof of corrected Proposition
6.3(4), valid for every L² function before any limiting assumption. -/
theorem sum_range_weighted_dual_coefficients {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (m : ℕ) :
    (∑ k ∈ Finset.range m,
      ∫ x, (dualWeight R k * (Q R true k).eval x) * f x ∂dualSpectralMeasure R w) =
      (∫ x, f x ∂w) - ∫ x, (Q R false m).eval x * f x ∂w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, integral_weighted_Q_true_mul_dual_eq hR hL hw hf]
    ring

/-- The exact integral form of finite telescoping, including the origin
without cancelling or dividing by the spectral coordinate. -/
theorem sum_range_weighted_dual_coefficients_eq_integral {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (m : ℕ) :
    (∑ k ∈ Finset.range m,
      ∫ x, (dualWeight R k * (Q R true k).eval x) * f x ∂dualSpectralMeasure R w) =
      ∫ x, (1 - (Q R false m).eval x) * f x ∂w := by
  have hfi : Integrable f w := by
    let : IsProbabilityMeasure w := hw.1
    exact hf.integrable (by norm_num)
  simp_rw [sub_mul, one_mul]
  rw [integral_sub hfi (integrable_polynomial_mul_of_memLp_two hR hw hf _)]
  exact sum_range_weighted_dual_coefficients hR hL hw hf m

/-- Finite ordered tail form. -/
theorem sum_Ico_weighted_dual_coefficients {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w)
    (n m : ℕ) (hnm : n ≤ m) :
    (∑ k ∈ Finset.Ico n m,
      ∫ x, (dualWeight R k * (Q R true k).eval x) * f x ∂dualSpectralMeasure R w) =
      (∫ x, (Q R false n).eval x * f x ∂w) -
        ∫ x, (Q R false m).eval x * f x ∂w := by
  rw [Finset.sum_Ico_eq_sub _ hnm,
    sum_range_weighted_dual_coefficients hR hL hw hf,
    sum_range_weighted_dual_coefficients hR hL hw hf]
  ring

/-- Corrected Proposition 6.3(4), expressed as the literal ordered-series
limit justified by the stated vanishing original coefficient hypothesis.
No absolute convergence or unordered `HasSum` is assumed or concluded. -/
theorem tendsto_ordered_dual_spectral_tail {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w)
    (hlim : Tendsto (fun m : ℕ => ∫ x, (Q R false m).eval x * f x ∂w)
      atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.Ico n m,
      ∫ x, (dualWeight R k * (Q R true k).eval x) * f x ∂dualSpectralMeasure R w)
      atTop (𝓝 (∫ x, (Q R false n).eval x * f x ∂w)) := by
  have heq : (fun m : ℕ => ∑ k ∈ Finset.Ico n m,
      ∫ x, (dualWeight R k * (Q R true k).eval x) * f x ∂dualSpectralMeasure R w)
      =ᶠ[atTop] (fun m => (∫ x, (Q R false n).eval x * f x ∂w) -
        ∫ x, (Q R false m).eval x * f x ∂w) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact sum_Ico_weighted_dual_coefficients hR hL hw hf n m hm
  apply (tendsto_congr' heq).2
  simpa using tendsto_const_nhds.sub hlim

/-- Finite original coefficient expansion of the actual dual polynomial. -/
theorem sum_range_weighted_original_coefficients {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) =
      ∫ x, (Q R true n).eval x * f x ∂w := by
  have hi (k : ℕ) : Integrable (fun x => (weight R k * (Q R false k).eval x) * f x) w := by
    have h := (integrable_polynomial_mul_of_memLp_two hR hw hf (Q R false k)).const_mul
      (weight R k)
    simpa only [mul_assoc] using h
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Q_true_eval_weighted_sum hR hL, Finset.sum_mul]

/-- The dual polynomial has integral one against the original measure, so
its product with f(0)−f subtracts the finite original expansion prefix. -/
theorem integral_Q_true_sub_eq {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w) (n : ℕ) :
    (∫ x, (Q R true n).eval x * (f 0 - f x) ∂w) = f 0 -
      ∑ k ∈ Finset.range (n + 1),
        ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w := by
  have hQi := (integrable_polynomial_of_spectralMeasureSpec hR hw (Q R true n)).mul_const (f 0)
  have hQif := integrable_polynomial_mul_of_memLp_two hR hw hf (Q R true n)
  have hQone : (∫ x, (Q R true n).eval x ∂w) = 1 := by
    simpa using integral_Q_true_mul_Q_false hR hL hw n 0
  simp_rw [mul_sub]
  rw [integral_sub hQi hQif, integral_mul_const, hQone, one_mul,
    sum_range_weighted_original_coefficients hR hL hw hf]

/-- Proposition 6.3(3) under its literal ordered expansion-at-zero premise.
The factor Q_k(0) is displayed in that premise to record the pointwise
orthogonal expansion; reflection gives Q_k(0)=1. As in (4), the conclusion
is an ordered interval-sum limit rather than an unordered summability claim. -/
theorem tendsto_ordered_original_spectral_tail {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {f : ℝ → ℝ} (hf : MemLp f 2 w)
    (hzero : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m,
      (∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) * (Q R false k).eval 0)
      atTop (𝓝 (f 0))) (n : ℕ) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.Ico (n + 1) m,
      ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w)
      atTop (𝓝 (∫ x, (Q R true n).eval x * (f 0 - f x) ∂w)) := by
  have hexp : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m,
      ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) atTop (𝓝 (f 0)) := by
    simpa only [Q_false_eval_zero hR hL, mul_one] using hzero
  have heq : (fun m : ℕ => ∑ k ∈ Finset.Ico (n + 1) m,
      ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) =ᶠ[atTop]
      (fun m => (∑ k ∈ Finset.range m,
        ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) -
          ∑ k ∈ Finset.range (n + 1),
            ∫ x, (weight R k * (Q R false k).eval x) * f x ∂w) := by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact Finset.sum_Ico_eq_sub _ hm
  rw [integral_Q_true_sub_eq hR hL hw hf]
  exact (tendsto_congr' heq).2 (hexp.sub_const _)

end KM
