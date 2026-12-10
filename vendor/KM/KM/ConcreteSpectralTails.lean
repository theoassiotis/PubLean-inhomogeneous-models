module

public import KM.SpectralTails
public import KM.SpectralCoefficients
public import KM.SpectralCoefficientDecay

                                                                      
                                                                              
                                                                       
                           

                                                        
                                                                           
                                                                           
                                                                        
                                                                     
                                                                      
                                                                       
                                                                           
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM.ConcreteSpectralTails
open SpectralCoefficients

/-- The actual exponential-polynomial test function. -/
def testFunction (t : ℝ) (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  Real.exp (-t * u) * p.eval u

theorem testFunction_continuous (t : ℝ) (p : Polynomial ℝ) :
    Continuous (testFunction t p) := by unfold testFunction; fun_prop

theorem testFunction_memLp_two (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) :
    MemLp (testFunction t p) 2 (BoundedSpectralMeasure.activeMeasure E dual) := by
  apply (memLp_two_iff_integrable_sq
    (testFunction_continuous t p).aestronglyMeasurable).2
  exact integrable_continuous_active E dual ((testFunction_continuous t p).pow 2)

theorem original_coefficient_eq_moment (E : BoundedPaths.Environment)
    (t : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    (∫ u, (weight E.rates k * (Q E.rates false k).eval u) * testFunction t p u
      ∂BoundedSpectralMeasure.measure E) = moment E false t p k := by
  unfold moment BoundedSpectralMeasure.activeMeasure
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [testFunction, activeRates]; ring

theorem dual_coefficient_eq_moment (E : BoundedPaths.Environment)
    (t : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    (∫ u, (dualWeight E.rates k * (Q E.rates true k).eval u) * testFunction t p u
      ∂dualSpectralMeasure E.rates (BoundedSpectralMeasure.measure E)) =
      moment E true t p k := by
  unfold moment BoundedSpectralMeasure.activeMeasure BoundedSpectralMeasure.dualMeasure
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [testFunction, activeRates, dualWeight]; ring

/-- Raw original coefficients are normalized actual spectral moments. -/
theorem raw_original_coefficient_eq_moment_div_weight (E : BoundedPaths.Environment)
    (t : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    (∫ u, (Q E.rates false n).eval u * testFunction t p u
      ∂BoundedSpectralMeasure.measure E) =
      moment E false t p n / weight E.rates n := by
  apply (eq_div_iff (ne_of_gt (E.positive.weight_nat_pos n))).2
  rw [← original_coefficient_eq_moment, ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by ring

/-- The actual pointwise expansion at zero, obtained from the proved
unordered polynomial spectral expansion rather than supplied as a premise. -/
theorem original_expansion_zero (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    HasSum (fun k => moment E false t p k * (Q E.rates false k).eval 0) (p.eval 0) := by
  have h := spectral_polynomial_hasSum E false t ht p 0
  have heval (q : Polynomial ℝ) :
      q.eval₂ (algebraMap ℝ ℂ) 0 = ((q.eval (0 : ℝ) : ℝ) : ℂ) := by
    simpa using q.eval₂_at_apply (algebraMap ℝ ℂ) 0
  simp only [polyValue, heval, mul_zero, Complex.exp_zero, one_mul,
    ← Complex.ofReal_mul] at h
  exact Complex.hasSum_ofReal.mp h

theorem original_ordered_expansion_zero (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Tendsto (fun m => ∑ k ∈ Finset.range m,
      (∫ u, (weight E.rates k * (Q E.rates false k).eval u) * testFunction t p u
        ∂BoundedSpectralMeasure.measure E) * (Q E.rates false k).eval 0)
      atTop (𝓝 (testFunction t p 0)) := by
  simp_rw [original_coefficient_eq_moment]
  simpa only [testFunction, mul_zero, Real.exp_zero, one_mul] using
    (original_expansion_zero E t ht p).tendsto_sum_nat

/-- Proposition 6.3(3) for the actual canonical measure and every
exponential-polynomial function, with every premise discharged. -/
theorem original_ordered_tail (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico (n + 1) m, moment E false t p k)
      atTop (𝓝 (∫ u, (Q E.rates true n).eval u *
        (p.eval 0 - testFunction t p u) ∂BoundedSpectralMeasure.measure E)) := by
  have h := tendsto_ordered_original_spectral_tail E.positive E.halfLine
    (BoundedSpectralMeasure.specification E) (testFunction_memLp_two E false t p)
    (original_ordered_expansion_zero E t ht p) n
  simp_rw [original_coefficient_eq_moment] at h
  simpa only [testFunction, mul_zero, Real.exp_zero, one_mul] using h

/-- Monomial instance of the actual original ordered tail. -/
theorem original_monomial_ordered_tail (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (j n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico (n + 1) m, moment E false t (X ^ j) k)
      atTop (𝓝 (∫ u, (Q E.rates true n).eval u *
        ((0 : ℝ) ^ j - Real.exp (-t * u) * u ^ j) ∂BoundedSpectralMeasure.measure E)) := by
  simpa only [testFunction, eval_pow, eval_X] using original_ordered_tail E t ht (X ^ j) n

#print axioms testFunction_memLp_two
#print axioms original_expansion_zero
#print axioms original_ordered_tail
#print axioms original_monomial_ordered_tail

/-- Corrected Proposition 6.3(4) for the actual canonical measure. Raw
coefficient decay is proved from the actual bounded nearest-neighbor kernel. -/
theorem dual_ordered_tail (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico n m, moment E true t p k)
      atTop (𝓝 (∫ u, (Q E.rates false n).eval u * testFunction t p u
        ∂BoundedSpectralMeasure.measure E)) := by
  have hlim : Tendsto (fun m : ℕ => ∫ u, (Q E.rates false m).eval u * testFunction t p u
      ∂BoundedSpectralMeasure.measure E) atTop (𝓝 0) := by
    convert SpectralCoefficientDecay.tendsto_raw_original_coefficient E t ht p using 1
    funext m
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by unfold testFunction; ring
  have h := tendsto_ordered_dual_spectral_tail E.positive E.halfLine
    (BoundedSpectralMeasure.specification E) (testFunction_memLp_two E false t p) hlim n
  simp_rw [dual_coefficient_eq_moment] at h
  exact h

/-- The corrected dual tail, with its actual original moment normalization. -/
theorem dual_ordered_tail_ratio (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico n m, moment E true t p k)
      atTop (𝓝 (moment E false t p n / weight E.rates n)) := by
  simpa only [raw_original_coefficient_eq_moment_div_weight] using dual_ordered_tail E t ht p n

/-- Monomial instance of the corrected actual dual ordered tail. -/
theorem dual_monomial_ordered_tail (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (j n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico n m, moment E true t (X ^ j) k)
      atTop (𝓝 (∫ u, (Q E.rates false n).eval u *
        (Real.exp (-t * u) * u ^ j) ∂BoundedSpectralMeasure.measure E)) := by
  simpa only [testFunction, eval_pow, eval_X] using dual_ordered_tail E t ht (X ^ j) n

/-- Monomial dual tail in the actual moment basis. -/
theorem dual_monomial_ordered_tail_ratio (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (j n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico n m, moment E true t (X ^ j) k)
      atTop (𝓝 (moment E false t (X ^ j) n / weight E.rates n)) :=
  dual_ordered_tail_ratio E t ht (X ^ j) n

#print axioms dual_ordered_tail
#print axioms dual_ordered_tail_ratio
#print axioms dual_monomial_ordered_tail
#print axioms dual_monomial_ordered_tail_ratio

end KM.ConcreteSpectralTails
