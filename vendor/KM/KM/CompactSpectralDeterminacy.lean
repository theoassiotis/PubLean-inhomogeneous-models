module

public import KM.CompactSpectralUniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic

                                                                            
                                                                            
                                                          

                                                                            
                                                                          
                                                             
                                                                 
                                                                           
                                                                         
                                                                            
                                                                
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology
namespace KM

private theorem integrable_normalized_even_power {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (B : ℝ) (n : ℕ) :
    Integrable (fun x => ((x / B) ^ 2) ^ n) w := by
  have h := integrable_polynomial_of_spectralMeasureSpec hR hw (((X * C B⁻¹) ^ 2) ^ n)
  simpa only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv] using h

private theorem integral_normalized_even_power_eq {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    (B : ℝ) (n : ℕ) :
    (∫ x, ((x / B) ^ 2) ^ n ∂w) = ∫ x, ((x / B) ^ 2) ^ n ∂v := by
  have h := integral_polynomial_eq_of_spectralMeasureSpec hR hw hv (((X * C B⁻¹) ^ 2) ^ n)
  simpa only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv] using h

/-- Equal even moments bound the competing measure's tail outside any strictly
larger symmetric enclosure by a geometric sequence. -/
theorem measure_abs_ge_le_of_spectralMeasureSpec {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (hwA : ∀ x ∈ w.support, |x| ≤ A) (n : ℕ) :
    v {x | B ≤ |x|} ≤ ENNReal.ofReal (((A / B) ^ 2) ^ n) := by
  let : IsProbabilityMeasure w := hw.1
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hvint := integrable_normalized_even_power hR hv B n
  have hmarkov := hvint.measure_le_integral
    (Filter.Eventually.of_forall fun x => pow_nonneg (sq_nonneg (x / B)) n)
    (s := {x | B ≤ |x|}) (by
      intro x hx
      have hdiv : 1 ≤ |x| / B := (le_div_iff₀ hB).2 (by simpa using hx)
      have hsq : 1 ≤ (x / B) ^ 2 := by
        rw [← sq_abs, abs_div, abs_of_pos hB]
        nlinarith
      exact one_le_pow₀ hsq)
  have hint : (∫ x, ((x / B) ^ 2) ^ n ∂w) ≤ ((A / B) ^ 2) ^ n := by
    have hmono := integral_mono_ae (integrable_normalized_even_power hR hw B n)
      (integrable_const (((A / B) ^ 2) ^ n)) (by
        filter_upwards [w.support_mem_ae] with x hx
        have hdiv : |x| / B ≤ A / B := div_le_div_of_nonneg_right (hwA x hx) hB.le
        have hsq : (x / B) ^ 2 ≤ (A / B) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hB]
          exact pow_le_pow_left₀ (div_nonneg (abs_nonneg x) hB.le) hdiv 2
        exact pow_le_pow_left₀ (sq_nonneg _) hsq n)
    simpa using hmono
  exact hmarkov.trans (ENNReal.ofReal_le_ofReal
    ((integral_normalized_even_power_eq hR hw hv B n).symm.le.trans hint))

/-- Every competing actual spectral measure has zero mass outside a strictly
larger enclosure than a known bounded spectral support. -/
theorem measure_abs_ge_eq_zero_of_spectralMeasureSpec {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (hwA : ∀ x ∈ w.support, |x| ≤ A) : v {x | B ≤ |x|} = 0 := by
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hdiv0 : 0 ≤ A / B := div_nonneg hA hB.le
  have hdiv1 : A / B < 1 := (div_lt_one hB).2 hAB
  have hsq : (A / B) ^ 2 < 1 := by nlinarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (((A / B) ^ 2) ^ n))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (A / B)) hsq)
  exact le_antisymm (ge_of_tendsto' hlim
    (measure_abs_ge_le_of_spectralMeasureSpec hR hw hv hA hAB hwA)) bot_le

/-- The competing measure's support lies in every strictly larger closed
symmetric enclosure, established from its even moments. -/
theorem support_subset_Icc_of_spectralMeasureSpec {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (hwA : ∀ x ∈ w.support, |x| ≤ A) : v.support ⊆ Set.Icc (-B) B := by
  have htail := measure_abs_ge_eq_zero_of_spectralMeasureSpec hR hw hv hA hAB hwA
  apply v.support_subset_of_isClosed isClosed_Icc
  have hae : ∀ᵐ x ∂v, |x| ≤ B := by
    rw [ae_iff]
    apply measure_mono_null _ htail
    intro x hx
    exact (lt_of_not_ge hx).le
  filter_upwards [hae] with x hx
  exact abs_le.mp hx

/-- Compactness propagates from one actual spectral measure to every competing
actual spectral measure, without assuming the latter's support is bounded. -/
theorem isCompact_support_of_spectralMeasureSpec {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    (hcw : IsCompact w.support) : IsCompact v.support := by
  obtain ⟨A, hA, hwA⟩ := hcw.isBounded.exists_pos_norm_le
  apply isCompact_Icc.of_isClosed_subset v.isClosed_support
  apply support_subset_Icc_of_spectralMeasureSpec hR hw hv hA.le (show A < A + 1 by linarith)
  intro x hx
  simpa only [Real.norm_eq_abs] using hwA x hx

/-- A single actual compactly supported §6 spectral measure is unique among
all actual spectral measures, including competitors initially lacking a
support bound. This theorem supplies no existence witness. -/
theorem spectralMeasure_eq_of_isCompact_support_left {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    (hcw : IsCompact w.support) : w = v :=
  spectralMeasure_eq_of_isCompact_support hR hw hv hcw
    (isCompact_support_of_spectralMeasureSpec hR hw hv hcw)

end KM
