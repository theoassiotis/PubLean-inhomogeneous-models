module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open scoped ENNReal
open MeasureTheory Set Real

namespace DetStructures.Path.Clock

/-- The renewal probabilities extended by zero to negative times. -/
def erlangMass (c : ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (exp (-c * t) * (c * t) ^ n / n.factorial) else 0

@[fun_prop] theorem measurable_erlangMass (c : ℝ) (n : ℕ) : Measurable (erlangMass c n) := by
  unfold erlangMass
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    measurable_const

private theorem lintegral_sub_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫⁻ x in Icc 0 t, ENNReal.ofReal ((t - x) ^ n) =
      ENNReal.ofReal (t ^ (n + 1) / (n + 1)) := by
  have hi : IntegrableOn (fun x : ℝ => (t - x) ^ n) (Icc 0 t) :=
    (by fun_prop : Continuous (fun x : ℝ => (t - x) ^ n)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n),
      integral_pow]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact pow_nonneg (sub_nonneg.2 hx.2) n

end DetStructures.Path.Clock

namespace DetStructures.Path.Clock
open ProbabilityTheory

/-- Integrating one new exponential holding time advances the Poisson mass. -/
theorem lintegral_erlangMass {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    ∫⁻ x, erlangMass c n (t - x) ∂expMeasure c = erlangMass c (n + 1) t := by
  change (∫⁻ x, erlangMass c n (t - x) ∂volume.withDensity
    (fun x => ENNReal.ofReal (exponentialPDFReal c x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((measurable_exponentialPDFReal c).ennreal_ofReal) (by fun_prop)]
  change (∫⁻ x, exponentialPDF c x * erlangMass c n (t - x)) = _
  by_cases ht : 0 ≤ t
  · let C : ℝ := c ^ (n + 1) * exp (-c * t) / n.factorial
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = ∫⁻ x in Icc 0 t, ENNReal.ofReal C * ENNReal.ofReal ((t - x) ^ n) := by
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro x
        by_cases hx : 0 ≤ x
        · by_cases hxt : x ≤ t
          · rw [indicator_of_mem (show x ∈ Icc 0 t from ⟨hx, hxt⟩),
              exponentialPDF_of_nonneg hx, erlangMass, ite_eq_left (sub_nonneg.2 hxt),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
            congr 1
            have he : exp (-(c * x)) * exp (-c * (t - x)) = exp (-c * t) := by
              rw [← exp_add]
              congr 1
              ring
            dsimp [C]
            rw [mul_pow]
            calc
              _ = c * (exp (-(c * x)) * exp (-c * (t - x))) *
                  c ^ n * (t - x) ^ n / n.factorial := by ring
              _ = _ := by rw [he, pow_succ]; ring
          · have hh : ¬0 ≤ t - x := by linarith
            simp [erlangMass, hh, indicator_of_notMem (show x ∉ Icc 0 t from fun h => hxt h.2)]
        · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul,
            indicator_of_notMem (show x ∉ Icc 0 t by simp [hx])]
      _ = ENNReal.ofReal C * ENNReal.ofReal (t ^ (n + 1) / (n + 1)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_pow ht]
      _ = erlangMass c (n + 1) t := by
        rw [← ENNReal.ofReal_mul hC, erlangMass, ite_eq_left ht]
        congr 1
        dsimp [C]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp
  · rw [erlangMass, ite_eq_right ht]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with x
    by_cases hx : 0 ≤ x
    · have hh : ¬0 ≤ t - x := by linarith
      simp [erlangMass, hh]
    · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]

end DetStructures.Path.Clock
