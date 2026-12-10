module

public import KM.PolynomialLemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree

                                                                           
                                                                        
                                                                      
                                                                           

                                                                            
                                                                           
                                                                           
                                                                           
                                                          
@[expose] public section
noncomputable section
open Polynomial
namespace KM.PolynomialBounds

/-- The actual recurrence polynomial with its variable negated. -/
def negativeQ (R : Rates) (dual : Bool) (n : ℕ) : Polynomial ℝ :=
  (Q R dual n).comp (-X)

/-- Increment (66) with the variable negated and its positive denominator
cleared algebraically. -/
theorem negativeQ_false_succ {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    negativeQ R false (n + 1) = negativeQ R false n +
      C ((R.birth n * weight R n)⁻¹) * (X * negativeQ R true n) := by
  have h := congrArg (fun p : Polynomial ℝ => p.comp (-X)) (Q_dual_increment hR hL n)
  simp only [mul_comp, neg_comp, X_comp, neg_neg, C_comp, sub_comp] at h
  have ha : R.birth n * weight R n ≠ 0 :=
    ne_of_gt (mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n))
  have hh := congrArg (fun p : Polynomial ℝ => C ((R.birth n * weight R n)⁻¹) * p) h
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at hh
  change negativeQ R false (n + 1) = _
  change C ((R.birth n * weight R n)⁻¹) * X * negativeQ R true n =
    negativeQ R false (n + 1) - negativeQ R false n at hh
  linear_combination -hh

/-- Increment (65) preserves coefficient positivity for the dual sequence. -/
theorem negativeQ_true_succ {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    negativeQ R true (n + 1) = negativeQ R true n +
      C (weight R (n + 1)) * negativeQ R false (n + 1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.comp (-X)) (Q_dual_difference hR hL n)
  simp only [mul_comp, C_comp, sub_comp] at h
  change C (weight R ((n : ℤ) + 1)) * negativeQ R false (n + 1) =
    negativeQ R true (n + 1) - negativeQ R true n at h
  linear_combination -h

private theorem negativeQ_coeff_nonneg_pair {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (∀ k, 0 ≤ (negativeQ R false n).coeff k) ∧
      (∀ k, 0 ≤ (negativeQ R true n).coeff k) := by
  induction n with
  | zero => constructor <;> intro k <;> cases k <;> simp [negativeQ, coeff_one]
  | succ n ih =>
    have hf (k : ℕ) : 0 ≤ (negativeQ R false (n + 1)).coeff k := by
      rw [negativeQ_false_succ hR hL, coeff_add, coeff_C_mul]
      apply add_nonneg (ih.1 k)
      apply mul_nonneg (inv_nonneg.mpr (mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n)).le)
      cases k with
      | zero => simp
      | succ k => simpa only [coeff_X_mul] using ih.2 k
    refine ⟨hf, ?_⟩
    intro k
    rw [negativeQ_true_succ hR hL, coeff_add, coeff_C_mul]
    exact add_nonneg (ih.2 k) (mul_nonneg (hR.weight_nat_pos (n + 1)).le (hf k))

/-- Both the original and dual actual source polynomials have nonnegative
coefficients after negating the variable. -/
theorem negativeQ_coeff_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n k : ℕ) :
    0 ≤ (negativeQ R dual n).coeff k := by
  cases dual
  · exact (negativeQ_coeff_nonneg_pair hR hL n).1 k
  · exact (negativeQ_coeff_nonneg_pair hR hL n).2 k

/-- Finite coefficient-sum triangle bound for a nonnegative-coefficient real
polynomial evaluated in the complex numbers. -/
theorem norm_eval₂_le_eval_norm {p : Polynomial ℝ} (hp : ∀ k, 0 ≤ p.coeff k) (z : ℂ) :
    ‖p.eval₂ (algebraMap ℝ ℂ) z‖ ≤ p.eval ‖z‖ := by
  rw [eval₂_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  calc
    _ ≤ ∑ k ∈ p.support, ‖(algebraMap ℝ ℂ) (p.coeff k) * z ^ k‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      change ‖(p.coeff k : ℂ) * z ^ k‖ = _
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp k)]

/-- The literal source polynomial bound, for both parities and all complex
arguments. -/
theorem norm_polyValue_le {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) (z : ℂ) :
    ‖polyValue R dual n z‖ ≤ (Q R dual n).eval (-‖z‖) := by
  have h := norm_eval₂_le_eval_norm (negativeQ_coeff_nonneg hR hL dual n) (-z)
  simpa only [negativeQ, eval₂_comp, eval₂_neg, eval₂_X, neg_neg, norm_neg,
    eval_comp, eval_neg, eval_X, polyValue] using h

/-- Evaluation of a nonnegative-coefficient polynomial is monotone on the
nonnegative real axis. -/
theorem eval_mono_of_coeff_nonneg {p : Polynomial ℝ} (hp : ∀ k, 0 ≤ p.coeff k)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : p.eval r ≤ p.eval s := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs k) (hp k)

/-- Both source polynomials increase with the nonnegative radius in Q(−r). -/
theorem Q_neg_eval_mono {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (Q R dual n).eval (-r) ≤ (Q R dual n).eval (-s) := by
  have h := eval_mono_of_coeff_nonneg (negativeQ_coeff_nonneg hR hL dual n) hr hrs
  simpa only [negativeQ, eval_comp, eval_neg, eval_X] using h

/-- The negative-axis bound is at least one, including the killed dual's
actual endpoint normalization. -/
theorem one_le_Q_neg_eval {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ (Q R dual n).eval (-r) := by
  have hm := Q_neg_eval_mono hR hL dual n (r := 0) (s := r) le_rfl hr
  simp only [neg_zero] at hm
  apply le_trans _ hm
  cases dual
  · rw [Q_false_eval_zero hR hL]
  · rw [Q_true_eval_zero hR hL]
    have hs := Finset.single_le_sum (f := fun k : ℕ => weight R k)
      (fun k _ => (hR.weight_nat_pos k).le)
      (show 0 ∈ Finset.range (n + 1) by simp)
    simpa only [Nat.cast_zero, weight_zero] using hs

/-- Strict positivity of both negative-axis source polynomials. -/
theorem Q_neg_eval_pos {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 < (Q R dual n).eval (-r) :=
  lt_of_lt_of_le zero_lt_one (one_le_Q_neg_eval hR hL dual n hr)

end KM.PolynomialBounds
