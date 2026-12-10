module

public import KM.PolynomialLemmas
public import Mathlib.Algebra.Polynomial.Sequence

/-! The source polynomial sequences are genuine bases. This algebra does
not assume a spectral measure or an existence/determinacy theorem. -/
@[expose] public section
noncomputable section
open Polynomial
namespace KM.PolynomialBasis

theorem degree_C_sub_X (a : ℝ) : (C a - (X : Polynomial ℝ)).degree = 1 := by
  rw [show C a - (X : Polynomial ℝ) = -(X - C a) by ring, degree_neg]
  exact degree_X_sub_C a

theorem degree_polynomials (b d : ℕ → ℝ) (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    (KM.polynomials b d n).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [KM.polynomials_one, degree_mul, degree_C (inv_ne_zero (hb 0)), degree_C_sub_X]
    simp
  | more n hn hn1 =>
    have hA : ((C (b (n + 1) + d (n + 1)) - X) *
        KM.polynomials b d (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_C_sub_X, hn1]
      norm_cast
      omega
    have hB : (C (d (n + 1)) * KM.polynomials b d n).degree ≤ (n : ℕ) := by
      calc
        _ ≤ (C (d (n + 1))).degree + (KM.polynomials b d n).degree := degree_mul_le _ _
        _ ≤ 0 + (n : ℕ) := add_le_add degree_C_le hn.le
        _ = _ := zero_add _
    have hlt : (C (d (n + 1)) * KM.polynomials b d n).degree <
        ((C (b (n + 1) + d (n + 1)) - X) * KM.polynomials b d (n + 1)).degree := by
      rw [hA]
      exact hB.trans_lt (by exact_mod_cast (show n < n + 2 by omega))
    rw [KM.polynomials_add_two, degree_mul, degree_C (inv_ne_zero (hb _)),
      degree_sub_eq_left_of_degree_lt hlt, hA, zero_add]

theorem Q_degree (R : Rates) (hR : PositiveRates R) (dual : Bool) (n : ℕ) :
    (Q R dual n).degree = n := by
  cases dual
  · exact degree_polynomials _ _ (fun n => ne_of_gt (hR.birth_nat_pos n)) n
  · exact degree_polynomials _ _ (fun n => ne_of_gt (hR.death_nat_succ_pos n)) n

def sequence (R : Rates) (hR : PositiveRates R) (dual : Bool) : Polynomial.Sequence ℝ :=
  ⟨Q R dual, Q_degree R hR dual⟩

theorem leadingCoeff_isUnit (R : Rates) (hR : PositiveRates R) (dual : Bool) (n : ℕ) :
    IsUnit (Q R dual n).leadingCoeff := by
  apply isUnit_iff_ne_zero.mpr
  apply Polynomial.leadingCoeff_ne_zero.mpr
  exact (sequence R hR dual).ne_zero n

def basis (R : Rates) (hR : PositiveRates R) (dual : Bool) :
    Module.Basis ℕ ℝ (Polynomial ℝ) :=
  (sequence R hR dual).basis (leadingCoeff_isUnit R hR dual)

@[simp] theorem basis_apply (R : Rates) (hR : PositiveRates R) (dual : Bool) (n : ℕ) :
    basis R hR dual n = Q R dual n :=
  (sequence R hR dual).basis_eq_self _ n

end KM.PolynomialBasis
