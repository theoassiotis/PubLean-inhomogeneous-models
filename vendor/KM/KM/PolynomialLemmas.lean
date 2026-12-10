module

public import KM.RateLemmas
public import KM.Spectral
public import Mathlib.Tactic.LinearCombination

/-! Algebraic consequences of the concrete three-term recurrence in
arXiv:1709.10444v2 §6, including (65), (66) and Proposition 6.3(1).
No spectral-measure existence or uniqueness assertion is used here. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace KM

@[simp] theorem polynomials_zero (b d : ℕ → ℝ) : polynomials b d 0 = 1 := rfl

theorem polynomials_one (b d : ℕ → ℝ) :
    polynomials b d 1 = C ((b 0)⁻¹) * (C (b 0 + d 0) - X) := rfl

theorem polynomials_add_two (b d : ℕ → ℝ) (n : ℕ) :
    polynomials b d (n + 2) = C ((b (n + 1))⁻¹) *
      ((C (b (n + 1) + d (n + 1)) - X) * polynomials b d (n + 1) -
        C (d (n + 1)) * polynomials b d n) := rfl

/-- Three-term recurrence with the denominator cleared. -/
theorem polynomials_recurrence (b d : ℕ → ℝ) (n : ℕ)
    (hb : b (n + 1) ≠ 0) :
    C (b (n + 1)) * polynomials b d (n + 2) =
      (C (b (n + 1) + d (n + 1)) - X) * polynomials b d (n + 1) -
        C (d (n + 1)) * polynomials b d n := by
  rw [polynomials_add_two, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]

/-- At a reflecting endpoint, every original polynomial is normalized at 0. -/
theorem polynomials_eval_zero (b d : ℕ → ℝ) (hb : ∀ n, b n ≠ 0)
    (hd : d 0 = 0) (n : ℕ) : (polynomials b d n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [polynomials, hd, hb 0]
  | more n hn hn1 =>
    simp [polynomials, hn, hn1]
    ring_nf
    exact mul_inv_cancel₀ (hb _)

@[simp] theorem Q_zero (R : Rates) (dual : Bool) : Q R dual 0 = 1 := rfl

theorem Q_false_one (R : Rates) :
    Q R false 1 = C ((R.birth 0)⁻¹) * (C (R.birth 0 + R.death 0) - X) := rfl

theorem Q_true_one (R : Rates) :
    Q R true 1 = C ((R.death 1)⁻¹) * (C (R.death 1 + R.birth 0) - X) := rfl

theorem Q_false_recurrence {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    C (R.birth ((n : ℤ) + 1)) * Q R false (n + 2) =
      (C (R.birth ((n : ℤ) + 1) + R.death ((n : ℤ) + 1)) - X) *
        Q R false (n + 1) - C (R.death ((n : ℤ) + 1)) * Q R false n := by
  simpa [Q, activeRates] using polynomials_recurrence
    (fun n => R.birth n) (fun n => R.death n) n
    (ne_of_gt (hR.birth_nat_pos (n + 1)))

theorem Q_true_recurrence {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    C (R.death ((n : ℤ) + 2)) * Q R true (n + 2) =
      (C (R.death ((n : ℤ) + 2) + R.birth ((n : ℤ) + 1)) - X) *
        Q R true (n + 1) - C (R.birth ((n : ℤ) + 1)) * Q R true n := by
  simpa [Q, activeRates, dualRates, add_assoc] using polynomials_recurrence
    (fun n => R.death ((n : ℤ) + 1)) (fun n => R.birth n) n
    (ne_of_gt (hR.death_nat_succ_pos (n + 1)))

theorem Q_false_eval_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) : (Q R false n).eval 0 = 1 := by
  exact polynomials_eval_zero (fun n => R.birth n) (fun n => R.death n)
    (fun n => ne_of_gt (hR.birth_nat_pos n)) (hR.2.2 hL) n

/-- Original recurrence in increment form. -/
theorem Q_false_increment_recurrence {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    C (R.birth ((n : ℤ) + 1)) * (Q R false (n + 2) - Q R false (n + 1)) =
      C (R.death ((n : ℤ) + 1)) * (Q R false (n + 1) - Q R false n) -
        X * Q R false (n + 1) := by
  have h := Q_false_recurrence hR n
  rw [map_add] at h
  linear_combination h

                                                                
theorem Q_true_increment_recurrence {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    C (R.death ((n : ℤ) + 2)) * (Q R true (n + 2) - Q R true (n + 1)) =
      C (R.birth ((n : ℤ) + 1)) * (Q R true (n + 1) - Q R true n) -
        X * Q R true (n + 1) := by
  have h := Q_true_recurrence hR n
  rw [map_add] at h
  linear_combination h

/-- The original recurrence at the reflecting endpoint, with no inverse. -/
theorem Q_false_initial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) :
    C (R.birth 0) * Q R false 1 = C (R.birth 0) - X := by
  rw [Q_false_one, hR.2.2 hL, add_zero, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (show R.birth 0 ≠ 0 by simpa using ne_of_gt (hR.birth_nat_pos 0)), map_one, one_mul]

/-- The dual recurrence retains the killing rate λ(0) at its endpoint. -/
theorem Q_true_initial {R : Rates} (hR : PositiveRates R) :
    C (R.death 1) * Q R true 1 = C (R.death 1 + R.birth 0) - X := by
  rw [Q_true_one, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (show R.death 1 ≠ 0 by simpa using ne_of_gt (hR.death_nat_succ_pos 0)), map_one, one_mul]

/-- Simultaneous polynomial identities (65), (66) of §6. -/
theorem Q_dual_relations {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (C (weight R ((n : ℤ) + 1)) * Q R false (n + 1) =
      Q R true (n + 1) - Q R true n) ∧
    (-X * Q R true n = C (R.birth n * weight R n) *
      (Q R false (n + 1) - Q R false n)) := by
  have hw (n : ℕ) : C (R.birth n * weight R n) =
      C (R.death ((n : ℤ) + 1)) * C (weight R ((n : ℤ) + 1)) := by
    rw [← map_mul]
    congr 1
    nlinarith [hR.weight_nat_detailed_balance n]
  induction n with
  | zero =>
    have hp := Q_false_initial hR hL
    have hh := Q_true_initial hR
    rw [map_add] at hh
    constructor
    · apply mul_left_cancel₀ (show C (R.death 1) ≠ (0 : Polynomial ℝ) by
        simpa using ne_of_gt (hR.death_nat_succ_pos 0))
      have hw0 := hw 0
      simp only [Nat.cast_zero, zero_add, weight_zero, mul_one] at hw0
      simp only [Nat.cast_zero, zero_add]
      rw [← mul_assoc, ← hw0]
      simp only [Q_zero]
      linear_combination hp - hh
    · simp only [Nat.cast_zero, weight_zero, mul_one, Q_zero]
      linear_combination -hp
  | succ n ih =>
    have hp := Q_false_increment_recurrence hR n
    have hh := Q_true_increment_recurrence hR n
    have hw0 := hw n
    have hw1 := hw (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hw1 ⊢
    have hnext : -X * Q R true (n + 1) =
        C (R.birth ((n : ℤ) + 1) * weight R ((n : ℤ) + 1)) *
          (Q R false (n + 2) - Q R false (n + 1)) := by
      rw [hw0] at ih
      rw [map_mul]
      linear_combination -C (weight R ((n : ℤ) + 1)) * hp + ih.2 + X * ih.1
    constructor
    · apply mul_left_cancel₀ (show C (R.death ((n : ℤ) + 1 + 1)) ≠
          (0 : Polynomial ℝ) by
        simpa [add_assoc] using ne_of_gt (hR.death_nat_succ_pos (n + 1)))
      rw [← mul_assoc, ← hw1]
      rw [map_mul] at hnext
      have he : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      rw [he, map_mul]
      have hn : n + 1 + 1 = n + 2 := by omega
      rw [hn]
      linear_combination -hnext + C (R.birth ((n : ℤ) + 1)) * ih.1 - hh
    · exact hnext

/-- Polynomial form of §6 (65). -/
theorem Q_dual_difference {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    C (weight R ((n : ℤ) + 1)) * Q R false (n + 1) =
      Q R true (n + 1) - Q R true n := (Q_dual_relations hR hL n).1

/-- Polynomial form of §6 (66), valid at x=0 as well. -/
theorem Q_dual_increment {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    -X * Q R true n = C (R.birth n * weight R n) *
      (Q R false (n + 1) - Q R false n) := (Q_dual_relations hR hL n).2

/-- Proposition 6.3(1), as an identity of polynomials rather than only
pointwise evaluations. -/
theorem Q_weighted_sum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (weight R k) * Q R false k) = Q R true n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Q_dual_difference hR hL n
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination h

/-- In particular the dual polynomial's value at zero is the finite
cumulative original weight, as stated after Proposition 6.3(2). -/
theorem Q_true_eval_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (Q R true n).eval 0 = ∑ k ∈ Finset.range (n + 1), weight R k := by
  rw [← Q_weighted_sum hR hL n]
  simp [Polynomial.eval_finsetSum, Q_false_eval_zero hR hL]

/-- A polynomial version of Proposition 6.3(2), with the factor x kept on
the left so that no exception at the origin is hidden. -/
theorem Q_dual_weighted_sum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    -X * (∑ k ∈ Finset.range n, C (dualWeight R k) * Q R true k) =
      C (R.birth 0) * (Q R false n - 1) := by
  have hstep (k : ℕ) : -X * (C (dualWeight R k) * Q R true k) =
      C (R.birth 0) * (Q R false (k + 1) - Q R false k) := by
    have h := Q_dual_increment hR hL k
    have hw : C (dualWeight R k) * C (R.birth k * weight R k) = C (R.birth 0) := by
      rw [← map_mul]
      congr 1
      simpa [mul_assoc] using dualWeight_birth_weight_nat hR k
    rw [← hw]
    linear_combination C (dualWeight R k) * h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih + hstep n

end KM

