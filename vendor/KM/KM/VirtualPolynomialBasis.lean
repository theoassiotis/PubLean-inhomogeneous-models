module

public import KM.FiniteAlternatingEnsemble
public import KM.PolynomialBranching

/-!
# Polynomial coefficient rows for the actual alternating transfers

Source: arXiv:1709.10444v2, Proposition 6.3(1),(2).  These finite prefix
identities identify the real part of the propagated virtual rows.  They use
the actual rate weights, including the minus sign in the Up transfer and
the factor birth(0). No spectral measure or infinite Gram limit is assumed.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
open Polynomial
namespace KM.VirtualPolynomialBasis
open FiniteAlternatingEnsemble

theorem sum_fin_prefix (f : ℕ → ℝ) {x B : ℕ} (hx : x ≤ B) :
    (∑ k : Fin B, if k.val < x then f k.val else 0) =
      ∑ k ∈ Finset.range x, f k := by
  change (∑ k : Fin B, (fun n : ℕ => if n < x then f n else 0) k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < x then f n else 0) B]
  calc
    (∑ k ∈ Finset.range B, if k < x then f k else 0) =
        ∑ k ∈ Finset.range x, if k < x then f k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hx)
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [show ¬ k < x by omega]
    _ = _ := Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

theorem same_prefix {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (x j : ℕ) :
    (∑ k ∈ Finset.range (x + 1), weight R k * (Q R false k).coeff j) =
      (Q R true x).coeff j := by
  simpa only [finsetSum_coeff, coeff_C_mul] using
    congrArg (fun p : Polynomial ℝ => p.coeff j) (Q_weighted_sum hR hL x)

theorem up_prefix {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (x j : ℕ) :
    (∑ k ∈ Finset.range x, (-dualWeight R k) * (Q R true k).coeff j) =
      R.birth 0 * (Q R false x).coeff (j + 1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (j + 1))
    (Q_dual_weighted_sum hR hL x)
  simp only [neg_mul, coeff_neg, coeff_X_mul, finsetSum_coeff, coeff_C_mul,
    coeff_sub, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    sub_zero] at h
  simpa only [neg_mul, Finset.sum_neg_distrib] using h

/-- The genuine finite real-site coefficient row. -/
def coefficientRow (R : Rates) (dual : Bool) (B j : ℕ) : Fin B → ℝ :=
  fun k => (Q R dual k.val).coeff j

theorem coefficientRow_same {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B j : ℕ) :
    coefficientRow R false B j ᵥ* sameReal R B = coefficientRow R true B j := by
  funext x
  change (∑ k : Fin B, _ * _) = _
  have he (k : Fin B) : coefficientRow R false B j k * sameReal R B k x =
      if k.val < x.val + 1 then weight R k.val * (Q R false k.val).coeff j else 0 := by
    simp only [coefficientRow, sameReal]
    by_cases h : k ≤ x
    · simp [h, show k.val < x.val + 1 by exact Nat.lt_succ_iff.mpr h, mul_comm]
    · simp [h, show ¬ k.val < x.val + 1 by exact fun hh => h (Nat.lt_succ_iff.mp hh)]
  simp_rw [he]
  rw [sum_fin_prefix (fun k => weight R k * (Q R false k).coeff j) (x := x.val + 1) (by have := x.isLt; omega)]
  exact same_prefix hR hL x.val j

theorem coefficientRow_up {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B j : ℕ) :
    coefficientRow R true B j ᵥ* upReal R B =
      fun x => R.birth 0 * coefficientRow R false B (j + 1) x := by
  funext x
  change (∑ k : Fin B, _ * _) = _
  have he (k : Fin B) : coefficientRow R true B j k * upReal R B k x =
      if k.val < x.val then (-dualWeight R k.val) * (Q R true k.val).coeff j else 0 := by
    simp only [coefficientRow, upReal]
    by_cases h : k < x <;> simp [h, mul_comm]
  simp_rw [he]
  rw [sum_fin_prefix (fun k => (-dualWeight R k) * (Q R true k).coeff j) (x := x.val) (Nat.le_of_lt x.isLt)]
  exact up_prefix hR hL x.val j

/-- Embed a real-site row by zero on every distinct virtual site. -/
def realRow {B : ℕ} (Q : ℕ) (v : Fin B → ℝ) : Fin (B + Q) → ℝ :=
  fun a => if h : a.val < B then v ⟨a.val, h⟩ else 0

@[simp] theorem realRow_real {B Q : ℕ} (v : Fin B → ℝ) (a : Fin B) :
    realRow Q v (Fin.castAdd Q a) = v a := by simp [realRow, a.isLt]

@[simp] theorem realRow_dummy {B Q : ℕ} (v : Fin B → ℝ) (a : Fin Q) :
    realRow Q v (Fin.natAdd B a) = 0 := by simp [realRow]

/-- Appending the fixed dummy identity block preserves real row propagation
exactly; in particular no extra real-to-virtual term is present. -/
theorem realRow_vecMul_padded {B Q : ℕ} (v : Fin B → ℝ)
    (A : Matrix (Fin B) (Fin B) ℝ) :
    realRow Q v ᵥ* paddedTransfer A = realRow Q (v ᵥ* A) := by
  funext a
  change (∑ k : Fin (B + Q), realRow Q v k * paddedTransfer A k a) = _
  rw [Fin.sum_univ_add]
  by_cases ha : a.val < B
  · simp [paddedTransfer, ha, realRow, Matrix.vecMul, dotProduct]
  · simp [paddedTransfer, ha, realRow]

theorem padded_coefficientRow_same {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q j : ℕ) :
    realRow Q (coefficientRow R false B j) ᵥ* paddedTransfer (sameReal R B) =
      realRow Q (coefficientRow R true B j) := by
  rw [realRow_vecMul_padded, coefficientRow_same hR hL]

theorem padded_coefficientRow_up {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q j : ℕ) :
    realRow Q (coefficientRow R true B j) ᵥ* paddedTransfer (upReal R B) =
      realRow Q (fun x => R.birth 0 * coefficientRow R false B (j + 1) x) := by
  rw [realRow_vecMul_padded, coefficientRow_up hR hL]

/-- Each virtual site is a distinct permanent identity row. -/
def dummyRow (B : ℕ) {Q : ℕ} (q : Fin Q) : Fin (B + Q) → ℝ :=
  fun a => if a = Fin.natAdd B q then 1 else 0

theorem dummyRow_vecMul_padded {B Q : ℕ} (q : Fin Q)
    (A : Matrix (Fin B) (Fin B) ℝ) :
    dummyRow B q ᵥ* paddedTransfer A = dummyRow B q := by
  funext a
  simp only [Matrix.vecMul, dotProduct, dummyRow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  dsimp only [paddedTransfer]
  rw [dite_eq_right (show ¬ (Fin.natAdd B q).val < B by simp)]
  simp only [eq_comm]

theorem initialInjection_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q : ℕ) :
    initialInjection B Q = realRow Q (coefficientRow R false B 0) := by
  funext a
  by_cases ha : a.val < B
  · simpa [initialInjection, realRow, coefficientRow, ha, coeff_zero_eq_eval_zero] using
      (Q_false_eval_zero hR hL a.val).symm
  · simp [initialInjection, realRow, ha]

theorem upInjection_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q q : ℕ) :
    upInjection B Q q = fun a => (-1 : ℝ) ^ q *
      realRow Q (coefficientRow R false B 0) a := by
  rw [← initialInjection_eq hR hL]
  funext a
  by_cases ha : a.val < B <;> simp [upInjection, initialInjection, ha]

theorem sameInjection_eq {B Q q : ℕ} (hq : q < Q) :
    sameInjection B Q q = dummyRow B (⟨q, hq⟩ : Fin Q) := by
  funext a
  simp only [sameInjection, dummyRow, Fin.ext_iff, Fin.val_natAdd]

end KM.VirtualPolynomialBasis
