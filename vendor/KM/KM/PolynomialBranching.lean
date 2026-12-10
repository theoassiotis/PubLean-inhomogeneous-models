module

public import KM.MultivariatePolynomial
public import KM.PolynomialLemmas
public import DetStructures.Harmonic

   
                                                            

                                                                  
                                                                       
                                                                         
                                                                           

                                                                             
                                                                        
                                                                         
                                                             
  
@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace KM.PolynomialBranching

/-- Natural-number rows between consecutive entries of an upper row. -/
def upRows {k : ℕ} (ν : Fin (k + 1) → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (ν i.castSucc) (ν i.succ)

@[simp] theorem mem_upRows {k : ℕ} (ν : Fin (k + 1) → ℕ) (y : Fin k → ℕ) :
    y ∈ upRows ν ↔ ∀ i, ν i.castSucc ≤ y i ∧ y i < ν i.succ := by
  simp [upRows]

/-- Lower bounds for the same-size interlacing intervals: zero first, then
one plus the preceding upper coordinate. -/
def sameLower {k : ℕ} (ν : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons 0 (fun i : Fin k => ν i.castSucc + 1)

/-- Positive-length natural rows for same-size branching. -/
def sameRows {k : ℕ} (ν : Fin (k + 1) → ℕ) : Finset (Fin (k + 1) → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (sameLower ν i) (ν i + 1)

@[simp] theorem mem_sameRows {k : ℕ} (ν y : Fin (k + 1) → ℕ) :
    y ∈ sameRows ν ↔ ∀ i, sameLower ν i ≤ y i ∧ y i ≤ ν i := by
  simp [sameRows]

                                                                  
def value (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) : ℝ :=
  MvPolynomial.eval (fun _ => 0) (MultivariatePolynomial.normalizedQExtension R dual ν)

theorem value_eq_coefficientDet (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    value R dual ν = PackedPolynomial.scalar R k *
      (Matrix.of fun i j : Fin k => (Q R dual (ν i)).coeff j.val).det :=
  MultivariatePolynomial.eval_zero_normalizedQExtension R dual ν

/-- Row multilinearity expands a determinant into independent finite row
choices, extracting exactly the product of the row weights. -/
theorem determinant_row_sums {k : ℕ} (s : Fin k → Finset ℕ)
    (w : ℕ → ℝ) (f : ℕ → Fin k → ℝ) :
    (Matrix.of fun i j : Fin k => ∑ z ∈ s i, w z * f z j).det =
      ∑ y ∈ Fintype.piFinset s, (∏ i : Fin k, w (y i)) *
        (Matrix.of fun i j : Fin k => f (y i) j).det := by
  let D := (Matrix.detRowAlternating : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ).toMultilinearMap
  have he : (Matrix.of fun i j : Fin k => ∑ z ∈ s i, w z * f z j) =
      (fun i => ∑ z ∈ s i, w z • f z) := by
    ext i j
    simp [Finset.sum_apply]
  rw [he]
  change D (fun i => ∑ z ∈ s i, w z • f z) = _
  rw [D.map_sum_finset]
  apply Finset.sum_congr rfl
  intro y _
  exact D.map_smul_univ (fun i => w (y i)) (fun i => f (y i))

/-- The finite original-to-dual increment identity with the endpoint constant
cleared, before taking any coefficient. -/
theorem Q_false_gap {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (a b : ℕ) (hab : a ≤ b) :
    C (R.birth 0) * (Q R false b - Q R false a) =
      -X * ∑ z ∈ Finset.Ico a b, C (dualWeight R z) * Q R true z := by
  have ha := Q_dual_weighted_sum hR hL a
  have hb := Q_dual_weighted_sum hR hL b
  rw [Finset.sum_Ico_eq_sub _ hab]
  linear_combination ha - hb

theorem Q_false_gap_coefficient {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (a b j : ℕ) (hab : a ≤ b) :
    (-R.birth 0) * ((Q R false b).coeff (j + 1) - (Q R false a).coeff (j + 1)) =
      ∑ z ∈ Finset.Ico a b, dualWeight R z * (Q R true z).coeff j := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (j + 1))
    (Q_false_gap hR hL a b hab)
  simp only [coeff_C_mul, coeff_sub, neg_mul, coeff_neg, coeff_X_mul,
    finsetSum_coeff] at h
  linarith

/-- The same-size weighted polynomial gap identity. -/
theorem Q_true_gap {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (a b : ℕ) (hab : a ≤ b) :
    Q R true b - Q R true a =
      ∑ z ∈ Finset.Ico (a + 1) (b + 1), C (weight R z) * Q R false z := by
  rw [Finset.sum_Ico_eq_sub _ (by omega), Q_weighted_sum hR hL b,
    Q_weighted_sum hR hL a]

theorem upRows_strictMono {k : ℕ} {ν : Fin (k + 1) → ℕ} (hν : StrictMono ν)
    {y : Fin k → ℕ} (hy : y ∈ upRows ν) : StrictMono y :=
  DetStructures.interlaces_strictMono hν ((mem_upRows ν y).mp hy)

theorem sameRows_strictMono {k : ℕ} {ν y : Fin (k + 1) → ℕ}
    (hy : y ∈ sameRows ν) : StrictMono y := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h := (mem_sameRows ν y).mp hy
  have h0 := (h i.castSucc).2
  have h1 := (h i.succ).1
  simp only [sameLower, Fin.cons_succ] at h1
  omega

/-- The unnormalized coefficient determinant in (69), with its endpoint
constant cleared rather than divided out. -/
theorem up_coefficient_determinant {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    (-R.birth 0) ^ k *
      (Matrix.of fun i j : Fin (k + 1) => (Q R false (ν i)).coeff j.val).det =
      ∑ y ∈ upRows ν, (∏ i : Fin k, dualWeight R (y i)) *
        (Matrix.of fun i j : Fin k => (Q R true (y i)).coeff j.val).det := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j => (Q R false (ν i)).coeff j.val
  have hc : ∀ i, A i 0 = 1 := by
    intro i
    change (Q R false (ν i)).coeff 0 = 1
    rw [coeff_zero_eq_eval_zero, Q_false_eval_zero hR hL]
  have hd := DetStructures.determinant_row_differences A hc
  have hs := Matrix.det_mul_column (fun _ : Fin k => -R.birth 0)
    (fun i j : Fin k => A i.succ j.succ - A i.castSucc j.succ)
  simp only [Finset.prod_const, Finset.card_fin] at hs
  have he : (Matrix.of fun i j : Fin k =>
      (-R.birth 0) * (A i.succ j.succ - A i.castSucc j.succ)) =
      (Matrix.of fun i j : Fin k => ∑ z ∈ Finset.Ico (ν i.castSucc) (ν i.succ),
        dualWeight R z * (Q R true z).coeff j.val) := by
    ext i j
    exact Q_false_gap_coefficient hR hL _ _ j.val
      (hν.monotone (Fin.castSucc_le_succ i))
  change (-R.birth 0) ^ k * A.det = _
  rw [hd, ← hs, he, determinant_row_sums]
  rfl

                                                                        
                                                                  
theorem original_branching_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    value R false ν = ∑ y ∈ upRows ν,
      (∏ i : Fin k, dualWeight R (y i)) * value R true y := by
  rw [value_eq_coefficientDet, PackedPolynomial.scalar_succ, mul_assoc,
    up_coefficient_determinant hR hL ν hν, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [value_eq_coefficientDet]
  ring

/-- The coefficient determinant in (70) is expanded over its actual bounded
same-size interlacing intervals. -/
theorem same_coefficient_determinant {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    (Matrix.of fun i j : Fin (k + 1) => (Q R true (ν i)).coeff j.val).det =
      ∑ y ∈ sameRows ν, (∏ i : Fin (k + 1), weight R (y i)) *
        (Matrix.of fun i j : Fin (k + 1) => (Q R false (y i)).coeff j.val).det := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j => (Q R true (ν i)).coeff j.val
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i => Fin.cases (A 0) (fun l j => A l.succ j - A l.castSucc j) i
  have hAB : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [B])
  have he : B = (Matrix.of fun i j : Fin (k + 1) =>
      ∑ z ∈ Finset.Ico (sameLower ν i) (ν i + 1),
        weight R z * (Q R false z).coeff j.val) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := congrArg (fun p : Polynomial ℝ => p.coeff j.val)
        (Q_weighted_sum hR hL (ν 0))
      simpa only [B, A, Matrix.of_apply, Fin.cases_zero, sameLower, Fin.cons_zero,
        Nat.Ico_zero_eq_range, finsetSum_coeff, coeff_C_mul] using h.symm
    · have h := congrArg (fun p : Polynomial ℝ => p.coeff j.val)
        (Q_true_gap hR hL (ν i.castSucc) (ν i.succ)
          (hν.monotone (Fin.castSucc_le_succ i)))
      simpa only [B, A, Matrix.of_apply, Fin.cases_succ, sameLower, Fin.cons_succ,
        coeff_sub, finsetSum_coeff, coeff_C_mul] using h
  change A.det = _
  rw [hAB, he, determinant_row_sums]
  rfl

/-- The same row-length scalar occurs on both sides of (70). -/
theorem dual_branching_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    value R true ν = ∑ y ∈ sameRows ν,
      (∏ i : Fin (k + 1), weight R (y i)) * value R false y := by
  rw [value_eq_coefficientDet, same_coefficient_determinant hR hL ν hν, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [value_eq_coefficientDet]
  ring


end KM.PolynomialBranching
