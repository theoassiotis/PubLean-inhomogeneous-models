module

public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.ScalarBirthContour
public import InhomogeneousModels.RowSpectral
public import InhomogeneousModels.ContinuousTopProcess
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open Set
open scoped BigOperators Polynomial NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

theorem ratePolynomial_natDegree_le (a : Rates) (n : ℕ) :
    (ratePolynomial a n).natDegree ≤ n := by
  induction n with
  | zero => simp [ratePolynomial]
  | succ n ih =>
    rw [ratePolynomial]
    apply Polynomial.natDegree_mul_le.trans
    have hlinear : (1 + Polynomial.C (-(a.atSite n : ℂ)⁻¹) * Polynomial.X).natDegree ≤ 1 := by
      simp only [Polynomial.natDegree_one_add]
      exact Polynomial.natDegree_mul_le.trans (by simp)
    exact Nat.add_le_add ih hlinear

theorem ratePolynomial_coeff_eq_zero (a : Rates) {n k : ℕ} (h : n < k) :
    (ratePolynomial a n).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((ratePolynomial_natDegree_le a n).trans_lt h)

theorem ratePolynomial_top_coeff (a : Rates) (n : ℕ) :
    (ratePolynomial a n).coeff n = ∏ k ∈ Finset.range n, -(a.atSite k : ℂ)⁻¹ := by
  induction n with
  | zero => simp [ratePolynomial]
  | succ n ih =>
    have hpoly : ratePolynomial a (n + 1) = ratePolynomial a n +
        (ratePolynomial a n * Polynomial.C (-(a.atSite n : ℂ)⁻¹)) * Polynomial.X := by
      rw [ratePolynomial,mul_add,mul_one,mul_assoc]
    rw [hpoly,Polynomial.coeff_add,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,
      ratePolynomial_coeff_eq_zero a (Nat.lt_succ_self n),zero_add,ih,Finset.prod_range_succ]

/-- The lower triangular basis matrix carrying monomials to packed rate
polynomials in the first endpoint determinant of Proposition 7.11. -/
def packedBasisMatrix (a : Rates) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (ratePolynomial a i.val).coeff j.val

def packedBasisFactor (a : Rates) (n : ℕ) : ℂ :=
  ∏ i : Fin n, ∏ k ∈ Finset.range i.val, -(a.atSite k : ℂ)⁻¹

theorem det_packedBasisMatrix (a : Rates) (n : ℕ) :
    (packedBasisMatrix a n).det = packedBasisFactor a n := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_congr rfl (fun i _ => ratePolynomial_top_coeff a i.val)
  · intro i j hij
    exact ratePolynomial_coeff_eq_zero a hij

theorem packedBasisFactor_ne_zero (a : Rates) (n : ℕ) : packedBasisFactor a n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact neg_ne_zero.mpr (inv_ne_zero (a.atSite_ne_zero k))

private theorem toeplitz_monomial_basis {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) {f : ℂ → ℂ} (hf : ContinuousOn f C.trace)
    {n : ℕ} (i : Fin n) (x : ℕ) :
    toeplitz a C f i.val x = ∑ k : Fin n, (ratePolynomial a i.val).coeff k.val *
      toeplitz a C (fun w => w ^ k.val * f w) 0 x := by
  have hpoly (w : ℂ) : p a i.val w = ∑ k : Fin n, (ratePolynomial a i.val).coeff k.val * w ^ k.val := by
    rw [← eval_ratePolynomial,Polynomial.eval_eq_sum_range'
      ((ratePolynomial_natDegree_le a i.val).trans_lt i.isLt)]
    exact (Fin.sum_univ_eq_sum_range _ n).symm
  have hfun : (fun w => p a i.val w / p a (x + 1) w * f w) =
      (fun w => ∑ k : Fin n, (ratePolynomial a i.val).coeff k.val *
        (p a 0 w / p a (x + 1) w * (w ^ k.val * f w))) := by
    funext w
    rw [hpoly,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [p_zero,div_eq_mul_inv,one_mul]
    ring
  have hcont (k : Fin n) : ContinuousOn
      (fun w => (ratePolynomial a i.val).coeff k.val *
        (p a 0 w / p a (x + 1) w * (w ^ k.val * f w))) C.trace := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.mul
    · exact (differentiable_p a 0).continuous.continuousOn.div
        (differentiable_p a (x + 1)).continuous.continuousOn
        (fun _ hw => p_ne_zero_of_ne_rates a _ (fun k _ he => (hC k).1 (he ▸ hw)))
    · exact (continuousOn_id.pow _).mul hf
  unfold toeplitz
  rw [hfun,C.integral_finset_sum Finset.univ _ (fun k _ => hcont k)]
  simp_rw [C.integral_const_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The initial packed determinant in the proof of Proposition 7.11 becomes
the determinant of the monomial contour endpoint functions. -/
theorem rowMinor_packed_monomial_det {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) {f : ℂ → ℂ} (hf : ContinuousOn f C.trace)
    {n : ℕ} (x : W n) :
    rowMinor a C f (packedRow n) x = packedBasisFactor a n *
      (Matrix.of (fun i j : Fin n => toeplitz a C (fun w => w ^ i.val * f w) 0 (x.val j))).det := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    toeplitz a C (fun w => w ^ i.val * f w) 0 (x.val j)
  have hmatrix : (fun i j : Fin n => toeplitz a C f i.val (x.val j)) = packedBasisMatrix a n * A := by
    ext i j
    exact toeplitz_monomial_basis hC hf i (x.val j)
  calc
    _ = (packedBasisMatrix a n * A).det := congrArg Matrix.det hmatrix
    _ = _ := by rw [Matrix.det_mul,det_packedBasisMatrix]; rfl

private theorem prod_adjacent_ratios {m : ℕ} (h : Fin (m + 1) → ℂ) (hh : ∀ i, h i ≠ 0) :
    (∏ i : Fin m, h i.succ / h i.castSucc) = h (Fin.last m) / h 0 := by
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => hh i.castSucc)) (hh 0)).mpr
  have heq := (Fin.prod_univ_succ h).symm.trans (Fin.prod_univ_castSucc h)
  simpa only [mul_comm] using heq

/-- The h factors telescope through an arbitrary finite observation history. -/
theorem h_transform_history {τ S : Type*} [Zero τ]
    (h : S → ℂ) (hh : ∀ x, h x ≠ 0) (K : τ → τ → S → S → ℂ)
    (initial : S) {m : ℕ} (times : Fin (m + 1) → τ) (states : Fin (m + 1) → S) :
    finiteHistoryWeight (fun s t x y => h y / h x * K s t x y) initial times states =
      h (states (Fin.last m)) / h initial * finiteHistoryWeight K initial times states := by
  unfold finiteHistoryWeight
  rw [Finset.prod_mul_distrib,prod_adjacent_ratios (fun i => h (states i)) (fun i => hh _)]
  field_simp [hh initial,hh (states 0)]

/-- The Markov product (12) in the first step of Proposition 7.11, before
the two endpoint basis changes. -/
theorem row_history_telescope {τ : Type*} [Zero τ] (a : Rates) (C : Contour)
    (F : τ → τ → ℂ → ℂ) {n m : ℕ} (times : Fin (m + 1) → τ)
    (states : Fin (m + 1) → W n) :
    finiteHistoryWeight (fun s t => rowTransition a C (F s t)) (packedRow n) times states =
      (rowH a n (states (Fin.last m)) : ℂ) / (rowH a n (packedRow n) : ℂ) *
        (rowMinor a C (F 0 (times 0)) (packedRow n) (states 0) *
          ∏ i : Fin m, rowMinor a C (F (times i.castSucc) (times i.succ))
            (states i.castSucc) (states i.succ)) := by
  have hK : (fun s t => rowTransition a C (F s t)) =
      (fun s t x y => (rowH a n y : ℂ) / (rowH a n x : ℂ) * rowMinor a C (F s t) x y) := by
    funext s t x y
    exact rowTransition_eq_rowHKernel a C (F s t) x y
  rw [hK]
  exact h_transform_history (fun x : W n => (rowH a n x : ℂ))
    (rowH_cast_ne_zero a) (fun s t => rowMinor a C (F s t)) (packedRow n) times states

theorem rowMinor_packed_rowPhi_det {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (t : ℝ) {n : ℕ} (x : W n) :
    rowMinor a C (birthSymbol t) (packedRow n) x = packedBasisFactor a n *
      (Matrix.of (fun i j : Fin n => rowPhi a C t i.val (x.val j))).det :=
  rowMinor_packed_monomial_det hC (continuous_birthSymbol t).continuousOn x

/-- Multiplication of the Taylor coefficients of p_x by the inverse symbol.
Its constant coefficient is one in the source endpoint basis change. -/
def terminalCoefficient (a : Rates) (e : ℕ → ℂ) (i x : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (i + 1), e (i - k) * (ratePolynomial a x).coeff k

private def terminalBasisMatrix (e : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => if k ≤ i then e (i.val - k.val) else 0

private theorem terminalCoefficient_matrix (a : Rates) (e : ℕ → ℂ) {n : ℕ} (x : W n) :
    (Matrix.of (fun i j : Fin n => terminalCoefficient a e i.val (x.val j))) =
      terminalBasisMatrix e n * (Matrix.of (fun i j : Fin n => (ratePolynomial a (x.val j)).coeff i.val)) := by
  ext i j
  symm
  change (∑ k : Fin n, (if k.val ≤ i.val then e (i.val - k.val) else 0) *
      (ratePolynomial a (x.val j)).coeff k.val) = terminalCoefficient a e i.val (x.val j)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (if k ≤ i.val then e (i.val - k) else 0) * (ratePolynomial a (x.val j)).coeff k) n]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1),
        (if k ≤ i.val then e (i.val - k) else 0) * (ratePolynomial a (x.val j)).coeff k := by
      apply (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) ?_).symm
      intro k _ hk
      simp only [Finset.mem_range,not_lt] at hk
      rw [ite_eq_right (by omega),zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

/-- The terminal change of basis in Proposition 7.11 has determinant one. -/
theorem terminalCoefficient_det (a : Rates) {e : ℕ → ℂ} (he : e 0 = 1)
    {n : ℕ} (x : W n) :
    (Matrix.of (fun i j : Fin n => terminalCoefficient a e i.val (x.val j))).det =
      (Matrix.of (fun i j : Fin n => (ratePolynomial a (x.val j)).coeff i.val)).det := by
  rw [terminalCoefficient_matrix,Matrix.det_mul]
  have hdet : (terminalBasisMatrix e n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp [terminalBasisMatrix,he]
    · intro i j hij
      have hij' : i < j := hij
      simp only [terminalBasisMatrix,not_le.mpr hij',ite_false]
  rw [hdet,one_mul]

def coefficientSign (n : ℕ) : ℂ := ∏ i : Fin n, (-1 : ℂ) ^ i.val

theorem coefficientSign_ne_zero (n : ℕ) : coefficientSign n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (by norm_num))

theorem rowH_eq_terminalCoefficient_det (a : Rates) {e : ℕ → ℂ} (he : e 0 = 1)
    {n : ℕ} (x : W n) :
    (rowH a n x : ℂ) = coefficientSign n *
      (Matrix.of (fun i j : Fin n => terminalCoefficient a e i.val (x.val j))).det := by
  rw [terminalCoefficient_det a he x,rowH_eq_rateCoefficientDet]
  exact Matrix.det_mul_column (fun i : Fin n => (-1 : ℂ) ^ i.val)
    (Matrix.of (fun i j : Fin n => (ratePolynomial a (x.val j)).coeff i.val))

theorem rowH_packed_eq_sign_basisFactor (a : Rates) (n : ℕ) :
    (rowH a n (packedRow n) : ℂ) = coefficientSign n * packedBasisFactor a n := by
  have h := rowH_eq_terminalCoefficient_det a (e := fun k => if k = 0 then 1 else 0)
    (by simp) (packedRow n)
  rw [terminalCoefficient_det] at h
  · rw [h]
    congr 1
    have htranspose : (Matrix.of (fun i j : Fin n =>
        (ratePolynomial a ((packedRow n).val j)).coeff i.val)) = (packedBasisMatrix a n).transpose := rfl
    rw [htranspose,Matrix.det_transpose,det_packedBasisMatrix]
  · simp

theorem rowPsi_eq_terminalCoefficient (a : Rates) (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (t : ℝ) (i x : ℕ) :
    rowPsi a I t i x = terminalCoefficient a (fun k => (t : ℂ) ^ k / (k.factorial : ℂ)) i x := by
  rw [rowPsi_eq_taylor_coeff a I hI t i x]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The terminal contour endpoint determinant is the coefficient
determinant up to the source's row-wise signs. -/
theorem rowH_eq_rowPsi_det (a : Rates) (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (t : ℝ) {n : ℕ} (x : W n) :
    (rowH a n x : ℂ) = coefficientSign n *
      (Matrix.of (fun i j : Fin n => rowPsi a I t i.val (x.val j))).det := by
  simp_rw [rowPsi_eq_terminalCoefficient a I hI t]
  exact rowH_eq_terminalCoefficient_det a (by simp) x

/-- Proposition 7.11's literal endpoint determinant history, in continuous
time. The two basis determinants and the packed h normalization cancel,
so the normalized endpoint convention gives Z=1. -/
theorem proposition711_continuous_history {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (states : Fin (m + 1) → W n) :
    finiteHistoryWeight (fun s t => rowTransition a C (continuousSymbol s t))
      (packedRow n) times states =
      (Matrix.of (fun i j : Fin n => rowPhi a C (times 0) i.val ((states 0).val j))).det *
        (∏ r : Fin m, rowMinor a C (continuousSymbol (times r.castSucc) (times r.succ))
          (states r.castSucc) (states r.succ)) *
      (Matrix.of (fun i j : Fin n => rowPsi a I (times (Fin.last m)) i.val
        ((states (Fin.last m)).val j))).det := by
  rw [row_history_telescope]
  have hinitial := rowMinor_packed_rowPhi_det hC (times 0) (states 0)
  have hsymbol : continuousSymbol 0 (times 0) = birthSymbol (times 0) := by
    unfold continuousSymbol
    simp
  rw [hsymbol,hinitial,rowH_eq_rowPsi_det a I hI (times (Fin.last m)),
    rowH_packed_eq_sign_basisFactor]
  field_simp [coefficientSign_ne_zero n,packedBasisFactor_ne_zero a n]

/-- The endpoint basis changes for an arbitrary symbol history. Identifying
an inverse-symbol contour endpoint with these Taylor coefficients is kept
as a separate analytic input for the discrete branch. -/
theorem proposition711_history_of_coefficients {τ : Type*} [Zero τ]
    {a : Rates} {C : Contour} (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside)
    (F : τ → τ → ℂ → ℂ) {e : ℕ → ℂ} (he : e 0 = 1)
    {n m : ℕ} (times : Fin (m + 1) → τ) (states : Fin (m + 1) → W n)
    (hf : ContinuousOn (F 0 (times 0)) C.trace) :
    finiteHistoryWeight (fun s t => rowTransition a C (F s t)) (packedRow n) times states =
      (Matrix.of (fun i j : Fin n =>
        toeplitz a C (fun w => w ^ i.val * F 0 (times 0) w) 0 ((states 0).val j))).det *
        (∏ r : Fin m, rowMinor a C (F (times r.castSucc) (times r.succ))
          (states r.castSucc) (states r.succ)) *
      (Matrix.of (fun i j : Fin n => terminalCoefficient a e i.val
        ((states (Fin.last m)).val j))).det := by
  rw [row_history_telescope,rowMinor_packed_monomial_det hC hf,
    rowH_eq_terminalCoefficient_det a he,rowH_packed_eq_sign_basisFactor]
  field_simp [coefficientSign_ne_zero n,packedBasisFactor_ne_zero a n]

                                                                     
                                                            
theorem proposition711_continuous {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (N m : ℕ) (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (states : Fin (m + 1) → W (N + 1)) :
    (((packedContinuousPathMeasure a) {z | ∀ r,
      topRow ((z (times r)).truncate (N + 1)) = states r}).toReal : ℂ) =
      (Matrix.of (fun i j : Fin (N + 1) => rowPhi a C (times 0) i.val ((states 0).val j))).det *
        (∏ r : Fin m, rowMinor a C (continuousSymbol (times r.castSucc) (times r.succ))
          (states r.castSucc) (states r.succ)) *
      (Matrix.of (fun i j : Fin (N + 1) => rowPsi a I (times (Fin.last m)) i.val
        ((states (Fin.last m)).val j))).det := by
  rw [packedContinuous_row_fdd a C hC N m times htimes states]
  exact proposition711_continuous_history hC I hI times states

end InhomogeneousModels
