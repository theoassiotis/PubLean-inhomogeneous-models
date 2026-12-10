module

public import InhomogeneousModels.RowGibbs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open scoped BigOperators Polynomial

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The polynomial in Definition 2.1, before evaluating its argument. -/
def ratePolynomial (a : Rates) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => ratePolynomial a n *
    (1 + Polynomial.C (-(a.atSite n : ℂ)⁻¹) * Polynomial.X)

theorem eval_ratePolynomial (a : Rates) (n : ℕ) (z : ℂ) :
    (ratePolynomial a n).eval z = p a n z := by
  induction n with
  | zero => simp [ratePolynomial]
  | succ n ih =>
    simp only [ratePolynomial, p_succ, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, ih]
    rw [div_eq_mul_inv]
    ring

private theorem iteratedDeriv_eval_polynomial (P : Polynomial ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w => P.eval w) z = (Polynomial.derivative^[k] P).eval z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih, Polynomial.deriv, Function.iterate_succ_apply']

theorem iteratedDeriv_p_zero (a : Rates) (x k : ℕ) :
    iteratedDeriv k (p a x) 0 = (k.factorial : ℂ) * (ratePolynomial a x).coeff k := by
  rw [← funext (eval_ratePolynomial a x), iteratedDeriv_eval_polynomial,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

/-- The sign-adjusted Taylor coefficient used in (101). -/
def rateCoefficient (a : Rates) (k x : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * (ratePolynomial a x).coeff k

@[simp] theorem rateCoefficient_zero (a : Rates) (x : ℕ) :
    rateCoefficient a 0 x = 1 := by
  simp only [rateCoefficient, pow_zero, one_mul, Polynomial.coeff_zero_eq_eval_zero, eval_ratePolynomial]
  simp [p]

theorem rateCoefficient_step (a : Rates) (k x : ℕ) :
    rateCoefficient a (k + 1) (x + 1) =
      rateCoefficient a (k + 1) x + (a.atSite x : ℂ)⁻¹ * rateCoefficient a k x := by
  simp only [rateCoefficient, ratePolynomial, mul_add, mul_one, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, pow_succ]
  ring

private theorem rateCoefficient_prefix (a : Rates) (k x : ℕ) :
    (∑ m ∈ Finset.range x, (a.atSite m : ℂ)⁻¹ * rateCoefficient a k m) =
      rateCoefficient a (k + 1) x := by
  induction x with
  | zero => simp [rateCoefficient, ratePolynomial, Polynomial.coeff_one]
  | succ x ih => rw [Finset.sum_range_succ, ih, rateCoefficient_step]

private theorem rateCoefficient_interval (a : Rates) (k : ℕ) {u v : ℕ} (huv : u ≤ v) :
    (∑ m ∈ Finset.Ico u v, (a.atSite m : ℂ)⁻¹ * rateCoefficient a k m) =
      rateCoefficient a (k + 1) v - rateCoefficient a (k + 1) u := by
  rw [← rateCoefficient_prefix a k v, ← rateCoefficient_prefix a k u,
    ← Finset.sum_range_add_sum_Ico _ huv]
  abel

/-- The coefficient determinant in (101), in increasing order of degrees. -/
def rateCoefficientDet (a : Rates) {n : ℕ} (x : Fin n → ℕ) : ℂ :=
  (Matrix.of (fun i j : Fin n => rateCoefficient a i.val (x j))).det

private theorem rateCoefficientDet_interval (a : Rates) {n : ℕ} (y : W (n + 1)) :
    rateCoefficientDet a y.val =
      (Matrix.of (fun i j : Fin n =>
        ∑ m ∈ Finset.Ico (y.val j.castSucc) (y.val j.succ),
          (a.atSite m : ℂ)⁻¹ * rateCoefficient a i.val m)).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun i j => Fin.cases (rateCoefficient a i.val (y.val 0)) (fun k =>
      rateCoefficient a i.val (y.val k.succ) - rateCoefficient a i.val (y.val k.castSucc)) j
  have hdet : rateCoefficientDet a y.val = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℂ))
    · intro i
      rfl
    · intro i j
      simp only [B, Fin.cases_succ, one_mul, Matrix.of_apply]
      abel
  rw [hdet, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [B, Fin.cases_zero, Fin.val_zero, rateCoefficient_zero, pow_zero, one_mul]
    congr 1
    ext i j
    simp only [Fin.succAbove_zero]
    exact (rateCoefficient_interval a i.val (y.property
      (Fin.castSucc_lt_succ (i := j))).le).symm
  · intro j _ hj
    revert hj
    refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
    simp [B]
  · simp

private theorem rawInterlacing_strictMono {n : ℕ} (y : W (n + 1))
    {x : Fin n → ℕ} (hx : Interlaces x y.val) : StrictMono x := by
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  exact (hx i).2.trans_le ((y.property.monotone hle).trans (hx j).1)

private theorem rateCoefficientDet_recursion (a : Rates) {n : ℕ} (y : W (n + 1)) :
    rateCoefficientDet a y.val =
      ∑ x ∈ interlacingRows y, (∏ i, (a.atSite (x.val i) : ℂ)⁻¹) *
        rateCoefficientDet a x.val := by
  let I : Fin n → Finset ℕ := fun j => Finset.Ico (y.val j.castSucc) (y.val j.succ)
  let F : Fin n → ℕ → (Fin n → ℂ) := fun _ m i =>
    (a.atSite m : ℂ)⁻¹ * rateCoefficient a i.val m
  have hexpand := (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_sum_finset F I
  change (Matrix.det (fun j : Fin n => ∑ m ∈ I j, F j m)) =
    ∑ x ∈ Fintype.piFinset I, Matrix.det (fun j : Fin n => F j (x j)) at hexpand
  rw [rateCoefficientDet_interval, ← Matrix.det_transpose]
  have hmatrix : Matrix.transpose (Matrix.of (fun i j : Fin n =>
      ∑ m ∈ Finset.Ico (y.val j.castSucc) (y.val j.succ),
        (a.atSite m : ℂ)⁻¹ * rateCoefficient a i.val m)) =
      (fun j : Fin n => ∑ m ∈ I j, F j m) := by
    ext j i
    simp [I, F, Finset.sum_apply]
  change (Matrix.transpose (Matrix.of (fun i j : Fin n =>
      ∑ m ∈ Finset.Ico (y.val j.castSucc) (y.val j.succ),
        (a.atSite m : ℂ)⁻¹ * rateCoefficient a i.val m))).det = _
  rw [hmatrix, hexpand]
  have hlegal (x : Fin n → ℕ) (hx : x ∈ Fintype.piFinset I) : Interlaces x y.val :=
    fun j => Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx j)
  apply Finset.sum_bij (fun x hx => (⟨x, rawInterlacing_strictMono y (hlegal x hx)⟩ : W n))
  · intro x hx
    exact (mem_interlacingRows _ _).mpr (hlegal x hx)
  · intro x hx w hw heq
    exact congrArg Subtype.val heq
  · intro x hx
    have h := (mem_interlacingRows y x).mp hx
    refine ⟨x.val, Fintype.mem_piFinset.mpr (fun j => Finset.mem_Ico.mpr (h j)), ?_⟩
    exact Subtype.ext rfl
  · intro x hx
    let A := Matrix.of (fun i j : Fin n => rateCoefficient a i.val (x j))
    change Matrix.det (fun j i => (a.atSite (x j) : ℂ)⁻¹ * A.transpose j i) =
      (∏ i, (a.atSite (x i) : ℂ)⁻¹) * A.det
    exact (Matrix.det_mul_column (fun j => (a.atSite (x j) : ℂ)⁻¹) A.transpose).trans
      (congrArg (fun d => (∏ i, (a.atSite (x i) : ℂ)⁻¹) * d) (Matrix.det_transpose A))

/-- The finite interlacing recursion of Definition 4.7 gives the
coefficient determinant appearing in Lemma 7.10. -/
theorem rowH_eq_rateCoefficientDet (a : Rates) {n : ℕ} (x : W n) :
    (rowH a n x : ℂ) = rateCoefficientDet a x.val := by
  induction n with
  | zero => rw [rowH_zero, Complex.ofReal_one, rateCoefficientDet, Matrix.det_fin_zero]
  | succ n ih =>
    rw [rowH_succ, rateCoefficientDet_recursion]
    push_cast
    exact Finset.sum_congr rfl (fun y _ => by rw [ih y])

/-- Lemma 7.10, equation (101), in the derivative determinant convention of (12). -/
theorem lemma710 (a : Rates) {n : ℕ} (x : W n) :
    (rowH a n x : ℂ) =
      (∏ i : Fin n, (-1 : ℂ) ^ i.val / (i.val.factorial : ℂ)) * derivativeDet a x := by
  rw [rowH_eq_rateCoefficientDet]
  have heq (i j : Fin n) :
      rateCoefficient a i.val (x.val j) = ((-1 : ℂ) ^ i.val / (i.val.factorial : ℂ)) *
        iteratedDeriv i.val (p a (x.val j)) 0 := by
    rw [rateCoefficient, iteratedDeriv_p_zero]
    have hne : (i.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
    field_simp [hne]
  unfold rateCoefficientDet derivativeDet
  simp_rw [heq]
  exact Matrix.det_mul_column _ _

theorem derivativeDet_ne_zero (a : Rates) {n : ℕ} (x : W n) : derivativeDet a x ≠ 0 := by
  intro h
  have hz : (rowH a n x : ℂ) = 0 := by rw [lemma710, h, mul_zero]
  exact (rowH_pos a x).ne' (Complex.ofReal_eq_zero.mp hz)

/-- The row-wise signs and factorials in (101) cancel in the ratio in (12). -/
theorem rowTransition_eq_rowHKernel (a : Rates) (C : Contour) (f : ℂ → ℂ) {n : ℕ}
    (x y : W n) : rowTransition a C f x y = rowHKernel a C f x y := by
  unfold rowTransition rowHKernel
  rw [lemma710 a x, lemma710 a y]
  have hfactor : (∏ i : Fin n, (-1 : ℂ) ^ i.val / (i.val.factorial : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact_mod_cast Nat.factorial_ne_zero i.val
  rw [mul_div_mul_left _ _ hfactor]

end InhomogeneousModels
