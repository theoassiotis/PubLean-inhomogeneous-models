module

public import InhomogeneousModels.BlockToeplitzRHPDeterminant
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The Christoffel–Darboux expression in (133) is a polynomial in the
second variable. The divided differences used in its proof include the
removable diagonal. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzRHP

open BlockToeplitzPolynomial

/-- The literal polynomial divided difference at the reference point. -/
def differenceQuotient (P : Polynomial ℂ) (w : ℂ) : Polynomial ℂ :=
  P /ₘ (Polynomial.X-Polynomial.C w)

theorem eval_differenceQuotient (P : Polynomial ℂ) {w z : ℂ} (hz : z≠w) :
    (differenceQuotient P w).eval z=(z-w)⁻¹*(P.eval z-P.eval w) := by
  have h := congrArg (fun Q : Polynomial ℂ => Q.eval z)
    (Polynomial.modByMonic_add_div P (Polynomial.X-Polynomial.C w))
  simp only [Polynomial.modByMonic_X_sub_C_eq_C_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  change P.eval w+(z-w)*(differenceQuotient P w).eval z=P.eval z at h
  rw [← h]
  have hz0 : z-w≠0 := sub_ne_zero.mpr hz
  field_simp
  ring

theorem differenceQuotient_degree_lt (P : Polynomial ℂ) (w : ℂ) {n : ℕ}
    (hP : P.degree≤(n : WithBot ℕ)) :
    (differenceQuotient P w).degree<(n : WithBot ℕ) := by
  by_cases h : P=0
  · simp [h,differenceQuotient]
  · apply lt_of_lt_of_le _ hP
    exact Polynomial.degree_divByMonic_lt _ _ h (by simp)

theorem degree_le_pred_of_lt {P : Polynomial ℂ} {N : ℕ} (hN : 0<N)
    (hP : P.degree<(N : WithBot ℕ)) : P.degree≤((N-1 : ℕ) : WithBot ℕ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  revert hP
  cases P.degree with
  | bot => exact fun _ => bot_le
  | coe k =>
    exact fun h => WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h))

def matrixDifferenceQuotient {ι κ : Type*} (P : Matrix ι κ (Polynomial ℂ)) (w : ℂ) :
    Matrix ι κ (Polynomial ℂ) := Matrix.of (fun i j => differenceQuotient (P i j) w)

theorem evaluate_matrixDifferenceQuotient {ι κ : Type*}
    (P : Matrix ι κ (Polynomial ℂ)) {w z : ℂ} (hz : z≠w) :
    evaluate (matrixDifferenceQuotient P w) z=(z-w)⁻¹ • (evaluate P z-evaluate P w) := by
  ext i j
  exact eval_differenceQuotient (P i j) hz

def upperSelector (d : ℕ) : Matrix (BlockIndices d) (Fin d) ℂ :=
  Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℂ) 0

def lowerSelector (d : ℕ) : Matrix (BlockIndices d) (Fin d) ℂ :=
  Matrix.fromRows 0 (1 : Matrix (Fin d) (Fin d) ℂ)

def lowerRowSelector (d : ℕ) : Matrix (Fin d) (BlockIndices d) ℂ :=
  Matrix.fromCols 0 (1 : Matrix (Fin d) (Fin d) ℂ)

@[simp] theorem lowerRowSelector_mul_upperSelector (d : ℕ) :
    lowerRowSelector d*upperSelector d=0 := by
  rw [lowerRowSelector,upperSelector,Matrix.fromCols_mul_fromRows]
  simp

@[simp] theorem lowerRowSelector_mul_lowerSelector (d : ℕ) :
    lowerRowSelector d*lowerSelector d=1 := by
  rw [lowerRowSelector,lowerSelector,Matrix.fromCols_mul_fromRows]
  simp

/-- The first block column is an actual matrix polynomial. -/
def leftColumnPolynomial {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) :
    Matrix (BlockIndices d) (Fin d) (Polynomial ℂ) :=
  Matrix.fromRows (monicPolynomial a C f N M m) (lowerPolynomial a C f N M m)

theorem evaluate_fromRows {ι κ ν : Type*} (A : Matrix ι ν (Polynomial ℂ))
    (B : Matrix κ ν (Polynomial ℂ)) (z : ℂ) :
    evaluate (Matrix.fromRows A B) z=Matrix.fromRows (evaluate A z) (evaluate B z) := by
  ext i j
  cases i <;> rfl

theorem leftColumnPolynomial_degree {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (i : BlockIndices d) (j : Fin d) :
    (leftColumnPolynomial a C f N M m i j).degree≤(N : WithBot ℕ) := by
  cases i with
  | inl i => exact (monicPolynomial_monic a C f N M m).1 i j
  | inr i => exact (lowerPolynomial_degree a C f N M m i j).le

theorem solutionMatrix_mul_upperSelector {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) :
    solutionMatrix a C f N M m z*upperSelector d=evaluate (leftColumnPolynomial a C f N M m) z := by
  rw [solutionMatrix,upperSelector,Matrix.fromBlocks_mul_fromRows,leftColumnPolynomial,evaluate_fromRows]
  simp

theorem solutionMatrix_mul_lowerSelector {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) :
    solutionMatrix a C f N M m z*lowerSelector d =
      matrixIntegral C (fun s => (s-z)⁻¹ •
        (evaluate (leftColumnPolynomial a C f N M m) s*matrixWeight a f N M m s)) := by
  rw [solutionMatrix,lowerSelector,Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero,Matrix.mul_one,zero_add]
  simp_rw [leftColumnPolynomial,evaluate_fromRows,Matrix.fromRows_mul]
  ext i j
  cases i <;> simp only [Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,weightCauchy,matrixIntegral,
    Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,cauchy,mul_comm]

/-- The polynomial that extends the quotient in (133) across its
removable diagonal. Its first argument is the dual variable of (138). -/
def cdPolynomial {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (w : ℂ) :
    Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  let B := lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹
  let A := matrixDifferenceQuotient (leftColumnPolynomial a C f N M m) w
  Matrix.of (fun i j => ∑ k,B i k • A k j)

theorem cdPolynomial_degree {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (w : ℂ) (i j : Fin d) :
    (cdPolynomial a C f N M m w i j).degree<(N : WithBot ℕ) := by
  rw [← Polynomial.mem_degreeLT]
  change (∑ k,(lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹) i k •
    matrixDifferenceQuotient (leftColumnPolynomial a C f N M m) w k j) ∈ Polynomial.degreeLT ℂ N
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact Polynomial.mem_degreeLT.mpr
    (differenceQuotient_degree_lt _ w (leftColumnPolynomial_degree a C f N M m k j))

theorem evaluate_cdPolynomial {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (w z : ℂ) :
    evaluate (cdPolynomial a C f N M m w) z =
      (lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹) *
        evaluate (matrixDifferenceQuotient (leftColumnPolynomial a C f N M m) w) z := by
  ext i j
  simp only [evaluate,cdPolynomial,Matrix.of_apply,Polynomial.eval_finsetSum,
    Polynomial.eval_smul,smul_eq_mul,Matrix.mul_apply]

/-- Exact display (133) away from the removable diagonal. The left
selector is a row and the right selector is a column. -/
theorem evaluate_cdPolynomial_eq_selectors {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) {w z : ℂ} (hz : z≠w)
    (hY : IsUnit (solutionMatrix a C f N M m w).det) :
    evaluate (cdPolynomial a C f N M m w) z =
      (z-w)⁻¹ • ((lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹) *
        (solutionMatrix a C f N M m z*upperSelector d)) := by
  rw [evaluate_cdPolynomial,evaluate_matrixDifferenceQuotient _ hz,Matrix.mul_smul,Matrix.mul_sub,
    ← solutionMatrix_mul_upperSelector,← solutionMatrix_mul_upperSelector]
  have hzero :
      (lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹) *
      (solutionMatrix a C f N M m w*upperSelector d)=0 := by
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hY,
      lowerRowSelector_mul_upperSelector]
  rw [hzero,sub_zero]

end InhomogeneousModels.BlockToeplitzRHP
