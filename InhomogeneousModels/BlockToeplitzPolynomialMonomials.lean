module

public import InhomogeneousModels.BlockToeplitzPolynomialMonicUnique

/-! Exact monomial reading of Proposition13.15. This module checks the
change from the defining dual basis to the printed monomial tests. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

theorem evaluate_eq_sum_monomials {ι κ : Type*} (N : ℕ)
    (S : Matrix ι κ (Polynomial ℂ)) (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) (z : ℂ) :
    evaluate S z=∑ k : Fin N,z^k.val • Matrix.of (fun i j => (S i j).coeff k.val) := by
  ext i j
  change (S i j).eval z=_
  by_cases hn : S i j=0
  · simp [Matrix.sum_apply,hn]
  · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (hS i j)),
      ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,mul_comm]

theorem matrixIntegral_finset_sum {ι κ ν : Type*} (C : Contour) (s : Finset ν)
    (F : ν → ℂ → Matrix ι κ ℂ) (hF : ∀ k∈s,MatrixContinuous C (F k)) :
    matrixIntegral C (fun z => ∑ k∈s,F k z)=∑ k∈s,matrixIntegral C (F k) := by
  ext i j
  simp only [matrixIntegral,Matrix.of_apply,Matrix.sum_apply]
  exact C.integral_finset_sum s (fun k z => F k z i j) (fun k hk => hF k hk i j)

/-- The source tests against z^k, k<N, imply all low-degree polynomial
matrix tests. The finite sum uses actual contour linearity, not a premise. -/
theorem orthogonality_of_monomials {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (P : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (horth : ∀ k : Fin N,matrixIntegral C (fun z => z^k.val • (evaluate P z*matrixWeight a f N M m z))=0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) :
    matrixIntegral C (fun z => evaluate P z*matrixWeight a f N M m z*(evaluate S z).transpose)=0 := by
  let B (k : Fin N) : Matrix (Fin d) ι ℂ := (Matrix.of (fun i j => (S i j).coeff k.val)).transpose
  let F (k : Fin N) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := z^k.val • (evaluate P z*matrixWeight a f N M m z)
  have hF (k : Fin N) : MatrixContinuous C (F k) := by
    intro i j
    exact ((continuousOn_id.pow k.val).mul
      (matrixContinuous_mul (matrixContinuous_evaluate C P) (matrixContinuous_weight hC N M m hf) i j))
  have hFB (k : Fin N) : MatrixContinuous C (fun z => F k z*B k) :=
    matrixContinuous_mul (hF k) (fun _ _ => continuousOn_const)
  have he : (fun z => evaluate P z*matrixWeight a f N M m z*(evaluate S z).transpose)=
      (fun z => ∑ k : Fin N,F k z*B k) := by
    funext z
    rw [evaluate_eq_sum_monomials N S hS z,Matrix.transpose_sum,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,matrixIntegral_finset_sum C Finset.univ (fun k z => F k z*B k) (fun k _ => hFB k)]
  apply Finset.sum_eq_zero
  intro k _
  rw [matrixIntegral_mul_const C (F k) (B k) (hF k)]
  change matrixIntegral C (fun z => z^k.val • (evaluate P z*matrixWeight a f N M m z))*B k=0
  rw [horth,Matrix.zero_mul]

/-- The literal monomial equations in Proposition13.15. -/
def MonomialOrthogonality {d : ℕ} (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (P : Matrix (Fin d) (Fin d) (Polynomial ℂ)) : Prop :=
  ∀ k : Fin N,matrixIntegral C (fun z => z^k.val • (evaluate P z*matrixWeight a f N M m z))=0

theorem evaluate_leadingPolynomial_transpose (d k : ℕ) (z : ℂ) :
    (evaluate (leadingPolynomial d k) z).transpose=z^k • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [evaluate,leadingPolynomial]
  · have hji : j≠i := Ne.symm h
    simp [evaluate,leadingPolynomial,h,hji]

/-- The constructed monic polynomial satisfies exactly the printed z^k
orthogonality equations, with the source scalar multiplier. -/
theorem monicPolynomial_monomial_orthogonality {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    MonomialOrthogonality a C f N M m (monicPolynomial a C f N M m) := by
  intro k
  have hS : ∀ i j,(leadingPolynomial d k.val i j).degree<(N : WithBot ℕ) := by
    intro i j
    by_cases h : i=j
    · simpa only [leadingPolynomial,Matrix.of_apply,ite_eq_left h,Polynomial.degree_X_pow] using
        (show (k.val : WithBot ℕ)<N by exact_mod_cast k.isLt)
    · simp [leadingPolynomial,h]
  have h := monicPolynomial_orthogonality hC N M m hf hG (leadingPolynomial d k.val) hS
  simpa only [evaluate_leadingPolynomial_transpose,Matrix.mul_smul,Matrix.mul_one] using h

/-- Exact uniqueness under the monomial hypotheses as printed in13.15. -/
theorem monicPolynomial_unique {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    (P : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (hP : MonicDegree N P)
    (horth : MonomialOrthogonality a C f N M m P) :
    P=monicPolynomial a C f N M m := by
  apply monicPolynomial_unique_dual hC N M m hf hG P hP
  have h := orthogonality_of_monomials hC N M m hf P horth (dualPolynomialBasis a M N)
    (dualPolynomialBasis_degree a M N)
  simpa only [evaluate_dualPolynomialBasis_transpose] using h

/-- Proposition13.15: a unique monic matrix-valued polynomial of degree N
orthogonal to the source scalar monomials z^k for 0≤k<N. -/
theorem existsUnique_monic {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    ∃! P : Matrix (Fin d) (Fin d) (Polynomial ℂ),MonicDegree N P ∧
      MonomialOrthogonality a C f N M m P := by
  refine ⟨monicPolynomial a C f N M m,⟨monicPolynomial_monic a C f N M m,
    monicPolynomial_monomial_orthogonality hC N M m hf hG⟩,?_⟩
  intro P hP
  exact monicPolynomial_unique hC N M m hf hG P hP.1 hP.2

/-- The leading normalization forces exact degree N on every diagonal
entry, so MonicDegree records actual source degree, not merely an upper bound. -/
theorem MonicDegree.diagonal_degree {d N : ℕ} {P : Matrix (Fin d) (Fin d) (Polynomial ℂ)}
    (hP : MonicDegree N P) (i : Fin d) : (P i i).degree=(N : WithBot ℕ) := by
  apply Polynomial.degree_eq_of_le_of_coeff_ne_zero (hP.1 i i)
  simp only [hP.2 i i,ite_true,ne_eq,one_ne_zero,not_false_eq_true]

end InhomogeneousModels.BlockToeplitzPolynomial
