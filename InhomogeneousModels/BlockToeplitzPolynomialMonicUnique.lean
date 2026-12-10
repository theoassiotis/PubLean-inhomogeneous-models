module

public import InhomogeneousModels.BlockToeplitzPolynomialMonic

/-! Uniqueness of the monic solution of the actual dual-basis coefficient
system in Proposition13.15. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- Contour pairing is additive for actual matrix polynomials. -/
theorem polynomial_pairing_add {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) {ι : Type*}
    (S T : Matrix ι (Fin d) (Polynomial ℂ)) :
    matrixIntegral C (fun z => evaluate (S+T) z*matrixWeight a f N M m z*rightBasis a M N z)=
    matrixIntegral C (fun z => evaluate S z*matrixWeight a f N M m z*rightBasis a M N z)+
    matrixIntegral C (fun z => evaluate T z*matrixWeight a f N M m z*rightBasis a M N z) := by
  have hS := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C S) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  have hT := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C T) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  simp_rw [evaluate_add,Matrix.add_mul]
  exact matrixIntegral_add C _ _ hS hT

/-- A monic matrix polynomial minus z^N I has entrywise degree<N. -/
theorem monic_lower_degree {d N : ℕ} (P : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (hP : MonicDegree N P) (i j : Fin d) :
    ((P-leadingPolynomial d N) i j).degree<(N : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Matrix.sub_apply,Polynomial.coeff_sub]
  by_cases he : k=N
  · subst k
    rw [hP.2 i j]
    by_cases h : i=j <;> simp [leadingPolynomial,h]
  · have hNk : N<k := by omega
    rw [Polynomial.coeff_eq_zero_of_degree_lt ((hP.1 i j).trans_lt (by exact_mod_cast hNk))]
    by_cases h : i=j <;> simp [leadingPolynomial,h,Polynomial.coeff_X_pow,he]

/-- Actual monic uniqueness for the exact source dual-basis system. -/
theorem monicPolynomial_unique_dual {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    (P : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (hP : MonicDegree N P)
    (horth : matrixIntegral C (fun z => evaluate P z*matrixWeight a f N M m z*rightBasis a M N z)=0) :
    P=monicPolynomial a C f N M m := by
  obtain ⟨A,hA⟩ := exists_left_matrix a N (P-leadingPolynomial d N) (monic_lower_degree P hP)
  have hdecomp : P=leadingPolynomial d N+leftCombination a N A := by
    apply Matrix.ext
    intro i j
    apply Polynomial.funext
    intro z
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ => B i j) (hA z)
    have hL := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ => B i j) (evaluate_leftCombination a N A z)
    change (P i j).eval z=(leadingPolynomial d N i j+leftCombination a N A i j).eval z
    change (leftCombination a N A i j).eval z=_ at hL
    rw [Polynomial.eval_add,hL]
    change (P i j-leadingPolynomial d N i j).eval z=_ at h
    rw [Polynomial.eval_sub] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [hdecomp,polynomial_pairing_add hC N M m hf,coefficient_pairing hC N M m hf] at horth
  change leadingMoment a C f N M m+A*BlockToeplitzBridge.gram a C f N M m=0 at horth
  have hsol : A=-leadingMoment a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹ := by
    obtain ⟨A₀,h₀,hu⟩ := existsUnique_coefficient_solution (BlockToeplitzBridge.gram a C f N M m)
      (leadingMoment a C f N M m) hG
    have hcan : leadingMoment a C f N M m+
        (-leadingMoment a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹)*
        BlockToeplitzBridge.gram a C f N M m=0 := by
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hG)]
      exact add_neg_cancel _
    exact (hu A horth).trans (hu _ hcan).symm
  rw [hdecomp,hsol]
  rfl

/-- Existence and uniqueness of the monic polynomial for the actual
source dual polynomial system, the finite system used in the proof of13.15. -/
theorem existsUnique_monic_dual {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    ∃! P : Matrix (Fin d) (Fin d) (Polynomial ℂ),MonicDegree N P ∧
      matrixIntegral C (fun z => evaluate P z*matrixWeight a f N M m z*rightBasis a M N z)=0 := by
  refine ⟨monicPolynomial a C f N M m,⟨monicPolynomial_monic a C f N M m,
    monicPolynomial_dual_orthogonality hC N M m hf hG⟩,?_⟩
  intro P hP
  exact monicPolynomial_unique_dual hC N M m hf hG P hP.1 hP.2

end InhomogeneousModels.BlockToeplitzPolynomial
