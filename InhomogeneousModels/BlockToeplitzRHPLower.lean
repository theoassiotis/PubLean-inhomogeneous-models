module

public import InhomogeneousModels.BlockToeplitzPolynomialMonomials

/-! The lower matrix polynomial of the source Riemann–Hilbert solution.
Its defining moments are solved in the checked dual basis of (137). -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzRHP

open BlockToeplitzPolynomial

/-- The coefficient of a matrix polynomial, with the column orientation
used by the right-stack dual basis. -/
def transposeCoefficient {ι κ : Type*} (S : Matrix ι κ (Polynomial ℂ)) (n : ℕ) :
    Matrix κ ι ℂ :=
  Matrix.of (fun i j => (S j i).coeff n)

theorem transposeCoefficient_eq_mul {d : ℕ} [NeZero d] {ι : Type*}
    (a : Rates) (M N : ℕ) (S : Matrix ι (Fin d) (Polynomial ℂ))
    (B : Matrix (Fin (d*N)) ι ℂ)
    (hB : ∀ z,(evaluate S z).transpose=rightBasis a M N z*B) (n : ℕ) :
    transposeCoefficient S n=transposeCoefficient (dualPolynomialBasis (d := d) a M N) n*B := by
  ext i j
  rw [Matrix.mul_apply]
  change (S j i).coeff n=∑ k,(dualPolynomialBasis (d := d) a M N k i).coeff n*B k j
  have hp : S j i=∑ k,B k j • dualPolynomialBasis (d := d) a M N k i := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_finsetSum]
    have he := congrArg (fun F : Matrix (Fin d) ι ℂ => F i j) (hB z)
    change (S j i).eval z=∑ k,rightBasis (d := d) a M N z i k*B k j at he
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_smul,smul_eq_mul,mul_comm]
    congr 1
    exact (congrArg (fun F : Matrix (Fin d) (Fin (d*N)) ℂ => F i k)
      (evaluate_dualPolynomialBasis_transpose a M N z)).symm
  rw [hp,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_smul,smul_eq_mul,mul_comm]

/-- The source lower block is the polynomial whose t-th monomial test
vanishes for t<N−1 and gives −I for t=N−1. -/
def lowerPolynomial {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) :
    Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  leftCombination a N (-transposeCoefficient (dualPolynomialBasis a M N) (N-1)*
    (BlockToeplitzBridge.gram a C f N M m)⁻¹)

theorem lowerPolynomial_degree {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (i j : Fin d) :
    (lowerPolynomial a C f N M m i j).degree<(N : WithBot ℕ) :=
  leftCombination_degree a N _ i j

theorem lowerPolynomial_dual_pairing {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    matrixIntegral C (fun z => evaluate (lowerPolynomial a C f N M m) z *
      matrixWeight a f N M m z * rightBasis a M N z)=
        -transposeCoefficient (dualPolynomialBasis a M N) (N-1) := by
  rw [lowerPolynomial,coefficient_pairing hC N M m hf]
  exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hG)

/-- The solved lower block pairs against the negative highest coefficient of
each lower-degree right test. -/
theorem lowerPolynomial_pairing {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) :
    matrixIntegral C (fun z => evaluate (lowerPolynomial a C f N M m) z *
      matrixWeight a f N M m z * (evaluate S z).transpose)= -transposeCoefficient S (N-1) := by
  obtain ⟨B,hB⟩ := exists_right_matrix a M N S hS
  let F : ℂ → Matrix (Fin d) (Fin (d*N)) ℂ :=
    fun z => evaluate (lowerPolynomial a C f N M m) z*matrixWeight a f N M m z*rightBasis a M N z
  have hF : MatrixContinuous C F := matrixContinuous_mul
    (matrixContinuous_mul (matrixContinuous_evaluate C _) (matrixContinuous_weight hC N M m hf))
    (matrixContinuous_rightBasis a M N C)
  simp_rw [hB,← Matrix.mul_assoc]
  change matrixIntegral C (fun z => F z*B)=_
  rw [matrixIntegral_mul_const C F B hF,lowerPolynomial_dual_pairing hC N M m hf hG,
    transposeCoefficient_eq_mul a M N S B hB,Matrix.neg_mul]

theorem transposeCoefficient_leadingPolynomial (d k n : ℕ) :
    transposeCoefficient (leadingPolynomial d k) n =
      if k=n then (1 : Matrix (Fin d) (Fin d) ℂ) else 0 := by
  ext i j
  by_cases h : j=i
  · subst j
    by_cases hn : k=n <;> simp [transposeCoefficient,leadingPolynomial,Polynomial.coeff_X_pow,hn,eq_comm]
  · have h' : i≠j := Ne.symm h
    by_cases hn : k=n <;>
      simp [transposeCoefficient,leadingPolynomial,h,h',hn]

/-- The literal source equations for the lower Cauchy block in §13.2. -/
def LowerMoments {d : ℕ} (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (Q : Matrix (Fin d) (Fin d) (Polynomial ℂ)) : Prop :=
  ∀ k : Fin N,matrixIntegral C (fun z => z^k.val • (evaluate Q z*matrixWeight a f N M m z)) =
    if k.val=N-1 then -1 else 0

theorem lowerPolynomial_moments {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    LowerMoments a C f N M m (lowerPolynomial a C f N M m) := by
  intro k
  have hS : ∀ i j,(leadingPolynomial d k.val i j).degree<(N : WithBot ℕ) := by
    intro i j
    by_cases h : i=j
    · simpa only [leadingPolynomial,Matrix.of_apply,ite_eq_left h,Polynomial.degree_X_pow] using
        (show (k.val : WithBot ℕ)<N by exact_mod_cast k.isLt)
    · simp [leadingPolynomial,h]
  have h := lowerPolynomial_pairing hC N M m hf hG (leadingPolynomial d k.val) hS
  by_cases he : k.val=N-1 <;>
    simpa [evaluate_leadingPolynomial_transpose,Matrix.mul_smul,
      transposeCoefficient_leadingPolynomial,he] using h

theorem lowerPolynomial_unique {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    (Q : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (hQ : ∀ i j,(Q i j).degree<(N : WithBot ℕ)) (hm : LowerMoments a C f N M m Q) :
    Q=lowerPolynomial a C f N M m := by
  let S := Q-lowerPolynomial a C f N M m
  have hS : ∀ i j,(S i j).degree<(N : WithBot ℕ) := by
    intro i j
    change (Q i j-lowerPolynomial a C f N M m i j).degree<(N : WithBot ℕ)
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (hQ i j) (lowerPolynomial_degree a C f N M m i j))
  have hs : MonomialOrthogonality a C f N M m S := by
    intro k
    let F : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z => z^k.val • (evaluate Q z*matrixWeight a f N M m z)
    let G : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z => z^k.val •
      (evaluate (lowerPolynomial a C f N M m) z*matrixWeight a f N M m z)
    have hF : MatrixContinuous C F := fun i j => (continuousOn_id.pow k.val).mul
      (matrixContinuous_mul (matrixContinuous_evaluate C Q) (matrixContinuous_weight hC N M m hf) i j)
    have hGc : MatrixContinuous C G := fun i j => (continuousOn_id.pow k.val).mul
      (matrixContinuous_mul (matrixContinuous_evaluate C _) (matrixContinuous_weight hC N M m hf) i j)
    have he : (fun z => z^k.val • (evaluate S z * matrixWeight a f N M m z)) = fun z => F z-G z := by
      funext z
      have hev : evaluate S z=evaluate Q z-evaluate (lowerPolynomial a C f N M m) z := by
        apply Matrix.ext
        intro i j
        change (Q i j-lowerPolynomial a C f N M m i j).eval z =
          (Q i j).eval z-(lowerPolynomial a C f N M m i j).eval z
        exact Polynomial.eval_sub _ _ _
      calc
        _ = z^k.val • (evaluate Q z*matrixWeight a f N M m z -
            evaluate (lowerPolynomial a C f N M m) z*matrixWeight a f N M m z) := by
              rw [hev,Matrix.sub_mul]
        _ = _ := by simp only [smul_sub,F,G]
    rw [he]
    ext i j
    change C.integral (fun z => F z i j-G z i j)=0
    rw [C.integral_sub (hF i j) (hGc i j)]
    change matrixIntegral C F i j-matrixIntegral C G i j=0
    rw [show matrixIntegral C F=_ from hm k,show matrixIntegral C G=_ from
      lowerPolynomial_moments hC N M m hf hG k,sub_self]
  have hz := orthogonality_of_monomials hC N M m hf S hs (dualPolynomialBasis a M N)
    (dualPolynomialBasis_degree a M N)
  have hp : matrixIntegral C (fun z => evaluate S z*matrixWeight a f N M m z*rightBasis a M N z)=0 :=
    by simpa only [evaluate_dualPolynomialBasis_transpose] using hz
  obtain ⟨A,hA⟩ := exists_left_matrix a N S hS
  have he : S=leftCombination a N A := by
    apply Matrix.ext
    intro i j
    apply Polynomial.funext
    intro z
    exact congrArg (fun F : Matrix (Fin d) (Fin d) ℂ => F i j)
      ((hA z).trans (evaluate_leftCombination a N A z).symm)
  rw [he,coefficient_pairing hC N M m hf] at hp
  have hA0 : A=0 := by
    calc
      A=A*BlockToeplitzBridge.gram a C f N M m*(BlockToeplitzBridge.gram a C f N M m)⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hG)).symm
      _=0 := by rw [hp,Matrix.zero_mul]
  have hS0 : S=0 := by
    rw [he,hA0]
    ext i j
    simp [leftCombination]
  exact sub_eq_zero.mp hS0

end InhomogeneousModels.BlockToeplitzRHP
