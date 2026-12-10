module

public import InhomogeneousModels.BlockToeplitzPolynomial

/-! One-sided uniqueness in Proposition13.14. A separate polynomial-degree
hypothesis in the integration variable is enough; no RHP input is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

def leftPolynomialBasis {d : ℕ} [NeZero d] (a : Rates) (N : ℕ) :
    Matrix (Fin (d*N)) (Fin d) (Polynomial ℂ) :=
  Matrix.of (fun κ i => if (coordinate κ).2=i then ratePolynomial a (coordinate κ).1 else 0)

theorem evaluate_leftPolynomialBasis {d : ℕ} [NeZero d] (a : Rates) (N : ℕ) (z : ℂ) :
    evaluate (leftPolynomialBasis (d := d) a N) z=leftBasis a N z := by
  ext κ i
  by_cases h : (coordinate κ).2=i <;> simp [evaluate,leftPolynomialBasis,leftBasis,h,eval_ratePolynomial]

theorem leftPolynomialBasis_degree {d : ℕ} [NeZero d] (a : Rates) (N : ℕ)
    (κ : Fin (d*N)) (i : Fin d) :
    (leftPolynomialBasis a N κ i).degree<(N : WithBot ℕ) := by
  simp only [leftPolynomialBasis,Matrix.of_apply]
  split_ifs
  · rw [ratePolynomial_degree]
    exact_mod_cast coordinate_block_lt κ
  · simp

/-- Reproduction against square matrix polynomials also holds against any
finite collection of rows: embed each row as row0 of a square test. -/
theorem left_reproduction_rectangular {a : Rates} {C : Contour}
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} {N M m : ℕ}
    (K : ℂ → ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ (S : Matrix (Fin d) (Fin d) (Polynomial ℂ)),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) → ∀ z,
      matrixIntegral C (fun w => evaluate S w*matrixWeight a f N M m w*K w z)=evaluate S z)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) (z : ℂ) :
    matrixIntegral C (fun w => evaluate S w*matrixWeight a f N M m w*K w z)=evaluate S z := by
  let o : Fin d := ⟨0,Nat.pos_of_ne_zero (NeZero.ne d)⟩
  ext i j
  let T : Matrix (Fin d) (Fin d) (Polynomial ℂ) := Matrix.of (fun k l => if k=o then S i l else 0)
  have hT : ∀ k l,(T k l).degree<(N : WithBot ℕ) := by
    intro k l
    dsimp only [T,Matrix.of_apply]
    split_ifs
    · exact hS i l
    · simp
  have he := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ => B o j) (hK T hT z)
  simpa only [matrixIntegral,Matrix.of_apply,Matrix.mul_apply,evaluate,T,ite_true] using he

/-- One-sided uniqueness in (139), for a polynomial kernel in its first
variable. This includes all source bivariate polynomials of bidegree<N. -/
theorem kernel_unique_of_left_reproduction {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    (K : ℂ → ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hpoly : ∀ z,∃ S : Matrix (Fin d) (Fin d) (Polynomial ℂ),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) ∧ ∀ w,K w z=evaluate S w)
    (hrep : ∀ (S : Matrix (Fin d) (Fin d) (Polynomial ℂ)),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) → ∀ z,
      matrixIntegral C (fun w => evaluate S w*matrixWeight a f N M m w*K w z)=evaluate S z) :
    K=reproducingKernel a C f N M m := by
  funext w z
  obtain ⟨S,hS,he⟩ := hpoly z
  have hST : ∀ i j,(S.transpose i j).degree<(N : WithBot ℕ) := fun i j => hS j i
  obtain ⟨B,hB⟩ := exists_right_matrix a M N S.transpose hST
  have hKB (v : ℂ) : K v z=rightBasis a M N v*B := by
    rw [he v]
    calc
      evaluate S v=(evaluate S.transpose v).transpose := by ext i j; rfl
      _ = _ := hB v
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun v => leftBasis a N v*matrixWeight a f N M m v*rightBasis a M N v
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hpair := left_reproduction_rectangular K hrep (leftPolynomialBasis a N)
    (leftPolynomialBasis_degree a N) z
  simp_rw [evaluate_leftPolynomialBasis,hKB] at hpair
  have heF : (fun v => leftBasis a N v*matrixWeight a f N M m v*(rightBasis a M N v*B))=
      (fun v => F v*B) := by funext v; simp only [F,Matrix.mul_assoc]
  rw [heF,matrixIntegral_mul_const C F B hF,gram_eq_pairing hC f N M m] at hpair
  have hsol : B=(BlockToeplitzBridge.gram a C f N M m)⁻¹*leftBasis a N z := by
    rw [← hpair]
    exact (Matrix.nonsing_inv_mul_cancel_left _ B (isUnit_iff_ne_zero.mpr hG)).symm
  rw [hKB,hsol,reproducingKernel,Matrix.mul_assoc]

def dualPolynomialBasis {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ) :
    Matrix (Fin (d*N)) (Fin d) (Polynomial ℂ) :=
  Matrix.of (fun κ i => if (coordinate κ).2=i then dualPolynomial a M N (coordinate κ).1 else 0)

theorem evaluate_dualPolynomialBasis_transpose {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ) (z : ℂ) :
    (evaluate (dualPolynomialBasis (d := d) a M N) z).transpose=rightBasis a M N z := by
  ext i κ
  by_cases h : (coordinate κ).2=i <;> simp [evaluate,dualPolynomialBasis,rightBasis,dualBasis,h,dual]

theorem dualPolynomialBasis_degree {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ)
    (κ : Fin (d*N)) (i : Fin d) :
    (dualPolynomialBasis a M N κ i).degree<(N : WithBot ℕ) := by
  simp only [dualPolynomialBasis,Matrix.of_apply]
  split_ifs
  · rw [dualPolynomial_degree a M N (coordinate_block_lt κ)]
    have h : N-1-(coordinate κ).1<N := by have := coordinate_block_lt κ; omega
    exact_mod_cast h
  · simp

/-- Square right-reproduction tests imply rectangular tests, by selecting
one column after the source ordinary transpose. -/
theorem right_reproduction_rectangular {a : Rates} {C : Contour}
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} {N M m : ℕ}
    (K : ℂ → ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ (S : Matrix (Fin d) (Fin d) (Polynomial ℂ)),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) → ∀ w,
      matrixIntegral C (fun z => K w z*matrixWeight a f N M m z*(evaluate S z).transpose)=(evaluate S w).transpose)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) (w : ℂ) :
    matrixIntegral C (fun z => K w z*matrixWeight a f N M m z*(evaluate S z).transpose)=(evaluate S w).transpose := by
  let o : Fin d := ⟨0,Nat.pos_of_ne_zero (NeZero.ne d)⟩
  ext i j
  let T : Matrix (Fin d) (Fin d) (Polynomial ℂ) := Matrix.of (fun k l => if k=o then S j l else 0)
  have hT : ∀ k l,(T k l).degree<(N : WithBot ℕ) := by
    intro k l
    dsimp only [T,Matrix.of_apply]
    split_ifs
    · exact hS j l
    · simp
  have he := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ => B i o) (hK T hT w)
  simpa only [matrixIntegral,Matrix.of_apply,Matrix.mul_apply,evaluate,T,Matrix.transpose_apply,ite_true] using he

/-- One-sided uniqueness in (140), for a polynomial kernel in its second
variable. This includes all source bivariate polynomials of bidegree<N. -/
theorem kernel_unique_of_right_reproduction {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    (K : ℂ → ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hpoly : ∀ w,∃ S : Matrix (Fin d) (Fin d) (Polynomial ℂ),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) ∧ ∀ z,K w z=evaluate S z)
    (hrep : ∀ (S : Matrix (Fin d) (Fin d) (Polynomial ℂ)),
      (∀ i j,(S i j).degree<(N : WithBot ℕ)) → ∀ w,
      matrixIntegral C (fun z => K w z*matrixWeight a f N M m z*(evaluate S z).transpose)=(evaluate S w).transpose) :
    K=reproducingKernel a C f N M m := by
  funext w z
  obtain ⟨S,hS,he⟩ := hpoly w
  obtain ⟨A,hA⟩ := exists_left_matrix a N S hS
  have hKA (v : ℂ) : K w v=A*leftBasis a N v := by rw [he v,hA v]
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun v => leftBasis a N v*matrixWeight a f N M m v*rightBasis a M N v
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hpair := right_reproduction_rectangular K hrep (dualPolynomialBasis a M N)
    (dualPolynomialBasis_degree a M N) w
  simp_rw [evaluate_dualPolynomialBasis_transpose,hKA] at hpair
  have heF : (fun v => A*leftBasis a N v*matrixWeight a f N M m v*rightBasis a M N v)=
      (fun v => A*F v) := by funext v; simp only [F,Matrix.mul_assoc]
  rw [heF,matrixIntegral_const_mul C A F hF,gram_eq_pairing hC f N M m] at hpair
  have hsol : A=rightBasis a M N w*(BlockToeplitzBridge.gram a C f N M m)⁻¹ := by
    rw [← hpair]
    exact (Matrix.mul_nonsing_inv_cancel_right _ A (isUnit_iff_ne_zero.mpr hG)).symm
  rw [hKA,hsol,reproducingKernel]

end InhomogeneousModels.BlockToeplitzPolynomial
