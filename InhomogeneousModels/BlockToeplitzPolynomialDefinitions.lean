module

public import InhomogeneousModels.BlockToeplitzBridge
public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.ScalarDiscrete

/-! Exact polynomial bases in §13.2, before Proposition13.13. The dual basis
is defined as a genuine finite polynomial product, and equals the printed
quotient only where its denominator is nonzero. The rate index is M+k, as in
(137) and the defining display, not the ancillary shifted proof line in13.15. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- The actual dual polynomial -a_(M+k)^(-1)∏_(M+k+1≤r<M+N)(1-z/a_r). -/
def dualPolynomial (a : Rates) (M N k : ℕ) : Polynomial ℂ :=
  Polynomial.C (-(a.atSite (M+k) : ℂ)⁻¹) *
    ∏ r ∈ Finset.Ico (M+k+1) (M+N), (1+Polynomial.C (-(a.atSite r : ℂ)⁻¹)*Polynomial.X)

def dual (a : Rates) (M N k : ℕ) (z : ℂ) : ℂ := (dualPolynomial a M N k).eval z

theorem dual_apply (a : Rates) (M N k : ℕ) (z : ℂ) :
    dual a M N k z=-(a.atSite (M+k) : ℂ)⁻¹ *
      ∏ r ∈ Finset.Ico (M+k+1) (M+N), (1-z/(a.atSite r : ℂ)) := by
  simp only [dual,dualPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  rw [div_eq_mul_inv]
  ring

/-- The quotient in (137) is the exact dual polynomial on the contour. -/
theorem dual_eq_ratio {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    (M N k : ℕ) (hk : k<N) {z : ℂ} (hz : z ∈ C.trace) :
    dual a M N k z=-(a.atSite (M+k) : ℂ)⁻¹ * (p a (M+N) z/p a (M+k+1) z) := by
  rw [dual_apply,p_div_eq_prod_Ico (by omega) (p_ne_zero_on_trace hC (M+k+1) hz)]

abbrev Coordinate (d : ℕ) := ℕ × Fin d

def coordinate {d : ℕ} [NeZero d] {N : ℕ} (κ : Fin (d*N)) : Coordinate d := Nat.divModEquiv d κ.val

theorem coordinate_block_lt {d : ℕ} [NeZero d] {N : ℕ} (κ : Fin (d*N)) :
    (coordinate κ).1<N := by
  change κ.val/d<N
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne d))).mpr
    (by simpa only [Nat.mul_comm] using κ.isLt)

theorem coordinate_encode {d : ℕ} [NeZero d] {N : ℕ} (κ : Fin (d*N)) :
    (coordinate κ).1*d+(coordinate κ).2.val=κ.val :=
  (Nat.divModEquiv d).symm_apply_apply κ.val

/-- Stack I,p₁I,…,p_(N−1)I, with flattened row κ=kd+i. -/
def leftBasis {d : ℕ} [NeZero d] (a : Rates) (N : ℕ) (z : ℂ) : Matrix (Fin (d*N)) (Fin d) ℂ :=
  Matrix.of (fun κ i => if (coordinate κ).2=i then p a (coordinate κ).1 z else 0)

/-- Stack the exact dual polynomial scalar multiples of I. -/
def dualBasis {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ) (z : ℂ) : Matrix (Fin (d*N)) (Fin d) ℂ :=
  Matrix.of (fun μ i => if (coordinate μ).2=i then dual a M N (coordinate μ).1 z else 0)

def rightBasis {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ) (z : ℂ) : Matrix (Fin d) (Fin (d*N)) ℂ :=
  (dualBasis a M N z).transpose

/-- Definition13.3's matrix weight, with chronological symbol numerator. -/
def matrixWeight {d : ℕ} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j => BlockToeplitzBridge.symbolPrefix f (m+1) z i j/p a (M+N) z)

def matrixIntegral {ι κ : Type*} (C : Contour) (F : ℂ → Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  Matrix.of (fun i j => C.integral (fun z => F z i j))

def MatrixContinuous {ι κ : Type*} (C : Contour) (F : ℂ → Matrix ι κ ℂ) : Prop :=
  ∀ i j, ContinuousOn (fun z => F z i j) C.trace

theorem matrixContinuous_mul {ι κ ν : Type*} [Fintype κ] {C : Contour}
    {F : ℂ → Matrix ι κ ℂ} {G : ℂ → Matrix κ ν ℂ}
    (hF : MatrixContinuous C F) (hG : MatrixContinuous C G) : MatrixContinuous C (fun z => F z*G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ (fun k _ => (hF i k).mul (hG k j))

theorem matrixContinuous_leftBasis {d : ℕ} [NeZero d] (a : Rates) (N : ℕ) (C : Contour) :
    MatrixContinuous C (leftBasis (d := d) a N) := by
  intro κ i
  by_cases h : (coordinate κ).2=i
  · simpa only [leftBasis,Matrix.of_apply,ite_eq_left h] using
      (differentiable_p a (coordinate κ).1).continuous.continuousOn
  · simp only [leftBasis,Matrix.of_apply,ite_eq_right h]
    exact continuousOn_const

theorem matrixContinuous_rightBasis {d : ℕ} [NeZero d] (a : Rates) (M N : ℕ) (C : Contour) :
    MatrixContinuous C (rightBasis (d := d) a M N) := by
  intro i μ
  by_cases h : (coordinate μ).2=i
  · simpa only [rightBasis,dualBasis,Matrix.transpose_apply,Matrix.of_apply,ite_eq_left h,dual] using
      (dualPolynomial a M N (coordinate μ).1).continuous.continuousOn
  · simp only [rightBasis,dualBasis,Matrix.transpose_apply,Matrix.of_apply,ite_eq_right h]
    exact continuousOn_const

theorem matrixContinuous_weight {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) : MatrixContinuous C (matrixWeight a f N M m) := by
  intro i j
  exact ((BlockToeplitzBridge.holomorphic_symbolPrefix hf i j).continuousOn.mono
    (fun _ hz => hC.1 (Or.inl hz))).div (differentiable_p a (M+N)).continuous.continuousOn
      (fun z hz => p_ne_zero_on_trace hC (M+N) hz)

/-- Entrywise contour integration commutes with a finite constant left matrix. -/
theorem matrixIntegral_const_mul {ι κ ν : Type*} [Fintype κ] (C : Contour)
    (A : Matrix ι κ ℂ) (F : ℂ → Matrix κ ν ℂ) (hF : MatrixContinuous C F) :
    matrixIntegral C (fun z => A*F z)=A*matrixIntegral C F := by
  ext i j
  change C.integral (fun z => ∑ k, A i k*F z k j)=∑ k, A i k*C.integral (fun z => F z k j)
  rw [C.integral_finset_sum Finset.univ (fun k z => A i k*F z k j)
    (fun k _ => (hF k j).const_mul (A i k))]
  simp_rw [C.integral_const_mul]

/-- Entrywise contour integration commutes with a finite constant right matrix. -/
theorem matrixIntegral_mul_const {ι κ ν : Type*} [Fintype κ] (C : Contour)
    (F : ℂ → Matrix ι κ ℂ) (A : Matrix κ ν ℂ) (hF : MatrixContinuous C F) :
    matrixIntegral C (fun z => F z*A)=matrixIntegral C F*A := by
  ext i j
  change C.integral (fun z => ∑ k, F z i k*A k j)=∑ k, C.integral (fun z => F z i k)*A k j
  rw [C.integral_finset_sum Finset.univ (fun k z => F z i k*A k j)
    (fun k _ => (hF i k).mul_const (A k j))]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [mul_comm] using C.integral_const_mul (A k j) (fun z => F z i k)

end InhomogeneousModels.BlockToeplitzPolynomial
