module

public import InhomogeneousModels.BlockToeplitzRHPChristoffelDarboux

/-! Eq. (133) has the defining right-reproducing property in Proposition
13.14. A divided difference lowers each test degree, so the two moment
systems remove precisely the unwanted term. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzRHP

open BlockToeplitzPolynomial

theorem matrixIntegral_congr {ι κ : Type*} (C : Contour)
    {F G : ℂ → Matrix ι κ ℂ} (h : EqOn F G C.trace) :
    matrixIntegral C F=matrixIntegral C G := by
  ext i j
  exact C.integral_congr (fun z hz => congrArg (fun A => A i j) (h hz))

/-- Both left blocks kill all the requested right tests of degree less
than (N-1). -/
theorem leftColumn_pairing_zero {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<((N-1 : ℕ) : WithBot ℕ)) :
    matrixIntegral C (fun z => evaluate (leftColumnPolynomial a C f N M m) z *
      matrixWeight a f N M m z * (evaluate S z).transpose)=0 := by
  have hs : ∀ i j,(S i j).degree<(N : WithBot ℕ) := by
    intro i j
    exact (hS i j).trans (WithBot.coe_lt_coe.mpr (Nat.sub_lt hN Nat.one_pos))
  have hp := monicPolynomial_orthogonality hC N M m hf hG S hs
  have hq := lowerPolynomial_pairing hC N M m hf hG S hs
  have hc : transposeCoefficient S (N-1)=0 := by
    ext i j
    exact Polynomial.coeff_eq_zero_of_degree_lt (hS j i)
  rw [hc,neg_zero] at hq
  simp_rw [leftColumnPolynomial,evaluate_fromRows,Matrix.fromRows_mul]
  ext i j
  cases i with
  | inl i =>
    exact congrArg (fun A : Matrix (Fin d) ι ℂ => A i j) hp
  | inr i =>
    exact congrArg (fun A : Matrix (Fin d) ι ℂ => A i j) hq

/-- Exact right reproduction of the polynomial extending Eq. (133). -/
theorem cdPolynomial_reproduces {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {ι : Type*} (S : Matrix ι (Fin d) (Polynomial ℂ))
    (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) {w : ℂ} (hw : w∉C.trace)
    (hY : IsUnit (solutionMatrix a C f N M m w).det) :
    matrixIntegral C (fun z => evaluate (cdPolynomial a C f N M m w) z *
      matrixWeight a f N M m z * (evaluate S z).transpose)=(evaluate S w).transpose := by
  let A := evaluate (leftColumnPolynomial a C f N M m)
  let E := fun z => A z*matrixWeight a f N M m z
  let B := lowerRowSelector d*(solutionMatrix a C f N M m w)⁻¹
  let T := (evaluate S w).transpose
  let D := matrixDifferenceQuotient S w
  let H := fun z => (z-w)⁻¹ • E z
  have hE : MatrixContinuous C E :=
    matrixContinuous_mul (matrixContinuous_evaluate C _) (matrixContinuous_weight hC N M m hf)
  have hH : MatrixContinuous C H := fun i j =>
    (inverse_sub_continuousOn C hw).mul (hE i j)
  have hHT : MatrixContinuous C (fun z => H z*T) :=
    matrixContinuous_mul hH (fun _ _ => continuousOn_const)
  have hD : MatrixContinuous C (fun z => E z*(evaluate D z).transpose) :=
    matrixContinuous_mul hE (fun i j => matrixContinuous_evaluate C D j i)
  have hsum : MatrixContinuous C (fun z => H z*T+E z*(evaluate D z).transpose) :=
    fun i j => (hHT i j).add (hD i j)
  have he : EqOn
      (fun z => evaluate (cdPolynomial a C f N M m w) z*matrixWeight a f N M m z*
        (evaluate S z).transpose)
      (fun z => B*(H z*T+E z*(evaluate D z).transpose)) C.trace := by
    intro z hz
    have hn : z≠w := fun heq => hw (heq ▸ hz)
    have heval : evaluate (cdPolynomial a C f N M m w) z=(z-w)⁻¹ • (B*A z) := by
      rw [evaluate_cdPolynomial_eq_selectors a C f N M m hn hY,solutionMatrix_mul_upperSelector]
    have hdiff : (evaluate D z).transpose=(z-w)⁻¹ • ((evaluate S z).transpose-T) := by
      dsimp only [D]
      rw [evaluate_matrixDifferenceQuotient S hn,Matrix.transpose_smul,Matrix.transpose_sub]
    change evaluate (cdPolynomial a C f N M m w) z*matrixWeight a f N M m z*(evaluate S z).transpose =
      B*(H z*T+E z*(evaluate D z).transpose)
    rw [heval,hdiff]
    simp only [H,E,T,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,
      Matrix.mul_assoc,smul_sub,add_sub_cancel]
  have hzero : matrixIntegral C (fun z => E z*(evaluate D z).transpose)=0 :=
    leftColumn_pairing_zero hC N M m hN hf hG D (fun i j =>
      differenceQuotient_degree_lt _ w (degree_le_pred_of_lt hN (hS i j)))
  rw [matrixIntegral_congr C he,matrixIntegral_const_mul C B _ hsum,
    matrixIntegral_add C _ _ hHT hD,matrixIntegral_mul_const C H T hH,hzero,add_zero]
  change B*(matrixIntegral C (fun s => (s-w)⁻¹ •
    (evaluate (leftColumnPolynomial a C f N M m) s*matrixWeight a f N M m s))*T)=T
  rw [← solutionMatrix_mul_lowerSelector]
  dsimp only [B]
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hY,
    lowerRowSelector_mul_lowerSelector,Matrix.one_mul]

/-- The composed Cauchy expression extends to the actual reproducing
polynomial (138), including its value on the diagonal. -/
theorem evaluate_cdPolynomial_eq_reproducingKernel {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0)
    {w : ℂ} (hw : w∉C.trace) (hY : IsUnit (solutionMatrix a C f N M m w).det) (z : ℂ) :
    evaluate (cdPolynomial a C f N M m w) z = reproducingKernel a C f N M m w z := by
  obtain ⟨A, hA⟩ := exists_left_matrix a N (cdPolynomial a C f N M m w)
    (cdPolynomial_degree a C f N M m w)
  let F : ℂ → Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
    fun v => leftBasis a N v*matrixWeight a f N M m v*rightBasis a M N v
  have hF : MatrixContinuous C F := matrixContinuous_basisProduct hC N M m hf
  have hpair := cdPolynomial_reproduces hC N M m hN hf hG (dualPolynomialBasis a M N)
    (dualPolynomialBasis_degree a M N) hw hY
  simp_rw [evaluate_dualPolynomialBasis_transpose,hA,Matrix.mul_assoc] at hpair
  have heF : (fun v => A*(leftBasis a N v*(matrixWeight a f N M m v*rightBasis a M N v))) =
      (fun v => A*F v) := by funext v; simp only [F,Matrix.mul_assoc]
  rw [heF] at hpair
  rw [matrixIntegral_const_mul C A F hF,gram_eq_pairing hC f N M m] at hpair
  have hsol : A=rightBasis a M N w*(BlockToeplitzBridge.gram a C f N M m)⁻¹ := by
    rw [← hpair]
    exact (Matrix.mul_nonsing_inv_cancel_right _ A (isUnit_iff_ne_zero.mpr hG)).symm
  rw [hA,hsol,reproducingKernel]

/-- Exact Eq. (133), in the orientation fixed by the polynomial kernel
(138). The proof uses the specified analytic matrix and its genuine inverse. -/
theorem reproducingKernel_eq_rhp {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0)
    {w z : ℂ} (hw : w∉sphere c r) (hz : z≠w) :
    reproducingKernel a (circleContour c r hr) f N M m w z =
      (z-w)⁻¹ • ((lowerRowSelector d*(solutionMatrix a (circleContour c r hr) f N M m w)⁻¹) *
        (solutionMatrix a (circleContour c r hr) f N M m z*upperSelector d)) := by
  have hY : IsUnit (solutionMatrix a (circleContour c r hr) f N M m w).det := by
    rw [solutionMatrix_det_eq_one hr hC N M m hN hf hG hw]
    exact isUnit_one
  have hw' : w∉(circleContour c r hr).trace := by simpa only [circleContour_trace] using hw
  exact (evaluate_cdPolynomial_eq_reproducingKernel hC N M m hN hf hG hw' hY z).symm.trans
    (evaluate_cdPolynomial_eq_selectors a (circleContour c r hr) f N M m hz hY)

end InhomogeneousModels.BlockToeplitzRHP
