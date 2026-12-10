module

public import InhomogeneousModels.BlockToeplitzBridgeKernelCorrelation
public import InhomogeneousModels.BlockToeplitzPolynomialReproduction

                                                                          
                                                                       
                                                                             

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace InhomogeneousModels.BlockToeplitzBridge

open BlockToeplitz BlockToeplitzPolynomial

private def initialIntegrand {d : ℕ} [NeZero d] (a : Rates) (F : Symbol d)
    (N x : ℕ) (z : ℂ) : Matrix (Fin (d*N)) (Fin d) ℂ :=
  (p a (x+1) z)⁻¹ • (leftBasis a N z * F z)

private def terminalIntegrand {d : ℕ} [NeZero d] (a : Rates) (F : Symbol d)
    (N M y : ℕ) (w : ℂ) : Matrix (Fin d) (Fin (d*N)) ℂ :=
  (p a y w/p a (M+N) w) • (F w * rightBasis a M N w)

private theorem initialIntegrand_apply {d : ℕ} [NeZero d] (a : Rates) (F : Symbol d)
    (N x : ℕ) (z : ℂ) (κ : Fin (d*N)) (j : Fin d) :
    initialIntegrand a F N x z κ j =
      p a (coordinate κ).1 z/p a (x+1) z * F z (coordinate κ).2 j := by
  simp [initialIntegrand, Matrix.mul_apply, leftBasis, ite_mul, div_eq_mul_inv]
  ring

private theorem terminalIntegrand_apply {d : ℕ} [NeZero d] (a : Rates) (F : Symbol d)
    (N M y : ℕ) (w : ℂ) (i : Fin d) (μ : Fin (d*N)) :
    terminalIntegrand a F N M y w i μ =
      (p a y w/p a (M+N) w) * F w i (coordinate μ).2 * dual a M N (coordinate μ).1 w := by
  simp [terminalIntegrand, Matrix.mul_apply, rightBasis, dualBasis, mul_ite, eq_comm]
  ring

private theorem initialIntegral_eq_flat {a : Rates} {C : Contour} {d : ℕ} [NeZero d]
    (F : Symbol d) (N x : ℕ) (κ : Fin (d*N)) (j : Fin d) :
    -(a.atSite x : ℂ)⁻¹ * matrixIntegral C (initialIntegrand a F N x) κ j =
      flat a C F κ.val (x*d+j.val) := by
  rw [← coordinate_encode κ, flat_apply_blockIndices, toeplitz]
  simp only [matrixIntegral, Matrix.of_apply, initialIntegrand_apply]

private theorem terminalIntegral_eq_flat {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] (F : Symbol d)
    (N M y : ℕ) (i : Fin d) (μ : Fin (d*N)) :
    matrixIntegral C (terminalIntegrand a F N M y) i μ =
      flat a C F (y*d+i.val) (d*M+μ.val) := by
  have hμ : d*M+μ.val = (M+(coordinate μ).1)*d+(coordinate μ).2.val := by
    rw [← coordinate_encode μ]
    ring
  rw [hμ, flat_apply_blockIndices, toeplitz]
  simp only [matrixIntegral, Matrix.of_apply, terminalIntegrand_apply]
  rw [← C.integral_const_mul]
  apply C.integral_congr
  intro w hw
  dsimp only
  rw [dual_eq_ratio hC M N (coordinate μ).1 (coordinate_block_lt μ) hw]
  field_simp [p_ne_zero_on_trace hC (M+N) hw,
    p_ne_zero_on_trace hC (M+(coordinate μ).1+1) hw]

private theorem matrixContinuous_initialIntegrand {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {F : Symbol d} (hF : Holomorphic R F)
    (N x : ℕ) : MatrixContinuous C (initialIntegrand a F N x) := by
  intro κ j
  simp_rw [initialIntegrand_apply]
  exact ((differentiable_p a (coordinate κ).1).continuous.continuousOn.div
    (differentiable_p a (x+1)).continuous.continuousOn
    (fun z hz => p_ne_zero_on_trace hC (x+1) hz)).mul
    ((hF (coordinate κ).2 j).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))

private theorem matrixContinuous_terminalIntegrand {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {F : Symbol d} (hF : Holomorphic R F)
    (N M y : ℕ) : MatrixContinuous C (terminalIntegrand a F N M y) := by
  intro i μ
  simp_rw [terminalIntegrand_apply]
  exact (((differentiable_p a y).continuous.continuousOn.div
    (differentiable_p a (M+N)).continuous.continuousOn
    (fun z hz => p_ne_zero_on_trace hC (M+N) hz)).mul
    ((hF i (coordinate μ).2).continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))).mul
    (dualPolynomial a M N (coordinate μ).1).continuous.continuousOn

private theorem matrixIntegral_iterated_mul {ι κ ν ρ : Type*} [Fintype κ] [Fintype ν]
    (C : Contour) (B : ℂ → Matrix ι κ ℂ) (G : Matrix κ ν ℂ) (F : ℂ → Matrix ν ρ ℂ)
    (hB : MatrixContinuous C B) (hF : MatrixContinuous C F) :
    matrixIntegral C (fun w => matrixIntegral C (fun z => B w * G * F z)) =
      matrixIntegral C B * G * matrixIntegral C F := by
  simp_rw [matrixIntegral_const_mul C _ F hF, Matrix.mul_assoc]
  exact matrixIntegral_mul_const C B _ hB

/-- Equation (132) in source order. The entry at `(r,x*d+j),(s,y*d+i)`
is displayed in matrix coordinate `(i,j)`. -/
def blockIntegralKernel {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) (r s : Fin (m+1)) (x y : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j =>
    (if s<r then (a.atSite x : ℂ)⁻¹ * C.integral (fun z =>
      p a y z/p a (x+1) z * intervalSymbol f (s.val+1) (r.val+1) z i j) else 0) -
    (a.atSite x : ℂ)⁻¹ * C.integral (fun w => C.integral (fun z =>
      (intervalSymbol f (s.val+1) (m+2) w *
        reproducingKernel a C f N M m w z * intervalSymbol f 0 (r.val+1) z) i j *
          (p a y w/(p a (M+N) w * p a (x+1) z)))))

private theorem sourceKernel_sum_eq_integral {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → Symbol d}
    (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (r s : Fin (m+1)) (x y : ℕ) (i j : Fin d) :
    (∑ κ : Fin (d*N), ∑ μ : Fin (d*N),
      flat a C (intervalSymbol f 0 (r.val+1)) κ.val (x*d+j.val) *
        (gram a C f N M m)⁻¹ μ κ *
        flat a C (intervalSymbol f (s.val+1) (m+2)) (y*d+i.val) (d*M+μ.val)) =
    -(a.atSite x : ℂ)⁻¹ * C.integral (fun w => C.integral (fun z =>
      (intervalSymbol f (s.val+1) (m+2) w *
        reproducingKernel a C f N M m w z * intervalSymbol f 0 (r.val+1) z) i j *
          (p a y w/(p a (M+N) w * p a (x+1) z)))) := by
  let F := intervalSymbol f 0 (r.val+1)
  let B := intervalSymbol f (s.val+1) (m+2)
  let G := (gram a C f N M m)⁻¹
  let I := initialIntegrand a F N x
  let T := terminalIntegrand a B N M y
  have hI := matrixContinuous_initialIntegrand (d := d) hC
    (F := F) (holomorphic_intervalSymbol (fun u hu => hf u (by have := r.isLt; omega))) N x
  have hT := matrixContinuous_terminalIntegrand (d := d) hC
    (F := B) (holomorphic_intervalSymbol (fun u hu => hf u (by omega))) N M y
  have he (w z : ℂ) :
      (T w * G * I z) i j = (B w * reproducingKernel a C f N M m w z * F z) i j *
        (p a y w/(p a (M+N) w * p a (x+1) z)) := by
    simp only [T, G, I, initialIntegrand, terminalIntegrand, Matrix.smul_mul, Matrix.mul_smul,
      reproducingKernel, Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hint : (fun w => C.integral (fun z =>
      (B w * reproducingKernel a C f N M m w z * F z) i j *
        (p a y w/(p a (M+N) w * p a (x+1) z)))) =
      (fun w => C.integral (fun z => (T w * G * I z) i j)) := by
    funext w
    exact congrArg C.integral (funext fun z => (he w z).symm)
  change _ = -(a.atSite x : ℂ)⁻¹ * C.integral (fun w => C.integral (fun z =>
    (B w * reproducingKernel a C f N M m w z * F z) i j *
      (p a y w/(p a (M+N) w * p a (x+1) z))))
  rw [hint]
  change _ = -(a.atSite x : ℂ)⁻¹ * (matrixIntegral C (fun w =>
    matrixIntegral C (fun z => T w * G * I z))) i j
  rw [matrixIntegral_iterated_mul C T G I hT hI]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro μ _
  rw [← initialIntegral_eq_flat F N x κ j, ← terminalIntegral_eq_flat hC B N M y i μ]
  change (-(a.atSite x : ℂ)⁻¹ * matrixIntegral C I κ j) * G μ κ * matrixIntegral C T i μ = _
  ring

/-- The exact bridge kernel (141) equals the corrected double-integral
formula (132) on the complete half-line, using the polynomial `R_N`. -/
theorem sourceKernel_eq_blockIntegralKernel {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → Symbol d}
    (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (r s : Fin (m+1)) (x y : ℕ) (i j : Fin d) :
    sourceKernel a C f N M m (r,x*d+j.val) (s,y*d+i.val) =
      blockIntegralKernel a C f N M m r s x y i j := by
  rw [sourceKernel, blockIntegralKernel, Matrix.of_apply]
  rw [sourceKernel_sum_eq_integral hC N M m hf r s x y i j]
  rw [sub_eq_add_neg, neg_mul]
  congr 1
  split_ifs with h
  · rw [flat_apply_blockIndices, toeplitz, neg_mul, neg_neg]
  · rfl

end InhomogeneousModels.BlockToeplitzBridge
