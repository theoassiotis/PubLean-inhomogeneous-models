module

public import InhomogeneousModels.BridgeScalarRHPData
public import InhomogeneousModels.BlockToeplitzRHPReproduction

/-! The mixed interior–exterior Christoffel–Darboux formula used in the
shifted scalar contours of Proposition 13.16. -/
@[expose] public section

noncomputable section

open Metric Set

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge BlockToeplitzRHP BridgeRHP

private theorem shift_dist_one (z : ℂ) : dist (1-z) (1:ℂ) = ‖z‖ := by
  rw [dist_eq_norm, show (1-z)-1 = -z by ring, norm_neg]

/-- On the interior side the shifted branch evaluates the actual finite (Y). -/
theorem shiftedInside_eq_solution {a : Rates} {R : ℝ} (hC : RateContour a R sourceContour)
    {f : ℕ → Symbol 1} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    {z : ℂ} (hz : ‖z‖<1) :
    shiftedInside a f N M m z =
      (-1 : ℂ)^N • scalarBlockMatrix (solutionMatrix a sourceContour f N M m (1-z)) := by
  have hb : 1-z∈ball (1:ℂ) 1 := by simpa only [mem_ball,shift_dist_one] using hz
  have hy := solutionMatrix_eq_inside zero_lt_one hC N M m hf hb
  simp only [shiftedInside,sourceContour,hy]

/-- On the exterior side the shifted branch evaluates the actual finite (Y). -/
theorem shiftedOutside_eq_solution {a : Rates} {R : ℝ} (hC : RateContour a R sourceContour)
    {f : ℕ → Symbol 1} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    {w : ℂ} (hw : 1<‖w‖) :
    shiftedOutside a f N M m w =
      (-1 : ℂ)^N • scalarBlockMatrix (solutionMatrix a sourceContour f N M m (1-w)) := by
  have hb : 1-w∈(closedBall (1:ℂ) 1)ᶜ := by
    simpa only [mem_compl_iff,mem_closedBall,shift_dist_one,not_le] using hw
  have hy := solutionMatrix_eq_outside zero_lt_one hC N M m hf hb
  simp only [shiftedOutside,sourceContour,hy]

private theorem scalarBlockMatrix_det (A : BlockMatrix 1) :
    (scalarBlockMatrix A).det = A.det :=
  Matrix.det_reindexAlgEquiv ℂ ℂ scalarBlockEquiv A

private theorem shiftedNormalization_det (A : BlockMatrix 1) (N : ℕ) :
    (((-1 : ℂ)^N) • scalarBlockMatrix A).det = A.det := by
  rw [Matrix.det_smul, Fintype.card_fin, scalarBlockMatrix_det, ← pow_mul, Nat.mul_comm N 2, pow_mul]
  norm_num

/-- The two scalar continuations have unit determinant on their respective
closed sides, including the inherited unit-circle boundary values. -/
theorem shiftedSolution_determinant_pieces {a : Rates} {R : ℝ}
    (hC : RateContour a R sourceContour) {f : ℕ → Symbol 1} (N M m : ℕ) (hN : 0<N)
    (hf : HolomorphicPrefix R f (m+1)) (hG : (gram a sourceContour f N M m).det≠0) :
    (∀ z, ‖z‖ ≤ 1 → (shiftedInside a f N M m z).det = 1) ∧
      (∀ w, 1 ≤ ‖w‖ → (shiftedOutside a f N M m w).det = 1) := by
  obtain ⟨hi,ho⟩ := solutionMatrix_determinant_pieces zero_lt_one hC N M m hN hf hG
  constructor
  · intro z hz
    have hb : 1-z∈closedBall (1:ℂ) 1 := by simpa only [mem_closedBall,shift_dist_one] using hz
    simpa only [shiftedInside,shiftedNormalization_det,sourceContour] using hi _ hb
  · intro w hw
    have hb : 1-w∈(ball (1:ℂ) 1)ᶜ := by
      simpa only [mem_compl_iff,mem_ball,shift_dist_one,not_lt] using hw
    simpa only [shiftedOutside,shiftedNormalization_det,sourceContour] using ho _ hb

private theorem inv_smul_mul_smul {X Y : ScalarMatrix} {s : ℂ}
    (hs : s≠0) (hx : IsUnit X.det) : (s • X)⁻¹ * (s • Y) = X⁻¹ * Y := by
  have hinv : (s • X)⁻¹ = s⁻¹ • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
      Matrix.nonsing_inv_mul _ hx]
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem scalar_selectors (A : BlockMatrix 1) :
    (lowerRowSelector 1 * A * upperSelector 1) 0 0 = scalarBlockMatrix A 1 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, lowerRowSelector, upperSelector]

/-- Equation (133) on the two scalar shifted contours. The normalization
factor ((-1)^N) cancels, and the original (z-w) becomes (w-z). -/
theorem scalarReproducingKernel_eq_shifted_rhp {a : Rates} {R : ℝ}
    (hC : RateContour a R sourceContour) {steps : ℕ → DiscreteStep}
    (N M m : ℕ) (hN : 0<N) (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hG : (gram a sourceContour (bridgeSymbols steps) N M m).det≠0)
    {z w : ℂ} (hz : ‖z‖<1) (hw : 1<‖w‖) :
    scalarReproducingKernel a sourceContour steps N M m (1-w) (1-z) =
      ((shiftedOutside a (bridgeSymbols steps) N M m w)⁻¹ *
        shiftedInside a (bridgeSymbols steps) N M m z) 1 0 / (w-z) := by
  have hwo : 1-w∉sphere (1:ℂ) 1 := by
    simpa only [mem_sphere,shift_dist_one] using hw.ne'
  have hzw : (1:ℂ)-z ≠ 1-w := by
    intro he
    have he' : z=w := sub_right_inj.mp he
    exact (hz.trans hw).ne (congrArg norm he')
  let X := solutionMatrix a sourceContour (bridgeSymbols steps) N M m (1-w)
  let Y := solutionMatrix a sourceContour (bridgeSymbols steps) N M m (1-z)
  have hX : X.det = 1 := solutionMatrix_det_eq_one zero_lt_one hC N M m hN hf hG hwo
  have hx : IsUnit (scalarBlockMatrix X).det := by
    rw [scalarBlockMatrix_det,hX]
    exact isUnit_one
  have hs : (-1 : ℂ)^N≠0 := pow_ne_zero _ (by norm_num)
  have hxy : (lowerRowSelector 1 * X⁻¹) * (Y * upperSelector 1) =
      lowerRowSelector 1 * (X⁻¹ * Y) * upperSelector 1 := by
    simp only [Matrix.mul_assoc]
  have hr := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0)
    (reproducingKernel_eq_rhp zero_lt_one hC N M m hN hf hG hwo hzw)
  change scalarReproducingKernel a sourceContour steps N M m (1-w) (1-z) =
    ((((1-z)-(1-w))⁻¹ : ℂ) • ((lowerRowSelector 1 * X⁻¹) * (Y * upperSelector 1))) 0 0 at hr
  rw [hxy,Matrix.smul_apply,scalar_selectors,show (1-z)-(1-w) = w-z by ring,
    map_mul,scalarBlockMatrix_inv,smul_eq_mul] at hr
  rw [shiftedOutside_eq_solution hC N M m hf hw,shiftedInside_eq_solution hC N M m hf hz,
    inv_smul_mul_smul hs hx,div_eq_mul_inv,mul_comm]
  exact hr

end InhomogeneousModels.BridgeScalar
