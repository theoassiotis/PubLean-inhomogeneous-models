module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.NoncommRing

/-! A finite extended-kernel determinant identity. All matrices, inverses,
and perturbed pairing matrices have actual algebraic bodies. The hypotheses
are determinant/invertibility facts, not a correlation conclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures.EynardMehta

variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- Actual resolvent pairing of virtual injections and terminal functions. -/
def extendedGram (W : Matrix β β R) (U : Matrix α β R) (V : Matrix β α R) : Matrix α α R :=
  U * (1-W)⁻¹ * V

/-- The finite Eynard--Mehta resolvent kernel before expressing its positive
part through a chosen biorthogonal basis. -/
def extendedKernel (W : Matrix β β R) (U : Matrix α β R) (V : Matrix β α R) : Matrix β β R :=
  (1-W)⁻¹ * (-W + V * (extendedGram W U V)⁻¹ * U * (1-W)⁻¹)

/-- Exact finite Fredholm determinant identity for a determinant-one transfer
resolvent and its determinant-one multiplicative perturbation. -/
theorem extended_generating_determinant (W D : Matrix β β R)
    (U : Matrix α β R) (V : Matrix β α R)
    (hA : (1-W).det = 1) (hB : (1-W*(1+D)).det = 1)
    (hG : IsUnit (extendedGram W U V).det) :
    (U * (1+D) * (1-W*(1+D))⁻¹ * V).det =
      (extendedGram W U V).det * (1 + D * extendedKernel W U V).det := by
  let A : Matrix β β R := 1-W
  let B : Matrix β β R := 1-W*(1+D)
  let G : Matrix α α R := extendedGram W U V
  let T : Matrix β β R := V * G⁻¹ * U * A⁻¹
  let K : Matrix β β R := A⁻¹ * (-W+T)
  have hAu : IsUnit A.det := hA ▸ isUnit_one
  have hBu : IsUnit B.det := hB ▸ isUnit_one
  have hAD : A * (1+D) = B + D := by
    dsimp [A, B]
    noncomm_ring
  have hstep : (1+D) * B⁻¹ = A⁻¹ + A⁻¹ * D * B⁻¹ := by
    calc
      (1+D) * B⁻¹ = (A⁻¹ * A) * (1+D) * B⁻¹ := by
        rw [Matrix.nonsing_inv_mul A hAu, Matrix.one_mul]
      _ = A⁻¹ * (B+D) * B⁻¹ := by rw [Matrix.mul_assoc A⁻¹ A, hAD]
      _ = A⁻¹ + A⁻¹ * D * B⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc A⁻¹ B,
          Matrix.mul_nonsing_inv B hBu, Matrix.mul_one]
  have hGG : U * (1+D) * B⁻¹ * V = G + (U * A⁻¹ * D) * (B⁻¹ * V) := by
    calc
      U * (1+D) * B⁻¹ * V = U * ((1+D) * B⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = G + (U * A⁻¹ * D) * (B⁻¹ * V) := by
        rw [hstep, Matrix.mul_add, Matrix.add_mul]
        simp only [G, extendedGram, A, Matrix.mul_assoc]
  have hfactor : 1 + (B⁻¹ * V) * G⁻¹ * (U * A⁻¹ * D) = B⁻¹ * (B + T * D) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul B hBu]
    simp only [T, Matrix.mul_assoc]
  have hH : A * (1 + K * D) = B + T * D := by
    dsimp only [K]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAu, Matrix.one_mul]
    dsimp [A, B]
    noncomm_ring
  have hBi : B⁻¹.det = 1 := by
    have h := Matrix.det_nonsing_inv_mul_det B hBu
    rw [hB, mul_one] at h
    exact h
  change (U * (1+D) * B⁻¹ * V).det = G.det * (1+D*K).det
  rw [hGG, Matrix.det_add_mul (U * A⁻¹ * D) (B⁻¹ * V) hG,
    hfactor, Matrix.det_mul, hBi, one_mul, ← hH, Matrix.det_mul, hA,
    one_mul, Matrix.det_one_add_mul_comm K D]

end DetStructures.EynardMehta
