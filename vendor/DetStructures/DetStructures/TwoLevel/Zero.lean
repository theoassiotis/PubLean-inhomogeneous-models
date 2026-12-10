module
public import DetStructures.Foundations

                                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DetStructures

theorem twoKernel_zero_level (E : Environment) (t : ℝ)
    (y v : Row 0) (x z : Row 1) :
    twoKernel E 0 t y v x z = birth E t (x 0) (z 0) := by
  classical
  unfold twoKernel
  have hc : (fun (i : Fin 0) (j : Fin 1) =>
      -E.rate (y i) * (birth E t (y i + 1) (z j) - birth E t (y i) (z j))) = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hc, Matrix.det_fromBlocks_zero₂₁]
  simp [Matrix.det_unique]

theorem doobTwo_zero_level (E : Environment) (t : ℝ) (q r : TwoLevel 0) :
    doobTwo E 0 t q r = birth E t (upperRow q 0) (upperRow r 0) := by
  simp [doobTwo, h, twoKernel_zero_level]

end DetStructures
