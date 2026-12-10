module
public import DetStructures.TwoLevel.Dynamics

                                                                   
                                                       
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures.TwoDynamics.Continuation

theorem twoKernel_eq_zero_of_upper_last_lt (E : Environment) (n : ℕ) (t : ℝ)
    (q r : TwoLevel n) (h : upperRow r (Fin.last n) < upperRow q (Fin.last n)) :
    twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) = 0 := by
  rw [DetStructures.TwoDynamics.twoKernel_eq_det]
  apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inl (Fin.last n))
  intro c
  cases c with
  | inl j =>
    change birth E t (upperRow q (Fin.last n)) (upperRow r j) = 0
    apply birth_eq_zero_of_lt
    exact (r.val.2.property.monotone (Fin.le_last j)).trans_lt h
  | inr j =>
    have hy : lowerRow r j < upperRow r (Fin.last n) :=
      (r.property j).2.trans_le (r.val.2.property.monotone (Fin.le_last j.succ))
    have hc : cumulative E t (upperRow q (Fin.last n)) (lowerRow r j) = 0 := by
      unfold cumulative
      apply Finset.sum_eq_zero
      intro k hk
      apply birth_eq_zero_of_lt
      have hk' := Finset.mem_range.mp hk
      omega
    have hj : ¬ n ≤ j.val := by omega
    simp [twoMatrix, hc, hj]

end DetStructures.TwoDynamics.Continuation
