module
public import DetStructures.TwoLevel.Marginals.UpperSummability
public import DetStructures.TwoLevel.Marginals.UpperAlgebra

/-! Tail-column step toward the remaining upper marginal assembly. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

theorem upperColumn_tail_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (y : Row n) (x : Row (n + 1)) (v : ℕ) :
    HasSum (fun k => upperColumn E t y x (k + (v + 1)))
      (Sum.elim (fun i => 1 - cumulative E t (x i) v)
        (fun i => -E.rate v * birth E t (y i) v)) := by
  apply (hasSum_nat_add_iff (v + 1)).2
  convert upperColumn_hasSum E t ht y x using 1
  rw [upperColumn_cumulative E t ht y x v]
  funext i
  cases i with
  | inl i => simp
  | inr i => simp

theorem det_updateCol_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) {f : ℕ → ι → ℝ} {v : ι → ℝ} (hf : HasSum f v) :
    HasSum (fun k => (A.updateCol j (f k)).det) (A.updateCol j v).det := by
  let L := Matrix.detRowAlternating.toMultilinearMap.toLinearMap A.transpose j
  have h := L.toContinuousLinearMap.hasSum hf
  convert h using 1
  · funext k
    rw [← Matrix.det_transpose]
    change (A.updateCol j (f k)).transpose.det = Matrix.det (Function.update A.transpose j (f k))
    congr 1
    ext i l
    by_cases hi : i = j <;> simp [Matrix.updateCol, Function.update, Matrix.transpose_apply, hi]
  · rw [← Matrix.det_transpose]
    change (A.updateCol j v).transpose.det = Matrix.det (Function.update A.transpose j v)
    congr 1
    ext i l
    by_cases hi : i = j <;> simp [Matrix.updateCol, Function.update, Matrix.transpose_apply, hi]

theorem twoKernel_update_upper_tail_hasSum (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x z : Row (n + 1)) (j : Fin (n + 1)) (a : ℕ) :
    HasSum (fun k : ℕ => twoKernel E n t y v x (Function.update z j (k + (a + 1))))
      ((twoMatrix E n t y v x z).updateCol (.inl j)
        (Sum.elim (fun i => 1 - cumulative E t (x i) a)
          (fun i => -E.rate a * birth E t (y i) a))).det := by
  simp_rw [twoKernel_eq_twoMatrix, twoMatrix_update_upper]
  exact det_updateCol_hasSum (twoMatrix E n t y v x z) (Sum.inl j)
    (upperColumn_tail_hasSum E t ht y x a)

end DetStructures.TL
