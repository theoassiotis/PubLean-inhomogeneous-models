module
public import DetStructures.TwoLevel.Marginals
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Summable upper columns and their exact cumulative sums for equation (16). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

def upperColumn (E : Environment) (t : ℝ) {n : ℕ} (y : Row n) (x : Row (n + 1))
    (k : ℕ) : (Fin (n + 1) ⊕ Fin n) → ℝ :=
  Sum.elim (fun i => birth E t (x i) k)
    (fun i => -E.rate (y i) * (birth E t (y i + 1) k - birth E t (y i) k))

theorem upperColumn_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (y : Row n) (x : Row (n + 1)) :
    HasSum (upperColumn E t y x) (Sum.elim (fun _ => 1) (fun _ => 0)) := by
  apply Pi.hasSum.mpr
  intro i
  cases i with
  | inl i =>
    exact (birth_countingProbability E t ht (x i)).2.1.hasSum_iff.mpr
      (birth_countingProbability E t ht (x i)).2.2
  | inr i =>
    have hp := (birth_countingProbability E t ht (y i + 1)).2.1.hasSum_iff.mpr
      (birth_countingProbability E t ht (y i + 1)).2.2
    have hm := (birth_countingProbability E t ht (y i)).2.1.hasSum_iff.mpr
      (birth_countingProbability E t ht (y i)).2.2
    simpa only [upperColumn, Sum.elim_inr, sub_self, mul_zero] using (hp.sub hm).mul_left (-E.rate (y i))

theorem upperColumn_cumulative (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (y : Row n) (x : Row (n + 1)) (v : ℕ) :
    (∑ k ∈ Finset.range (v + 1), upperColumn E t y x k) =
      Sum.elim (fun i => cumulative E t (x i) v) (fun i => E.rate v * birth E t (y i) v) := by
  funext i
  cases i with
  | inl i => simp only [Finset.sum_apply, upperColumn, Sum.elim_inl, cumulative]
  | inr i =>
    simp only [Finset.sum_apply, upperColumn, Sum.elim_inr, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    have h := birth_duality E t ht (y i) v
    have hv : E.rate v ≠ 0 := (rate_pos E v).ne'
    field_simp at h ⊢
    nlinarith [h]

/-- A determinant varying in one summable column is itself summable. -/
theorem det_updateCol_summable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) {f : ℕ → ι → ℝ} (hf : Summable f) :
    Summable (fun k => (A.updateCol j (f k)).det) := by
  let L := (Matrix.detRowAlternating.toMultilinearMap.toLinearMap A.transpose j)
  have h := L.toContinuousLinearMap.summable hf
  convert h using 1
  funext k
  rw [← Matrix.det_transpose]
  change (A.updateCol j (f k)).transpose.det = Matrix.det (Function.update A.transpose j (f k))
  congr 1
  ext i l
  by_cases h : i = j <;> simp [Matrix.updateCol, Function.update, Matrix.transpose_apply, h]

def twoMatrix (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x z : Row (n + 1)) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (upperBlock E t x z) (rightBlock E t x v)
    (fun i j => -E.rate (y i) * (birth E t (y i + 1) (z j) - birth E t (y i) (z j)))
    (fun i j => birth E t (y i) (v j))

theorem twoKernel_eq_twoMatrix (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x z : Row (n + 1)) :
    twoKernel E n t y v x z = (twoMatrix E n t y v x z).det := rfl

theorem twoMatrix_update_upper (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x z : Row (n + 1)) (j : Fin (n + 1)) (k : ℕ) :
    twoMatrix E n t y v x (Function.update z j k) =
      (twoMatrix E n t y v x z).updateCol (.inl j) (upperColumn E t y x k) := by
  ext i l
  cases i with
  | inl i =>
    cases l with
    | inl l =>
      by_cases h : l = j
      · subst l; simp [twoMatrix, upperBlock, Matrix.updateCol, upperColumn]
      · simp [twoMatrix, upperBlock, Matrix.updateCol, upperColumn, h]
    | inr l => simp [twoMatrix, Matrix.updateCol]
  | inr i =>
    cases l with
    | inl l =>
      by_cases h : l = j
      · subst l; simp [twoMatrix, Matrix.updateCol, upperColumn]
      · simp [twoMatrix, Matrix.updateCol, upperColumn, h]
    | inr l => simp [twoMatrix, Matrix.updateCol]

/-- Each varying upper endpoint gives a genuinely summable determinant series. -/
theorem twoKernel_summable_update_upper (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x z : Row (n + 1)) (j : Fin (n + 1)) :
    Summable (fun k : ℕ => twoKernel E n t y v x (Function.update z j k)) := by
  simp_rw [twoKernel_eq_twoMatrix, twoMatrix_update_upper]
  exact det_updateCol_summable (twoMatrix E n t y v x z) (Sum.inl j)
    (upperColumn_hasSum E t ht y x).summable

end DetStructures.TL
