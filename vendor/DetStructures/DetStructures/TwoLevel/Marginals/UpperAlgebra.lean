module
public import DetStructures.TwoLevel.Marginals.UpperColumns

/-! The cumulative-column determinant evaluation in the upper marginal. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

theorem det_fromBlocks_column_shear {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (T : Matrix m m ℝ) (B : Matrix m n ℝ) (G : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks (T + B * G) B (D * G) D).det = T.det * D.det := by
  have he : Matrix.fromBlocks (T + B * G) B (D * G) D =
      Matrix.fromBlocks T B 0 D * Matrix.fromBlocks (1 : Matrix m m ℝ) 0 G 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  simp

def thresholdMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if i ≤ j then 1 else 0

theorem thresholdMatrix_det (n : ℕ) : (thresholdMatrix n).det = 1 := by
  have hd : (thresholdMatrix n).det = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      by_cases hi : i = 0
      · subst i; simp [thresholdMatrix]
      · have hle : ¬ i ≤ 0 := by
          intro h
          apply hi
          apply Fin.ext
          have hh : i.val ≤ 0 := by simpa only [Fin.le_def, Fin.val_zero] using h
          simpa only [Fin.val_zero] using Nat.eq_zero_of_le_zero hh
        simp [thresholdMatrix, hi, hle]
    · intro i j
      simp only [thresholdMatrix, Matrix.one_apply, one_mul]
      by_cases hij : i = j.succ
      · subst i
        simp
      · by_cases hle : i ≤ j.castSucc
        · have hs : i ≤ j.succ := hle.trans (Fin.castSucc_le_succ j)
          simp [hij, hle, hs]
        · have hs : ¬ i ≤ j.succ := by
            simp only [Fin.le_def] at hle ⊢
            have hne : i.val ≠ j.val + 1 := fun h => hij (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_castSucc] at *
            omega
          simp [hij, hle, hs]
  rw [hd, Matrix.det_one]

def lambdaEmbedding (E : Environment) {n : ℕ} (v : Row n) :
    Matrix (Fin n) (Fin (n + 1)) ℝ := fun i j =>
  if i.castSucc = j then E.rate (v i) else 0

theorem mul_lambdaEmbedding {n : ℕ} {κ : Type*} (E : Environment) (v : Row n)
    (A : Matrix κ (Fin n) ℝ) (i : κ) (j : Fin n) :
    (A * lambdaEmbedding E v) i j.castSucc = A i j * E.rate (v j) := by
  simp [Matrix.mul_apply, lambdaEmbedding, Fin.castSucc_inj]

theorem mul_lambdaEmbedding_last {n : ℕ} {κ : Type*} (E : Environment) (v : Row n)
    (A : Matrix κ (Fin n) ℝ) (i : κ) :
    (A * lambdaEmbedding E v) i (Fin.last n) = 0 := by
  simp [Matrix.mul_apply, lambdaEmbedding, Fin.castSucc_ne_last]

def cumulativeUpperBlock (E : Environment) (t : ℝ) {n : ℕ}
    (x : Row (n + 1)) (v : Row n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases 1 (fun j => cumulative E t (x i) (v j)) j

def cumulativeLowerBlock (E : Environment) (t : ℝ) {n : ℕ}
    (y v : Row n) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases 0 (fun j => E.rate (v j) * birth E t (y i) (v j)) j

theorem cumulativeUpperBlock_eq (E : Environment) (t : ℝ) {n : ℕ}
    (x : Row (n + 1)) (v : Row n) :
    cumulativeUpperBlock E t x v = thresholdMatrix n + rightBlock E t x v * lambdaEmbedding E v := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [cumulativeUpperBlock, Matrix.add_apply, thresholdMatrix, mul_lambdaEmbedding_last, Fin.le_last]
  · rw [Matrix.add_apply, mul_lambdaEmbedding]
    simp only [cumulativeUpperBlock, Fin.lastCases_castSucc, thresholdMatrix, rightBlock,
      Fin.le_def, Fin.val_castSucc]
    have hv : E.rate (v j) ≠ 0 := (rate_pos E _).ne'
    field_simp
    ring

theorem cumulativeLowerBlock_eq (E : Environment) (t : ℝ) {n : ℕ} (y v : Row n) :
    cumulativeLowerBlock E t y v =
      (Matrix.of (fun i j : Fin n => birth E t (y i) (v j))) * lambdaEmbedding E v := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [cumulativeLowerBlock, mul_lambdaEmbedding_last]
  · rw [mul_lambdaEmbedding]
    simp [cumulativeLowerBlock, mul_comm]

theorem cumulative_twoKernel_det (E : Environment) (t : ℝ) {n : ℕ}
    (y v : Row n) (x : Row (n + 1)) :
    (Matrix.fromBlocks (cumulativeUpperBlock E t x v) (rightBlock E t x v)
      (cumulativeLowerBlock E t y v) (fun i j => birth E t (y i) (v j))).det =
        karlinMcGregor E n t y v := by
  rw [cumulativeUpperBlock_eq, cumulativeLowerBlock_eq]
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => birth E t (y i) (v j)
  change (Matrix.fromBlocks (thresholdMatrix n + rightBlock E t x v * lambdaEmbedding E v)
    (rightBlock E t x v) (D * lambdaEmbedding E v) D).det = D.det
  rw [det_fromBlocks_column_shear, thresholdMatrix_det, one_mul]

end DetStructures.TL
