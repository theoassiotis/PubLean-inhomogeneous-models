module
public import DetStructures.TwoLevel.UpperMarginal

/-! Column multilinearity with the lower target columns held fixed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL.LowerMarginal

def fixedColumnDet {m n : ℕ}
    (B : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ) :
    MultilinearMap ℝ (fun _ : Fin m => (Fin m ⊕ Fin n) → ℝ) ℝ :=
  ((Matrix.detRowAlternating.toMultilinearMap).domDomCongr
    (Equiv.sumComm (Fin m) (Fin n))).currySum B.transpose

theorem fixedColumnDet_apply {m n : ℕ}
    (B : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ)
    (C : Fin m → (Fin m ⊕ Fin n) → ℝ) :
    fixedColumnDet B C = Matrix.det (fun i j => Sum.elim (fun j => C j i) (B i) j) := by
  rw [← Matrix.det_transpose]
  change Matrix.det (fun i => Sum.elim B.transpose C ((Equiv.sumComm (Fin m) (Fin n)) i)) = _
  congr 1
  ext i j
  cases i <;> rfl

def lowerColumns (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x : Row (n + 1)) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin n) ℝ :=
  Sum.elim (rightBlock E t x v) (fun i j => birth E t (y i) (v j))

theorem fixedColumnDet_upper (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x z : Row (n + 1)) :
    fixedColumnDet (lowerColumns E n t y v x) (fun j => upperColumn E t y x (z j)) =
      twoKernel E n t y v x z := by
  rw [fixedColumnDet_apply, twoKernel_eq_twoMatrix]
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

theorem finite_upper_sum (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x : Row (n + 1)) (a : Row (n + 2)) :
    (∑ z ∈ interlacingRows a, twoKernel E n t y v x z) =
      fixedColumnDet (lowerColumns E n t y v x)
        (fun i => ∑ k ∈ Finset.Ico (a i.castSucc) (a i.succ), upperColumn E t y x k) := by
  rw [MultilinearMap.map_sum_finset]
  apply Finset.sum_congr rfl
  intro z _
  exact (fixedColumnDet_upper E n t y v x z).symm

theorem fixedColumnDet_cumulative {m n : ℕ}
    (B : Matrix (Fin (m + 1) ⊕ Fin n) (Fin n) ℝ)
    (C : Fin (m + 1) → (Fin (m + 1) ⊕ Fin n) → ℝ) :
    fixedColumnDet B C = fixedColumnDet B
      (fun j => ∑ k : Fin (m + 1), if k ≤ j then C k else 0) := by
  let M : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℝ :=
    fun i j => Sum.elim (fun j => C j i) (B i) j
  let R : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (thresholdMatrix m) 0 0 1
  have hR : R.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, thresholdMatrix_det, Matrix.det_one, mul_one]
  have he : (fun i j => Sum.elim
      (fun j => (∑ k : Fin (m + 1), if k ≤ j then C k else 0) i) (B i) j) = M * R := by
    ext i j
    cases j with
    | inl j =>
      simp [M, R, Matrix.mul_apply, thresholdMatrix, Finset.sum_apply, mul_ite]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> rfl
    | inr j => simp [M, R, Matrix.mul_apply, Matrix.one_apply]
  rw [fixedColumnDet_apply, fixedColumnDet_apply, he, Matrix.det_mul, hR, mul_one]

theorem cumulative_differences {n : ℕ} {V : Type*} [AddCommGroup V]
    (G : Fin (n + 2) → V) (hG : G 0 = 0) (j : Fin (n + 1)) :
    (∑ k : Fin (n + 1), if k ≤ j then G k.succ - G k.castSucc else 0) = G j.succ := by
  induction j using Fin.induction with
  | zero =>
    have hz (k : Fin (n + 1)) : k ≤ 0 ↔ k = 0 :=
      ⟨fun h => le_antisymm h (Fin.zero_le k), fun h => h ▸ le_rfl⟩
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.castSucc_zero, hG, sub_zero]
  | succ j ih =>
    have hs (k : Fin (n + 1)) :
        (if k ≤ j.succ then G k.succ - G k.castSucc else 0) =
        (if k ≤ j.castSucc then G k.succ - G k.castSucc else 0) +
          (if k = j.succ then G k.succ - G k.castSucc else 0) := by
      by_cases hle : k ≤ j.castSucc
      · have hle' := hle.trans (Fin.castSucc_le_succ j)
        have hne : k ≠ j.succ := by
          intro h
          subst k
          exact (not_le_of_gt (show j.castSucc < j.succ from Nat.lt_succ_self j.val)) hle
        simp [hle, hle', hne]
      · by_cases heq : k = j.succ
        · simp [heq]
        · have hle' : ¬ k ≤ j.succ := by
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hle ⊢
            have hne : k.val ≠ j.val + 1 := fun h => heq (Fin.ext h)
            omega
          simp [hle, heq, hle']
    simp_rw [hs]
    rw [Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.succ_castSucc]
    abel

end DetStructures.TL.LowerMarginal
