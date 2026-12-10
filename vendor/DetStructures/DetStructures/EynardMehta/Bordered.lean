module
public import DetStructures.EynardMehta.GenericCauchyBinet

/-! The genuine finite virtual-row Cauchy--Binet step: the last row is the
virtual particle, while the first n rows are actual lower particles. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

/-- Append the virtual row after the actual rows. -/
def borderRow {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R) (v : Fin (n+1) → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R := Fin.lastCases v (fun i => A i)

omit [CommRing R] in
@[simp] theorem borderRow_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (v : Fin (n+1) → R) (i : Fin n) (j : Fin (n+1)) :
    borderRow A v i.castSucc j = A i j := by simp [borderRow]

omit [CommRing R] in
@[simp] theorem borderRow_last {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (v : Fin (n+1) → R) (j : Fin (n+1)) :
    borderRow A v (Fin.last n) j = v j := by simp [borderRow]

/-- Explicit cofactor expansion at the virtual row, with every sign retained. -/
theorem det_borderRow {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (v : Fin (n+1) → R) :
    (borderRow A v).det = ∑ j : Fin (n+1),
      (-1 : R) ^ (n + j.val) * v j * (A.submatrix id j.succAbove).det := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.val_last, borderRow_last]
  have hs : (borderRow A v).submatrix (Fin.last n).succAbove j.succAbove =
      A.submatrix id j.succAbove := by
    ext i k
    simp [Fin.succAbove_last]
  rw [hs]

/-- Finite Cauchy--Binet with one actual virtual row. No positivity,
normalization, or correlation identity is a premise. -/
theorem bordered_cauchyBinet {n M : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (C : Matrix (Fin M) (Fin (n+1)) R) (v : Fin (n+1) → R) :
    (∑ x : KM.FiniteCauchyBinet.Increasing n M,
      (A.submatrix id x.val).det * (borderRow (C.submatrix x.val id) v).det) =
      (borderRow (A * C) v).det := by
  simp_rw [det_borderRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hcb := FiniteCauchyBinet.determinant_comp A (C.submatrix id j.succAbove)
  change (A * C.submatrix id j.succAbove).det =
    ∑ x : KM.FiniteCauchyBinet.Increasing n M,
      (A.submatrix id x.val).det * ((C.submatrix id j.succAbove).submatrix x.val id).det at hcb
  have hm : (A * C).submatrix id j.succAbove = A * C.submatrix id j.succAbove := by
    ext i k
    simp [Matrix.mul_apply]
  rw [hm, hcb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : (C.submatrix x.val id).submatrix id j.succAbove =
      (C.submatrix id j.succAbove).submatrix x.val id := by
    ext i k
    rfl
  rw [he]
  ring

end DetStructures.EynardMehta
