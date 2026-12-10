module

public import DetStructures.EynardMehta.Bordered
public import Mathlib.GroupTheory.Perm.Fin

/-! A bordered real block followed by dummy identity coordinates. Moving
the injected last row past `q` dummy rows gives exactly the sign `(-1)^q`.
All identities hold over an arbitrary commutative ring. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.BlockBorder
open DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

def columns (m q : ℕ) : (Fin (m + 1) ⊕ Fin q) ≃ Fin ((m + q) + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def realIndex (m q : ℕ) (i : Fin (m + 1)) : Fin ((m + q) + 1) :=
  ⟨i.val, by have := i.isLt; omega⟩

def dummyIndex (m q : ℕ) (i : Fin q) : Fin ((m + q) + 1) :=
  ⟨m + 1 + i.val, by have := i.isLt; omega⟩

@[simp] theorem columns_inl (m q : ℕ) (i : Fin (m + 1)) :
    columns m q (.inl i) = realIndex m q i := rfl

@[simp] theorem columns_inr (m q : ℕ) (i : Fin q) :
    columns m q (.inr i) = dummyIndex m q i := rfl

@[simp] theorem columns_symm_real (m q : ℕ) (i : Fin (m + 1)) :
    (columns m q).symm (realIndex m q i) = Sum.inl i :=
  (columns m q).symm_apply_apply (.inl i)

@[simp] theorem columns_symm_dummy (m q : ℕ) (i : Fin q) :
    (columns m q).symm (dummyIndex m q i) = Sum.inr i :=
  (columns m q).symm_apply_apply (.inr i)

def columnSplit {m q : ℕ} (f : Fin (m + 1) → R) (g : Fin q → R) :
    Fin ((m + q) + 1) → R := fun j => Sum.elim f g ((columns m q).symm j)

omit [CommRing R] in
@[simp] theorem columnSplit_real {m q : ℕ} (f : Fin (m + 1) → R) (g : Fin q → R)
    (j : Fin (m + 1)) : columnSplit f g (realIndex m q j) = f j := by
  rw [← columns_inl]
  simp [columnSplit]

omit [CommRing R] in
@[simp] theorem columnSplit_dummy {m q : ℕ} (f : Fin (m + 1) → R) (g : Fin q → R)
    (j : Fin q) : columnSplit f g (dummyIndex m q j) = g j := by
  rw [← columns_inr]
  simp [columnSplit]

/-- Rectangular block `[A,0;0,I_q]`, with `m` actual and `q` dummy rows. -/
def paddedRect {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R) (q : ℕ) :
    Matrix (Fin (m + q)) (Fin ((m + q) + 1)) R :=
  fun i => Fin.addCases (fun r => columnSplit (A r) 0)
    (fun d => columnSplit 0 ((1 : Matrix (Fin q) (Fin q) R) d)) i

def paddedVector {m : ℕ} (v : Fin (m + 1) → R) (q : ℕ) : Fin ((m + q) + 1) → R :=
  columnSplit v 0

@[simp] theorem paddedRect_real_real {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (i : Fin m) (j : Fin (m + 1)) :
    paddedRect A q (Fin.castAdd q i) (realIndex m q j) = A i j := by simp [paddedRect]

@[simp] theorem paddedRect_real_dummy {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (i : Fin m) (j : Fin q) :
    paddedRect A q (Fin.castAdd q i) (dummyIndex m q j) = 0 := by simp [paddedRect]

@[simp] theorem paddedRect_dummy_real {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (i : Fin q) (j : Fin (m + 1)) :
    paddedRect A q (Fin.natAdd m i) (realIndex m q j) = 0 := by simp [paddedRect]

@[simp] theorem paddedRect_dummy_dummy {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (i j : Fin q) :
    paddedRect A q (Fin.natAdd m i) (dummyIndex m q j) = if i = j then 1 else 0 := by
  simp [paddedRect, Matrix.one_apply]

@[simp] theorem paddedVector_real {m q : ℕ} (v : Fin (m + 1) → R) (j : Fin (m + 1)) :
    paddedVector v q (realIndex m q j) = v j := by simp [paddedVector]

@[simp] theorem paddedVector_dummy {m q : ℕ} (v : Fin (m + 1) → R) (j : Fin q) :
    paddedVector v q (dummyIndex m q j) = 0 := by simp [paddedVector]

def normal {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R) (v : Fin (m + 1) → R) (q : ℕ) :
    Matrix (Fin ((m + q) + 1)) (Fin ((m + q) + 1)) R :=
  Matrix.reindex (columns m q) (columns m q)
    (Matrix.fromBlocks (borderRow A v) 0 0 (1 : Matrix (Fin q) (Fin q) R))

@[simp] theorem normal_real_real {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (i j : Fin (m + 1)) :
    normal A v q (realIndex m q i) (realIndex m q j) = borderRow A v i j := by
  rw [← columns_inl, ← columns_inl]
  simp [normal, Matrix.reindex_apply]

@[simp] theorem normal_real_dummy {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) (j : Fin q) :
    normal A v q (realIndex m q i) (dummyIndex m q j) = 0 := by
  rw [← columns_inl, ← columns_inr]
  simp [normal, Matrix.reindex_apply]

@[simp] theorem normal_dummy_real {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (i : Fin q) (j : Fin (m + 1)) :
    normal A v q (dummyIndex m q i) (realIndex m q j) = 0 := by
  rw [← columns_inr, ← columns_inl]
  simp [normal, Matrix.reindex_apply]

@[simp] theorem normal_dummy_dummy {m q : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (i j : Fin q) :
    normal A v q (dummyIndex m q i) (dummyIndex m q j) = if i = j then 1 else 0 := by
  rw [← columns_inr, ← columns_inr]
  simp [normal, Matrix.reindex_apply, Matrix.one_apply]

theorem det_normal {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (q : ℕ) : (normal A v q).det = (borderRow A v).det := by
  rw [normal, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The row permutation that moves the final injection left across the
dummy rows when viewed in the opposite direction. -/
def moveInjection (m q : ℕ) : Equiv.Perm (Fin ((m + q) + 1)) :=
  Fin.cycleIcc ⟨m, by omega⟩ (Fin.last (m + q))

theorem moveInjection_real (m q : ℕ) (i : Fin m) :
    moveInjection m q ((Fin.castAdd q i).castSucc) = realIndex m q i.castSucc := by
  rw [moveInjection, Fin.cycleIcc_of_lt (by change i.val < m; exact i.isLt)]
  rfl

theorem moveInjection_dummy (m q : ℕ) (i : Fin q) :
    moveInjection m q ((Fin.natAdd m i).castSucc) = dummyIndex m q i := by
  rw [moveInjection, Fin.cycleIcc_of_ge_of_lt
    (by change m ≤ m + i.val; omega)
    (by change m + i.val < m + q; omega)]
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by change m + i.val < m + q; omega)]
  change m + i.val + 1 = m + 1 + i.val
  omega

theorem moveInjection_last (m q : ℕ) :
    moveInjection m q (Fin.last (m + q)) = realIndex m q (Fin.last m) := by
  rw [moveInjection, Fin.cycleIcc_of_last (by change m ≤ m + q; omega)]
  rfl

theorem sign_moveInjection (m q : ℕ) :
    (((Equiv.Perm.sign (moveInjection m q) : ℤ)) : R) = (-1 : R) ^ q := by
  rw [moveInjection, Fin.sign_cycleIcc_of_le (by change m ≤ m + q; omega)]
  simp

theorem borderRow_padded_eq {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (q : ℕ) :
    borderRow (paddedRect A q) (paddedVector v q) =
      (normal A v q).submatrix (moveInjection m q) id := by
  funext i j
  obtain ⟨c, rfl⟩ := (columns m q).surjective j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · rw [borderRow_last]
    simp only [Matrix.submatrix_apply, id_eq, moveInjection_last]
    cases c with
    | inl j => simp
    | inr j => simp
  · rw [borderRow_castSucc]
    refine Fin.addCases (fun r => ?_) (fun d => ?_) r
    · simp only [Matrix.submatrix_apply, id_eq, moveInjection_real]
      cases c with
      | inl j => simp
      | inr j => simp
    · simp only [Matrix.submatrix_apply, id_eq, moveInjection_dummy]
      cases c with
      | inl j => simp
      | inr j => simp

/-- Exact block-border sign for `m` actual rows, `q` dummy identity rows,
and the injected last row, versus `m+1` actual then `q` dummy columns. -/
theorem det_borderRow_padded {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (q : ℕ) :
    (borderRow (paddedRect A q) (paddedVector v q)).det =
      (-1 : R) ^ q * (borderRow A v).det := by
  rw [borderRow_padded_eq, Matrix.det_permute, sign_moveInjection, det_normal]

theorem det_borderRow_scale {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (c : R) :
    (borderRow A (fun j => c * v j)).det = c * (borderRow A v).det := by
  rw [det_borderRow, det_borderRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The source parity factor in the injected row cancels the row-moving sign. -/
theorem det_borderRow_padded_signed {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (q : ℕ) :
    (borderRow (paddedRect A q) (paddedVector (fun j => (-1 : R) ^ q * v j) q)).det =
      (borderRow A v).det := by
  rw [det_borderRow_padded, det_borderRow_scale, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

#print axioms det_borderRow_padded
#print axioms det_borderRow_padded_signed

end KM.BlockBorder
