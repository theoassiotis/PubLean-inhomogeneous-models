module
public import DetStructures.TwoLevel.Dynamics.Boundary
public import DetStructures.TwoLevel.Zero
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite reindexings for the zero-time two-level determinant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DetStructures.InitialDeterminant

/-- Put the last upper index last, simultaneously in rows and columns. -/
def upperPeel (n : ℕ) : ((Fin n ⊕ Fin n) ⊕ Unit) ≃ (Fin (n+1) ⊕ Fin n) where
  toFun := fun s => match s with
    | .inl (.inl i) => .inl i.castSucc
    | .inl (.inr i) => .inr i
    | .inr _ => .inl (Fin.last n)
  invFun := fun s => match s with
    | .inl i => Fin.lastCases (.inr ()) (fun j => .inl (.inl j)) i
    | .inr i => .inl (.inr i)
  left_inv := by
    intro s
    rcases s with (i | i) | u
    · simp
    · rfl
    · cases u; simp
  right_inv := by
    intro s
    rcases s with i | i
    · induction i using Fin.lastCases <;> simp
    · rfl

@[simp] theorem upperPeel_upper (n : ℕ) (i : Fin n) :
    upperPeel n (.inl (.inl i)) = .inl i.castSucc := rfl
@[simp] theorem upperPeel_lower (n : ℕ) (i : Fin n) :
    upperPeel n (.inl (.inr i)) = .inr i := rfl
@[simp] theorem upperPeel_last (n : ℕ) :
    upperPeel n (.inr ()) = .inl (Fin.last n) := rfl

/-- After the upper deletion, put the last lower index last. -/
def lowerPeel (n : ℕ) : ((Fin (n+1) ⊕ Fin n) ⊕ Unit) ≃
    (Fin (n+1) ⊕ Fin (n+1)) where
  toFun := fun s => match s with
    | .inl (.inl i) => .inl i
    | .inl (.inr i) => .inr i.castSucc
    | .inr _ => .inr (Fin.last n)
  invFun := fun s => match s with
    | .inl i => .inl (.inl i)
    | .inr i => Fin.lastCases (.inr ()) (fun j => .inl (.inr j)) i
  left_inv := by
    intro s
    rcases s with (i | i) | u
    · rfl
    · simp
    · cases u; simp
  right_inv := by
    intro s
    rcases s with i | i
    · rfl
    · induction i using Fin.lastCases <;> simp

@[simp] theorem lowerPeel_upper (n : ℕ) (i : Fin (n+1)) :
    lowerPeel n (.inl (.inl i)) = .inl i := rfl
@[simp] theorem lowerPeel_lower (n : ℕ) (i : Fin n) :
    lowerPeel n (.inl (.inr i)) = .inr i.castSucc := rfl
@[simp] theorem lowerPeel_last (n : ℕ) :
    lowerPeel n (.inr ()) = .inr (Fin.last n) := rfl

/-- Deleting a unit diagonal row has positive sign under simultaneous reindexing. -/
theorem det_peel_row {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : β ⊕ Unit ≃ α) (M : Matrix α α ℝ)
    (hz : ∀ j, M (e (.inr ())) (e (.inl j)) = 0)
    (h1 : M (e (.inr ())) (e (.inr ())) = 1) :
    M.det = (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))).det := by
  rw [← Matrix.det_submatrix_equiv_self e M]
  have hm : M.submatrix e e = Matrix.fromBlocks
      (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i)))
      (fun i u => M (e (.inl i)) (e (.inr u)))
      (0 : Matrix Unit β ℝ) (1 : Matrix Unit Unit ℝ) := by
    ext i j
    rcases i with i | u <;> rcases j with j | v
    · rfl
    · rfl
    · cases u; exact hz j
    · cases u; cases v; simpa using h1
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- The column version of the same positive-sign deletion. -/
theorem det_peel_column {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : β ⊕ Unit ≃ α) (M : Matrix α α ℝ)
    (hz : ∀ i, M (e (.inl i)) (e (.inr ())) = 0)
    (h1 : M (e (.inr ())) (e (.inr ())) = 1) :
    M.det = (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))).det := by
  simpa [← Matrix.transpose_submatrix] using det_peel_row e M.transpose hz h1

/-- Remove the largest upper and lower coordinates, preserving interlacing. -/
def shorten {n : ℕ} (q : TwoLevel (n+1)) : TwoLevel n :=
  ⟨(⟨fun i => lowerRow q i.castSucc,
      q.val.1.property.comp (fun _ _ h => h)⟩,
    ⟨fun i => upperRow q i.castSucc,
      q.val.2.property.comp (fun _ _ h => h)⟩), by
    intro i
    exact q.property i.castSucc⟩

@[simp] theorem shorten_lower {n : ℕ} (q : TwoLevel (n+1)) (i : Fin n) :
    lowerRow (shorten q) i = lowerRow q i.castSucc := rfl
@[simp] theorem shorten_upper {n : ℕ} (q : TwoLevel (n+1)) (i : Fin (n+1)) :
    upperRow (shorten q) i = upperRow q i.castSucc := rfl

end DetStructures.InitialDeterminant
