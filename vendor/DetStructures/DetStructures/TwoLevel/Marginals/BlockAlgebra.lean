module
public import DetStructures.Intertwining.CDF
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Finite determinant algebra for the first two-level marginal identity. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

theorem det_fromBlocks_shear {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (H : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B (H * A) (H * B + D)).det = A.det * D.det := by
  have he : Matrix.fromBlocks A B (H * A) (H * B + D) =
      Matrix.fromBlocks (1 : Matrix m m ℝ) 0 H 1 * Matrix.fromBlocks A B 0 D := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
  simp

def adjacentDifference (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ := fun i k =>
  delta i.castSucc k - delta i.succ k

theorem adjacentDifference_mul {n : ℕ} {κ : Type*} (A : Matrix (Fin (n + 1)) κ ℝ)
    (i : Fin n) (j : κ) :
    (adjacentDifference n * A) i j = A i.castSucc j - A i.succ j := by
  simp [Matrix.mul_apply, adjacentDifference, sub_mul, Finset.sum_sub_distrib, delta]

def upperBlock (E : Environment) (t : ℝ) {n : ℕ} (x z : Row (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => birth E t (x i) (z j)

def rightBlock (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (v : Row n) :
    Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j =>
  (E.rate (v j))⁻¹ * (cumulative E t (x i) (v j) - if i.val ≤ j.val then 1 else 0)

def lowerRowBlock (E : Environment) (t : ℝ) {n : ℕ} (z : Row (n + 1)) (v : Row n)
    (k : ℕ) : (Fin (n + 1) ⊕ Fin n) → ℝ :=
  Sum.elim (fun j => -E.rate k * (birth E t (k + 1) (z j) - birth E t k (z j)))
    (fun j => birth E t k (v j))

def integratedRight (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (v : Row n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (E.rate (v j))⁻¹ * (cumulative E t (x i.castSucc) (v j) - cumulative E t (x i.succ) (v j))

theorem indicator_adjacent (n : ℕ) (i j : Fin n) :
    ((if i.castSucc.val ≤ j.val then (1 : ℝ) else 0) -
      (if i.succ.val ≤ j.val then 1 else 0)) = if i = j then 1 else 0 := by
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hij : i = j
  · subst j
    simp
  · by_cases hlt : i.val < j.val
    · have hle : i.val ≤ j.val := by omega
      have hs : i.val + 1 ≤ j.val := by omega
      simp [hij, hle, hs]
    · have hgt : j.val < i.val := by omega
      have hle : ¬ i.val ≤ j.val := by omega
      have hs : ¬ i.val + 1 ≤ j.val := by omega
      simp [hij, hle, hs]

theorem integratedRight_eq (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (v : Row n) :
    integratedRight E t x v = adjacentDifference n * rightBlock E t x v +
      Matrix.diagonal (fun j => (E.rate (v j))⁻¹) := by
  ext i j
  rw [Matrix.add_apply, adjacentDifference_mul]
  simp only [integratedRight, rightBlock, Matrix.diagonal_apply]
  have hi := indicator_adjacent n i j
  have hi' := congrArg (fun a : ℝ => (E.rate (v j))⁻¹ * a) hi
  by_cases hij : i = j
  · subst j
    simp at hi ⊢
    ring
  · simp only [hij, ite_false] at hi ⊢
    simp only [hij, ite_false, mul_zero] at hi'
    nlinarith [hi']

end DetStructures.TL
