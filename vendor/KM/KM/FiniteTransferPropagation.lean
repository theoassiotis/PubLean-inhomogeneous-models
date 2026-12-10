module

public import KM.FiniteAlternatingEnsemble
public import DetStructures.EynardMehta.BlockTransfer

/-! Literal products of the alternating Same/Up transfer matrices and their
finite block resolvent. Physical transfer number l+1 leaves zero-based level l.
All finite products below have actual recursive bodies. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.FiniteTransferPropagation
open FiniteAlternatingEnsemble DetStructures.EynardMehta

/-- Transfer leaving zero-based level l. -/
def step (R : Rates) (B l : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  if (l + 1) % 2 = 1 then sameReal R B else upReal R B

/-- Ordered, generally noncommuting, products of consecutive matrices. -/
def matrixProduct {α : Type*} [Fintype α] [DecidableEq α]
    {𝕜 : Type*} [Semiring 𝕜] (τ : ℕ → Matrix α α 𝕜) (l : ℕ) :
    ℕ → Matrix α α 𝕜
  | 0 => 1
  | m + 1 => τ l * matrixProduct τ (l + 1) m

/-- The actual finite real transfer product. -/
def product (R : Rates) (B l m : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  matrixProduct (step R B) l m

/-- Entrywise absolute one-step matrix. -/
def positiveStep (R : Rates) (B l : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun a b => |step R B l a b|

/-- Positive majorant, retaining each actual intermediate finite sum. -/
def positiveProduct (R : Rates) (B l m : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  matrixProduct (positiveStep R B) l m

@[simp] theorem product_zero (R : Rates) (B l : ℕ) : product R B l 0 = 1 := rfl
@[simp] theorem product_succ (R : Rates) (B l m : ℕ) :
    product R B l (m + 1) = step R B l * product R B (l + 1) m := rfl
@[simp] theorem positiveProduct_zero (R : Rates) (B l : ℕ) : positiveProduct R B l 0 = 1 := rfl
@[simp] theorem positiveProduct_succ (R : Rates) (B l m : ℕ) :
    positiveProduct R B l (m + 1) = positiveStep R B l * positiveProduct R B (l + 1) m := rfl

theorem positiveStep_nonneg (R : Rates) (B l : ℕ) (a b : Fin B) :
    0 ≤ positiveStep R B l a b := abs_nonneg _

theorem positiveProduct_nonneg (R : Rates) (B l m : ℕ) (a b : Fin B) :
    0 ≤ positiveProduct R B l m a b := by
  induction m generalizing l a with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [positiveProduct_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (positiveStep_nonneg R B l a z) (ih (l + 1) z)

theorem abs_product_le_positiveProduct (R : Rates) (B l m : ℕ) (a b : Fin B) :
    |product R B l m a b| ≤ positiveProduct R B l m a b := by
  induction m generalizing l a with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [product_succ, positiveProduct_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      _ ≤ ∑ z : Fin B, |step R B l a z * product R B (l + 1) m z b| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih (l + 1) z) (abs_nonneg _)

/-- The same ordered product can be extended at its right endpoint. -/
theorem matrixProduct_succ_right {α : Type*} [Fintype α] [DecidableEq α]
    {𝕜 : Type*} [Semiring 𝕜] (τ : ℕ → Matrix α α 𝕜) (l m : ℕ) :
    matrixProduct τ l (m + 1) = matrixProduct τ l m * τ (l + m) := by
  induction m generalizing l with
  | zero => simp [matrixProduct]
  | succ m ih =>
    change τ l * matrixProduct τ (l + 1) (m + 1) =
      (τ l * matrixProduct τ (l + 1) m) * τ (l + (m + 1))
    rw [ih, Matrix.mul_assoc]
    rw [show l + 1 + m = l + (m + 1) by omega]



end KM.FiniteTransferPropagation
