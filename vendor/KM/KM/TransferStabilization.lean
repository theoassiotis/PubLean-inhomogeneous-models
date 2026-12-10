module

public import KM.FiniteTransferPropagation

/-! Finite endpoint propagation is a literal finite interval path sum.
Every Same/Up step moves weakly upward in the site coordinate, so enlarging
the spatial box beyond both endpoints leaves the transfer product unchanged. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.FiniteTransferPropagation
open FiniteAlternatingEnsemble

/-- Untruncated one-step coefficients with the actual signed Up convention. -/
def natStep (R : Rates) (l a b : ℕ) : ℝ :=
  if (l + 1) % 2 = 1 then weight R a * if a ≤ b then 1 else 0
  else -dualWeight R a * if a < b then 1 else 0

theorem step_eq_natStep (R : Rates) (B l : ℕ) (a b : Fin B) :
    step R B l a b = natStep R l a.val b.val := by
  by_cases hp : (l + 1) % 2 = 1 <;> simp [step, natStep, hp, sameReal, upReal]

theorem natStep_zero_below (R : Rates) (l a b : ℕ) (h : b < a) :
    natStep R l a b = 0 := by
  simp [natStep, show ¬ a ≤ b by omega, show ¬ a < b by omega]

/-- Literal finite Icc path sum; this contains no spatial truncation parameter. -/
def intervalProduct (τ : ℕ → ℕ → ℕ → ℝ) (l : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ z ∈ Finset.Icc a b, τ l a z * intervalProduct τ (l + 1) m z b

theorem intervalProduct_zero_below (τ : ℕ → ℕ → ℕ → ℝ)
    (l m a b : ℕ) (h : b < a) : intervalProduct τ l m a b = 0 := by
  cases m with
  | zero => simp [intervalProduct, show a ≠ b by omega]
  | succ m => simp [intervalProduct, Finset.Icc_eq_empty_of_lt h]

/-- Convert a finite matrix row sum to its supported natural-number interval. -/
theorem sum_fin_eq_sum_Icc (B a b : ℕ) (hb : b < B) (g : ℕ → ℝ)
    (hz : ∀ z, z < B → (z < a ∨ b < z) → g z = 0) :
    (∑ z : Fin B, g z.val) = ∑ z ∈ Finset.Icc a b, g z := by
  calc
    _ = ∑ z ∈ (Finset.univ.filter (fun z : Fin B => a ≤ z.val ∧ z.val ≤ b)), g z.val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs with h
      · rfl
      · exact hz z.val z.isLt (by omega)
    _ = _ := by
      apply Finset.sum_bij (fun z _ => z.val)
      · intro z hz
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hz).2
      · intro z hz w hw hzw
        exact Fin.ext hzw
      · intro z hz
        refine ⟨⟨z, by have := (Finset.mem_Icc.mp hz).2; omega⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hz⟩
      · intro z _
        rfl

/-- Actual finite matrix multiplication equals the finite supported path sum. -/
theorem matrixProduct_eq_intervalProduct (τ : ℕ → ℕ → ℕ → ℝ)
    (hτ : ∀ l a b, b < a → τ l a b = 0)
    (B l m : ℕ) (a b : Fin B) :
    matrixProduct (fun (l : ℕ) (a b : Fin B) => τ l a.val b.val) l m a b =
      intervalProduct τ l m a.val b.val := by
  induction m generalizing l a with
  | zero => simp [matrixProduct, intervalProduct, Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    rw [matrixProduct, Matrix.mul_apply]
    simp_rw [ih]
    change (∑ z : Fin B, τ l a.val z.val * intervalProduct τ (l + 1) m z.val b.val) = _
    apply sum_fin_eq_sum_Icc B a.val b.val b.isLt
      (fun z => τ l a.val z * intervalProduct τ (l + 1) m z b.val)
    intro z hz h
    rcases h with h | h
    · rw [hτ l a.val z h, zero_mul]
    · rw [intervalProduct_zero_below τ (l + 1) m z b.val h, mul_zero]

/-- The actual alternating transfer path sum with no box parameter. -/
def natProduct (R : Rates) (l m a b : ℕ) : ℝ := intervalProduct (natStep R) l m a b

theorem finiteproduct_eq_natProduct (R : Rates) (B l m : ℕ) (a b : Fin B) :
    product R B l m a b = natProduct R l m a.val b.val := by
  have hs : step R B = fun (l : ℕ) (a b : Fin B) => natStep R l a.val b.val := by
    funext l a b
    exact step_eq_natStep R B l a b
  unfold product natProduct
  rw [hs]
  exact matrixProduct_eq_intervalProduct (natStep R) (natStep_zero_below R) B l m a b

/-- Fixed endpoints stabilize as soon as both belong to the spatial box. -/
theorem product_stable (R : Rates) (B C l m : ℕ) (a b : Fin B) (c d : Fin C)
    (ha : a.val = c.val) (hb : b.val = d.val) :
    product R B l m a b = product R C l m c d := by
  rw [finiteproduct_eq_natProduct, finiteproduct_eq_natProduct, ha, hb]


@[simp] theorem natProduct_zero (R : Rates) (l a b : ℕ) :
    natProduct R l 0 a b = if a = b then 1 else 0 := rfl

theorem natProduct_succ (R : Rates) (l m a b : ℕ) :
    natProduct R l (m + 1) a b =
      ∑ z ∈ Finset.Icc a b, natStep R l a z * natProduct R (l + 1) m z b := rfl

theorem natProduct_zero_below (R : Rates) (l m a b : ℕ) (h : b < a) :
    natProduct R l m a b = 0 := intervalProduct_zero_below _ _ _ _ _ h

theorem natProduct_ne_zero_imp_le (R : Rates) (l m a b : ℕ)
    (h : natProduct R l m a b ≠ 0) : a ≤ b := by
  by_contra hn
  exact h (natProduct_zero_below R l m a b (by omega))

/-- Equality with any finite box containing the given endpoints. -/
theorem natProduct_eq_finiteproduct (R : Rates) (B l m a b : ℕ)
    (ha : a < B) (hb : b < B) :
    natProduct R l m a b = product R B l m ⟨a, ha⟩ ⟨b, hb⟩ :=
  (finiteproduct_eq_natProduct R B l m ⟨a, ha⟩ ⟨b, hb⟩).symm

end KM.FiniteTransferPropagation
