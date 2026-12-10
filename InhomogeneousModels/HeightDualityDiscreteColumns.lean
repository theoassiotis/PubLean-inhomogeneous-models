module

public import InhomogeneousModels.HeightDualityDiscreteMarginal
public import InhomogeneousModels.HeightDualityDiscretePhysical

/-! The exact first-column transition marginal grouped by columns
rather than the original order of clock updates. -/
@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

private theorem rowAtom_old_eq_of_columnsAgree (a : Rates) (step : DiscreteStep)
    {N k : ℕ} {x y : RawArray (N+1)} (h : ColumnsAgree k x y)
    (lower : RawArray N) (i : Fin (N+1)) (hi : i.val < k) (v : ℕ) :
    step.rowAtom a x lower i v = step.rowAtom a y lower i v := by
  have hcap : lowerRight x (⟨Fin.last N,i⟩ : Slot (N+1)) =
      lowerRight y (⟨Fin.last N,i⟩ : Slot (N+1)) := by
    unfold lowerRight
    split_ifs with hhi
    · congr 1
      exact h _ _ hi
    · rfl
  cases step <;> simp only [DiscreteStep.rowAtom,h (Fin.last N) i hi,hcap]

theorem selectedColumnMass_congr (b : ℕ → Rates) (step : DiscreteStep) {N k : ℕ}
    {x y x' y' : RawArray N} (hx : ColumnsAgree k x x') (hy : ColumnsAgree k y y') :
    selectedColumnMass b step k N x y = selectedColumnMass b step k N x' y' := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hx' : ColumnsAgree k (rawArrayPrefix x) (rawArrayPrefix x') :=
      fun n i hi => hx n.castSucc i hi
    have hy' : ColumnsAgree k (rawArrayPrefix y) (rawArrayPrefix y') :=
      fun n i hi => hy n.castSucc i hi
    rw [selectedColumnMass,selectedColumnMass,ih hx' hy']
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hy (Fin.last N) i hi', rowAtom_old_eq_of_columnsAgree (b N) step hx _ i hi',
      rowAtom_eq_of_columnsAgree (b N) step x' hy' i hi']

/-- Literal one-site atom with the correct level rate and update order. -/
def physicalSlotWeight (b : ℕ → Rates) (step : DiscreteStep) {N : ℕ}
    (x y : RawArray N) (q : Slot N) : ℝ :=
  match step with
  | .bernoulli α => bernoulliSlotMass (b q.1.val) α x y q
  | .geometric β => geometricSlotMass (b q.1.val) β x y q

private theorem physicalSlotWeight_prefix (b : ℕ → Rates) (step : DiscreteStep) {N : ℕ}
    (x y : RawArray (N+1)) (q : Slot N) :
    physicalSlotWeight b step (rawArrayPrefix x) (rawArrayPrefix y) q =
      physicalSlotWeight b step x y ⟨q.1.castSucc,q.2⟩ := by
  cases step with
  | bernoulli α =>
    simp only [physicalSlotWeight,Fin.val_castSucc,bernoulliSlotMass_eq_clipped]
    rw [lowerLeftFloor_rawPrefix,lowerRight_rawPrefix]
    rfl
  | geometric β =>
    simp only [physicalSlotWeight,Fin.val_castSucc,geometricSlotMass_eq_clipped]
    rw [lowerLeftFloor_rawPrefix,lowerRight_rawPrefix]
    rfl

/-- The integrated column-prefix mass equals the selected literal slot
product. Unobserved slots each integrated to one in bottom-to-top order. -/
theorem selectedColumnMass_eq_slotProduct (b : ℕ → Rates) (step : DiscreteStep)
    (k N : ℕ) (x y : RawArray N) :
    selectedColumnMass b step k N x y =
      ∏ q : Slot N, if q.2.val < k then physicalSlotWeight b step x y q else 1 := by
  rw [Fintype.prod_sigma]
  induction N with
  | zero => simp only [selectedColumnMass,Finset.univ_eq_empty,Finset.prod_empty]
  | succ N ih =>
    rw [selectedColumnMass, Fin.prod_univ_castSucc]
    have hi := ih (rawArrayPrefix x) (rawArrayPrefix y)
    rw [hi]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro n _
      apply Finset.prod_congr rfl
      intro i _
      rw [physicalSlotWeight_prefix b step x y ⟨n,i⟩]
    · rw [← Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      exact step.rowAtom_eq_last_slotMass (b N) x y i

/-- A selected triangular slot appears at exactly one shifted column level. -/
def selectedSlotEquiv (k N : ℕ) :
    {q : Slot N // q.2.val < k} ≃ Σ i : Fin k, Fin (N-i.val) where
  toFun q := ⟨⟨q.val.2.val,q.property⟩,⟨q.val.1.val-q.val.2.val,by
    have h₁ := q.val.1.isLt
    have h₂ := q.val.2.isLt
    change q.val.2.val < q.val.1.val+1 at h₂
    change q.val.1.val-q.val.2.val < N-q.val.2.val
    omega⟩⟩
  invFun q := ⟨physicalSlot q.1.val q.2.val (by
    have h₁ := q.2.isLt
    omega),q.1.isLt⟩
  left_inv q := by
    apply Subtype.ext
    apply Sigma.ext
    · apply Fin.ext
      change q.val.2.val + (q.val.1.val - q.val.2.val) = q.val.1.val
      have h := q.val.2.isLt
      omega
    · apply (Fin.heq_ext_iff (by
        change q.val.2.val + (q.val.1.val - q.val.2.val) + 1 = q.val.1.val + 1
        have h := q.val.2.isLt
        omega)).2
      rfl
  right_inv q := by
    rcases q with ⟨i,r⟩
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply (Fin.heq_ext_iff rfl).2
      change i.val + r.val - i.val = r.val
      omega

/-- The selected-slot product reordered by its physical column, with
the complete legal range at the given finite depth in each column. -/
theorem selectedColumnMass_eq_prod_columns (b : ℕ → Rates) (step : DiscreteStep)
    (k N : ℕ) (x y : RawArray N) :
    selectedColumnMass b step k N x y =
      ∏ i : Fin k, ∏ r : Fin (N-i.val), physicalSlotWeight b step x y
        (physicalSlot i.val r.val (by have := r.isLt; omega)) := by
  rw [selectedColumnMass_eq_slotProduct, ← Finset.prod_filter]
  have hset (q : Slot N) : q ∈ (Finset.univ : Finset (Slot N)).filter (fun q => q.2.val < k) ↔
      q.2.val < k := by simp
  rw [Finset.prod_subtype _ hset]
  calc
    _ = ∏ q : Σ i : Fin k, Fin (N-i.val),
          physicalSlotWeight b step x y ((selectedSlotEquiv k N).symm q).val :=
      ((selectedSlotEquiv k N).symm.prod_comp (fun q => physicalSlotWeight b step x y q.val)).symm
    _ = _ := by rw [Fintype.prod_sigma]; rfl

end InhomogeneousModels.HeightDuality
