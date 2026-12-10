module

public import InhomogeneousModels.HeightDualityBirthWindowLocal

/-! Exact deterministic clock projection from every legal finite-depth array
to the bounded first-column live/cemetery carrier. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

theorem observe_eq_of_values {K L D N M : ℕ} (hN : K+L  ≤  N) (hM : K+L  ≤  M)
    (z : Array N) (y : Array M)
    (h : ∀ (i : Fin K) (r : ℕ), r ≤ L → finiteValue z i.val r = finiteValue y i.val r) :
    observe (D:=D) hN z = observe (D:=D) hM y := by
  cases hz : observe (D:=D) hN z with
  | some w =>
    symm
    apply (observe_eq_some_iff hM y w).2
    intro i r hr
    exact (h i r hr).symm.trans ((observe_eq_some_iff hN z w).1 hz i r hr)
  | none =>
    cases hy : observe (D:=D) hM y with
    | none => rfl
    | some w =>
      have he := (observe_eq_some_iff hN z w).2 (fun i r hr =>
        (h i r hr).trans ((observe_eq_some_iff hM y w).1 hy i r hr))
      rw [hz] at he
      cases he

theorem observe_truncate_eq_observeStable {K L D N : ℕ} (hN : K+L ≤ N) (x : StableArray) :
    observe (D:=D) hN (x.val.truncate N) = observeStable (K:=K) (L:=L) (D:=D) x := by
  apply observe_eq_of_values
  intro i r hr
  rw [finiteValue_truncate _ _ _ _ (by have := i.isLt; omega),
    finiteValue_truncate _ _ _ _ (by have := i.isLt; omega)]

theorem finiteAvailable_of_observe {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (w : Window K L D) (hw : observe hN z = some w) (i : Fin K) (r : ℕ) (hr : r ≤ L) :
    finiteAvailable z (clockSlot N i.val r (by have := i.isLt; omega)) ↔
      (w.cols i).Available r := by
  have hv := (observe_eq_some_iff hN z w).1 hw
  simp only [finiteAvailable,clockSlot,Nat.add_sub_cancel_left,FiniteColumn.Available]
  rw [hv i r hr,hv i (r-1) (by omega)]

/-- Every relevant source clock has exactly the canonical window outcome,
independently of the unobserved depth and all columns to its right. -/
theorem observe_birthArray_relevant {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (w : Window K L D) (hw : observe hN z = some w) (i : Fin K) (r : ℕ) (hr : r ≤ L) :
    observe hN (birthArray z (clockSlot N i.val r (by have := i.isLt; omega))) = w.ring i r := by
  rw [Window.ring,← observe_truncate_eq_observeStable hN]
  apply observe_eq_of_values
  intro k s hs
  rw [finite_birthArray_value _ _ _ _ (by have := k.isLt; omega),
    finiteValue_truncate _ _ _ _ (by have := k.isLt; omega)]
  change _ = (column (HeightDuality.ring w.extend i.val r) k.val).value s
  rw [column_ring_value,Window.column_extend_of_lt w i.isLt,Window.column_extend_of_lt w k.isLt]
  have hv := (observe_eq_some_iff hN z w).1 hw
  simp only [clockSlot,Nat.add_sub_cancel_left]
  rw [hv k s hs,hv k r hr,hv i r hr]
  congr 1
  exact if_congr (and_congr_left (fun _ => finiteAvailable_of_observe hN z w hw i r hr)) rfl rfl

/-- All remaining physical clocks leave the window observation unchanged. -/
theorem observe_birthArray_irrelevant {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (q : Slot N) (hq : K ≤ q.2.val ∨ L  <  q.1.val-q.2.val) :
    observe (D:=D) hN (birthArray z q) = observe (D:=D) hN z := by
  apply observe_eq_of_values
  intro i r hr
  rw [finite_birthArray_value _ _ _ _ (by have := i.isLt; omega)]
  have hn : ¬(finiteAvailable z q ∧ q.2.val ≤ i.val ∧ r=q.1.val-q.2.val ∧
      finiteValue z i.val (q.1.val-q.2.val)=finiteValue z q.2.val (q.1.val-q.2.val)) := by
    have := i.isLt
    omega
  rw [ite_eq_right hn,Nat.add_zero]

/-- Overflow is a genuine absorbing observation, at the clock level. -/
theorem observe_birthArray_cemetery {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (hz : observe (D:=D) hN z = none) (q : Slot N) :
    observe (D:=D) hN (birthArray z q) = none :=
  observe_none_of_le hN (birthArray_le z q) hz

end InhomogeneousModels.HeightDualityBirthWindow
