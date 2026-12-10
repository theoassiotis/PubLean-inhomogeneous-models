module

public import DetStructures.Gibbs.Tower

/-! The descending tower density is exactly the finite product of Doob links. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem doobLink_empty (E : Environment) (x : W 1) :
    doobLink E x.val emptyChamber.val = 1 := by
  have h := doobLink_tsum E x
  rw [tsum_eq_single emptyChamber
    (fun y hy => False.elim (hy (Subsingleton.elim _ _)))] at h
  exact h

theorem row_stack_of_lt {n : ℕ} (a : State n) (x : Row (n + 1)) {r : ℕ} (hr : r < n) :
    row (stack a x) r = row a r := by
  funext i
  have hi : i.val < n := lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hr)
  simp [row, entry, stack, hr, hi, hr.trans n.lt_succ_self, hi.trans n.lt_succ_self]

theorem towerState_top (n : ℕ) (q : ChamberTower (n + 1)) :
    top (towerState (n + 1) q) = (towerTop (n + 1) q).val := by
  exact top_stack _ _

theorem towerDensity_product (E : Environment) (n : ℕ) (w : W (n + 1) → ℝ)
    (q : ChamberTower (n + 1)) :
    towerDensity E (n + 1) w q = w (towerTop (n + 1) q) *
      ∏ k ∈ Finset.range n, doobLink E (row (towerState (n + 1) q) (k + 1))
        (row (towerState (n + 1) q) k) := by
  induction n with
  | zero => simp [towerDensity, towerTop, doobLink_empty]
  | succ n ih =>
    rcases q with ⟨lower, x⟩
    change w x * towerDensity E (n + 1) (fun y => doobLink E x.val y.val) lower = _
    rw [ih, Finset.prod_range_succ]
    have hprod : (∏ k ∈ Finset.range n,
        doobLink E (row (towerState (n + 2) (lower, x)) (k + 1))
          (row (towerState (n + 2) (lower, x)) k)) =
        ∏ k ∈ Finset.range n, doobLink E (row (towerState (n + 1) lower) (k + 1))
          (row (towerState (n + 1) lower) k) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [towerState]
      rw [row_stack_of_lt _ _ (show k + 1 < n + 1 by omega),
        row_stack_of_lt _ _ (show k < n + 1 by omega)]
    rw [hprod]
    change w x * (doobLink E x.val (towerTop (n + 1) lower).val * _) =
      w x * (_ * doobLink E (top (stack (towerState (n + 1) lower) x.val))
        (row (stack (towerState (n + 1) lower) x.val) n))
    rw [top_stack, row_stack_of_lt _ _ n.lt_succ_self]
    change w x * (doobLink E x.val (towerTop (n + 1) lower).val * _) =
      w x * (_ * doobLink E x.val (top (towerState (n + 1) lower)))
    rw [towerState_top]
    ring

end DetStructures
