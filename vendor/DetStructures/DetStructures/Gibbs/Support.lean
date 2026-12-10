module

public import DetStructures.Gibbs.Density
public import DetStructures.Gibbs.Stack

/-! The descending tower density is supported on genuine interlacing arrays. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures

theorem towerDensity_ne_zero_top (E : Environment) (n : ℕ) (w : W n → ℝ)
    (q : ChamberTower n) (hq : towerDensity E n w q ≠ 0) :
    w (towerTop n q) ≠ 0 := by
  cases n with
  | zero => exact hq
  | succ n => exact (mul_ne_zero_iff.mp hq).1

theorem doobLink_interlaces_of_ne_zero (E : Environment) {n : ℕ}
    (x : Row (n + 1)) (y : Row n) (hxy : doobLink E x y ≠ 0) : Interlaces y x := by
  by_contra h
  exact hxy (by simp [doobLink, link, h])

theorem lastRow_towerState (n : ℕ) (q : ChamberTower n) :
    lastRow (towerState n q) = (towerTop n q).val := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    change top (towerState (n + 1) q) = _
    exact towerState_top n q

theorem towerDensity_support_admissible (E : Environment) (n : ℕ) (w : W n → ℝ)
    (q : ChamberTower n) (hq : towerDensity E n w q ≠ 0) :
    Admissible (towerState n q) := by
  induction n with
  | zero => exact packed_admissible 0
  | succ n ih =>
    have hq' : towerDensity E n (fun y => doobLink E q.2.val y.val) q.1 ≠ 0 :=
      (mul_ne_zero_iff.mp hq).2
    have ha := ih _ q.1 hq'
    have hl := towerDensity_ne_zero_top E n (fun y => doobLink E q.2.val y.val) q.1 hq'
    have hinter := doobLink_interlaces_of_ne_zero E q.2.val (towerTop n q.1).val hl
    change Admissible (stack (towerState n q.1) q.2.val)
    apply stack_admissible (towerState n q.1) q.2.val ha q.2.property
    rw [lastRow_towerState]
    exact hinter

end DetStructures
