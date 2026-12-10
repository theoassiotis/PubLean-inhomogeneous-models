module

public import DetStructures.Harmonic
public import DetStructures.Uniformization.Lumping
public import DetStructures.Projection

/-! Descending chamber towers and their honest counting densities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

def ChamberTower : ℕ → Type
  | 0 => PUnit
  | n + 1 => ChamberTower n × W (n + 1)

def emptyChamber : W 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩

def towerTop : (n : ℕ) → ChamberTower n → W n
  | 0 => fun _ => emptyChamber
  | _ + 1 => fun q => q.2

def towerDensity (E : Environment) :
    (n : ℕ) → (W n → ℝ) → ChamberTower n → ℝ
  | 0 => fun w _ => w emptyChamber
  | n + 1 => fun w q => w q.2 * towerDensity E n (fun y => doobLink E q.2.val y.val) q.1

theorem countingProbability_joint {ι α : Type*} {w : ι → ℝ} {K : ι → α → ℝ}
    (hw : CountingProbability w) (hK : ∀ i, CountingProbability (K i)) :
    CountingProbability (fun p : α × ι => w p.2 * K p.2 p.1) := by
  have hrow (i : ι) : Summable (fun a => w i * K i a) := (hK i).2.1.mul_left (w i)
  have hsum (i : ι) : (∑' a, w i * K i a) = w i := by
    rw [tsum_mul_left, (hK i).2.2, mul_one]
  have hp : Summable (fun p : ι × α => w p.1 * K p.1 p.2) :=
    (summable_prod_of_nonneg (fun p : ι × α => mul_nonneg (hw.1 p.1) ((hK p.1).1 p.2))).2
      ⟨hrow, by simpa only [hsum] using hw.2.1⟩
  refine ⟨fun p => mul_nonneg (hw.1 p.2) ((hK p.2).1 p.1), hp.prod_symm, ?_⟩
  calc
    _ = ∑' a, ∑' i, w i * K i a :=
      Summable.tsum_prod (f := fun p : α × ι => w p.2 * K p.2 p.1) hp.prod_symm
    _ = ∑' i, ∑' a, w i * K i a :=
      Summable.tsum_comm (f := fun (i : ι) (a : α) => w i * K i a) hp
    _ = 1 := by simpa only [hsum] using hw.2.2

theorem towerDensity_countingProbability (E : Environment) (n : ℕ) {w : W n → ℝ}
    (hw : CountingProbability w) : CountingProbability (towerDensity E n w) := by
  induction n with
  | zero =>
    have hs : (∑' x : W 0, w x) = w emptyChamber :=
      tsum_eq_single emptyChamber (fun x hx => False.elim (hx (Subsingleton.elim _ _)))
    have hw1 : w emptyChamber = 1 := hs.symm.trans hw.2.2
    have hd : towerDensity E 0 w = delta (PUnit.unit : ChamberTower 0) := by
      funext q
      cases q
      simp [towerDensity, hw1, delta]
    rw [hd]
    exact delta_countingProbability _
  | succ n ih =>
    exact countingProbability_joint hw (fun x => ih ((linkFoundation E n x).2))

def stack {n : ℕ} (a : State n) (x : Row (n + 1)) : State (n + 1) := fun m i =>
  if hm : m.val < n then
    if hi : i.val < n then a ⟨m.val, hm⟩ ⟨i.val, hi⟩ else 0
  else x i

@[simp] theorem top_stack {n : ℕ} (a : State n) (x : Row (n + 1)) : top (stack a x) = x := by
  funext i
  simp [top, row, entry, stack, i.isLt]

@[simp] theorem project_stack {n : ℕ} (a : State n) (x : Row (n + 1)) :
    project n (stack a x) = a := by
  funext m i
  simp [project, entry, stack, m.isLt, i.isLt, Nat.lt_succ_of_lt m.isLt, Nat.lt_succ_of_lt i.isLt]

def towerState : (n : ℕ) → ChamberTower n → State n
  | 0 => fun _ => packed 0
  | n + 1 => fun q => stack (towerState n q.1) q.2.val

theorem towerState_injective (n : ℕ) : Function.Injective (towerState n) := by
  induction n with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ n ih =>
    intro a b hab
    apply Prod.ext
    · apply ih
      simpa only [towerState, project_stack] using congrArg (project n) hab
    · apply Subtype.ext
      simpa only [towerState, top_stack] using congrArg top hab

end DetStructures
