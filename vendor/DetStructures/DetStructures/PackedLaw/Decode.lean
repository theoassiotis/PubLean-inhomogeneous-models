module

public import DetStructures.PackedLaw.Finite

/-! Recovering an infinite square array from a coherent depth trajectory. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace DetStructures

def decodeDepth (x : (N : ℕ) → State N) : InfiniteState := fun n i =>
  entry (x (max n i + 1)) n i

theorem measurable_decodeDepth : Measurable decodeDepth := by
  apply Measurable.of_eval
  intro n
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun a : State (max n i + 1) => entry a n i)).comp
    (measurable_pi_apply (max n i + 1))

theorem coherent_depth_project (x : (N : ℕ) → State N)
    (hx : ∀ N : ℕ, project N (x (N + 1)) = x N) {M N : ℕ} (hMN : M ≤ N) :
    project M (x N) = x M := by
  induction N, hMN using Nat.le_induction with
  | base =>
    funext n i
    simp [project, entry, n.isLt, i.isLt]
  | succ N hMN ih =>
    rw [← project_project hMN (x (N + 1)), hx N, ih]

theorem restrict_decodeDepth (x : (N : ℕ) → State N)
    (hx : ∀ N : ℕ, project N (x (N + 1)) = x N) (N : ℕ) :
    restrict N (decodeDepth x) = x N := by
  funext n i
  let K := max n.val i.val + 1
  have hn : n.val < K := by dsimp [K]; omega
  have hi : i.val < K := by dsimp [K]; omega
  have hKN : K ≤ N := by dsimp [K]; omega
  change entry (x K) n.val i.val = x N n i
  rw [← coherent_depth_project x hx hKN, entry_project _ hn hi, entry_fin]

end DetStructures
