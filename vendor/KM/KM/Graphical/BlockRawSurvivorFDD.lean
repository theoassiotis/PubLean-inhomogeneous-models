module

public import KM.Graphical.BlockDoobPathSurvival
public import KM.Graphical.BlockRawKernel
public import Mathlib.Data.Fin.Rev

/-! The actual raw clock law on a surviving closed horizon has the literal
Markov atom on every ordered grid containing its final time. This retains
the terminal survival condition required by the raw process. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockRawSurvivorFDD
open BlockKernels BlockDoobPathHistory

private theorem valid_ofFn {α : Type*} {m : ℕ} (T : ℝ≥0)
    (times : Fin m → ℝ≥0) (states : Fin m → α)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    ClockSystem.Valid T (List.ofFn fun i => (times i,states i)) := by
  induction m generalizing T with
  | zero => simp [ClockSystem.Valid]
  | succ m ih =>
    rw [List.ofFn_succ]
    exact ⟨hT 0, ih (times 0) (fun i => times i.succ) (fun i => states i.succ)
      (fun i => ht (Fin.zero_le i.succ)) (fun _ _ h => ht (Nat.succ_le_succ h))⟩

private theorem terminalHistoryMass_ofFn {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞)
    {m : ℕ} (T : ℝ≥0) (a b : α) (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) :
    terminalHistoryMass K T a b (List.ofFn fun i => (times i,z i)) =
      (K (times (Fin.last m)) a (z (Fin.last m)) *
        ∏ j : Fin m, K (times j.castSucc - times j.succ) (z j.succ) (z j.castSucc)) *
          K (T-times 0) (z 0) b := by
  induction m generalizing T b with
  | zero => simp [List.ofFn_succ, terminalHistoryMass]
  | succ m ih =>
    rw [List.ofFn_succ, terminalHistoryMass, ih, Fin.prod_univ_succ]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.castSucc_succ]
    ac_rfl

private def reversedObs {α : Type*} {m : ℕ} (times : Fin m → ℝ≥0) (z : Fin m → α) :
    List (ℝ≥0 × α) := List.ofFn fun i => (times i.rev, z i.rev)

private theorem reversedObs_valid {α : Type*} {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) (ht : Monotone times) :
    ClockSystem.Valid (times (Fin.last m)) (reversedObs times z) :=
  valid_ofFn _ (times ∘ Fin.rev) (z ∘ Fin.rev) (fun i => ht (Fin.le_last i.rev))
    (fun _ _ h => ht (Fin.rev_le_rev.mpr h))

private theorem reversedObs_cylinder {α : Type*} [TopologicalSpace (Option α)] {m : ℕ}
    (times : Fin m → ℝ≥0) (z : Fin m → α) :
    listCylinder (reversedObs times z) = {f | ∀ i, PathSpace.eval (times i) f = some (z i)} := by
  ext f
  simp only [listCylinder, reversedObs, Set.mem_ofPred_eq, List.forall_mem_ofFn_iff]
  exact ⟨fun h i => by obtain ⟨j,hj⟩ := Fin.rev_surjective i; simpa only [hj] using h j,
    fun h i => h i.rev⟩

private theorem raw_terminal_sum {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hzero : ∀ a b, K 0 a b = if a = b then 1 else 0)
    {m : ℕ} (a : α) (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) :
    (∑' b, terminalHistoryMass K (times (Fin.last m)) a b (reversedObs times z)) =
      K (times 0) a (z 0) *
        ∏ j : Fin m, K (times j.succ-times j.castSucc) (z j.castSucc) (z j.succ) := by
  simp only [reversedObs, terminalHistoryMass_ofFn, Fin.rev_last, Fin.rev_zero, tsub_self,
    hzero, ENNReal.tsum_mul_left, tsum_ite_eq', mul_one]
  congr 1
  simp only [Fin.rev_succ, Fin.rev_castSucc]
  exact Equiv.prod_comp (Fin.revPerm (n := m))
    (fun j : Fin m => K (times j.succ-times j.castSucc) (z j.castSucc) (z j.succ))

/-- The raw upward clock law agrees with the complete raw Markov grid
probability when every observation is live and the last observation is T. -/
theorem upSurvivalLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n m : ℕ}
    (a : UpState R n) (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → UpState R n) :
    upSurvivalLaw R hA (times (Fin.last m)) a
      {f | ∀ i, PathSpace.eval (times i) f = some (z i)} =
      upRawMass R (times 0) a (z 0) *
        ∏ j : Fin m, upRawMass R (times j.succ-times j.castSucc) (z j.castSucc) (z j.succ) := by
  rw [← reversedObs_cylinder times z, upSurvivalLaw_observations R hA _ a _
    (reversedObs_valid times z ht)]
  apply raw_terminal_sum
  intro a b
  by_cases h : a = b <;> simp [upRawMass, BlockFlowDifferences.upKernel_zero R hA, h]

theorem sameSurvivalLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n m : ℕ}
    (a : SameState R n) (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → SameState R n) :
    sameSurvivalLaw R hA (times (Fin.last m)) a
      {f | ∀ i, PathSpace.eval (times i) f = some (z i)} =
      sameRawMass R (times 0) a (z 0) *
        ∏ j : Fin m, sameRawMass R (times j.succ-times j.castSucc) (z j.castSucc) (z j.succ) := by
  rw [← reversedObs_cylinder times z, sameSurvivalLaw_observations R hA _ a _
    (reversedObs_valid times z ht)]
  apply raw_terminal_sum
  intro a b
  by_cases h : a = b <;> simp [sameRawMass, BlockFlowDifferences.sameKernel_zero R hA, h]

end KM.Graphical.BlockRawSurvivorFDD
