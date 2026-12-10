module

public import KM.Graphical.BlockDoobPathHorizon
public import KM.DoobUnitPathChainFiniteHistory
public import Mathlib.Data.Fin.Rev

/-! The normalized horizon law on the full finite-dimensional observation
interface. Reversing the order of the test list is a reindexing only. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open AdmissibleDoobHorizon (Eigenfunction)
open DoobUnitPathChainFiniteHistory (cylinder)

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

private theorem observationMass_ofFn {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hzero : ∀ a, K 0 a a = 1) {m : ℕ} (a : α)
    (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) :
    observationMass K a (List.ofFn fun i => (times i,z i)) =
      K (times (Fin.last m)) a (z (Fin.last m)) *
        ∏ j : Fin m, K (times j.castSucc - times j.succ) (z j.succ) (z j.castSucc) := by
  have h := terminalHistoryMass_ofFn K (times 0) a (z 0) times z
  rw [tsub_self, hzero, mul_one] at h
  rw [← h, List.ofFn_succ, observationMass, terminalHistoryMass, tsub_self, hzero, mul_one]

private def reversedObs {α : Type*} {m : ℕ} (times : Fin m → ℝ≥0) (z : Fin m → α) :
    List (ℝ≥0 × α) :=
  List.ofFn fun i => (times i.rev, z i.rev)

private theorem reversedObs_valid {α : Type*} {m : ℕ} (T : ℝ≥0)
    (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) (ht : Monotone times)
    (hT : times (Fin.last m) ≤ T) : ClockSystem.Valid T (reversedObs times z) :=
  valid_ofFn T (times ∘ Fin.rev) (z ∘ Fin.rev) (fun i => (ht (Fin.le_last i.rev)).trans hT)
    (fun _ _ h => ht (Fin.rev_le_rev.mpr h))

private theorem reversedObs_cylinder {α : Type*} [TopologicalSpace (Option α)] {m : ℕ}
    (times : Fin m → ℝ≥0) (z : Fin m → α) :
    listCylinder (reversedObs times z) = DoobUnitPathChainFiniteHistory.cylinder times z := by
  ext f
  simp only [listCylinder, reversedObs, DoobUnitPathChainFiniteHistory.cylinder, Set.mem_ofPred_eq,
    List.forall_mem_ofFn_iff]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := Fin.rev_surjective i
    simpa only [hj] using h j
  · intro h i
    exact h i.rev

private theorem observationMass_chronological {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hzero : ∀ a, K 0 a a = 1) {m : ℕ} (a : α) (times : Fin (m+1) → ℝ≥0)
    (z : Fin (m+1) → α) :
    observationMass K a (reversedObs times z) =
      K (times 0) a (z 0) *
        ∏ j : Fin m, K (times j.succ - times j.castSucc) (z j.castSucc) (z j.succ) := by
  rw [reversedObs, observationMass_ofFn K hzero]
  simp only [Fin.rev_last, Fin.rev_succ, Fin.rev_castSucc]
  congr 1
  exact Equiv.prod_comp (Fin.revPerm (n := m))
    (fun j : Fin m => K (times j.succ - times j.castSucc) (z j.castSucc) (z j.succ))

private theorem observationMass_ofReal {α : Type*} (P : ℝ → α → α → ℝ)
    (hP : DetStructures.StochasticSemigroup P) {m : ℕ} (a : α)
    (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (z : Fin (m+1) → α) :
    observationMass (fun t x y => ENNReal.ofReal (P t x y)) a (reversedObs times z) =
      ENNReal.ofReal (DetStructures.fdd P (DetStructures.delta a) (fun i => (times i : ℝ)) z) := by
  have hzero (x : α) : ENNReal.ofReal (P ((0 : ℝ≥0) : ℝ) x x) = 1 := by
    simp [NNReal.coe_zero, hP.2.2.1, DetStructures.delta]
  rw [observationMass_chronological _ hzero, DetStructures.Path.fdd_delta]
  let step (j : Fin m) := P ((times j.succ : ℝ) - times j.castSucc) (z j.castSucc) (z j.succ)
  have hstep (j : Fin m) : 0 ≤ step j := hP.1 _ (sub_nonneg.mpr
    (show (times j.castSucc : ℝ) ≤ times j.succ from ht j.castSucc_le_succ)) _ _
  have hcoef : 0 ≤ P (times 0) a (z 0) := hP.1 _ (times 0).2 a (z 0)
  calc
    _ = ENNReal.ofReal (P (times 0) a (z 0)) * ∏ j, ENNReal.ofReal (step j) := by
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [NNReal.coe_sub (ht j.castSucc_le_succ)]
    _ = ENNReal.ofReal (P (times 0) a (z 0) * ∏ j, step j) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hstep j), ← ENNReal.ofReal_mul hcoef]
    _ = _ := rfl

/-- The actual upward terminal-tilted horizon law has the normalized
two-level Markov cylinder probabilities for every ordered closed history. -/
theorem upHorizonLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (T : ℝ≥0) (a : UpState R n) {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (ht : Monotone times) (hT : times (Fin.last m) ≤ T) (z : Fin (m+1) → UpState R n) :
    upHorizonLaw R hA h c T a (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ENNReal.ofReal (DetStructures.fdd (upKernelH R h c) (DetStructures.delta a)
        (fun i => (times i : ℝ)) z) := by
  rw [← reversedObs_cylinder times z, upHorizonLaw_observations R hA he T a _
    (reversedObs_valid T times z ht hT)]
  exact observationMass_ofReal _ (upKernelH_stochasticSemigroup R hA he) a times ht z

theorem sameHorizonLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (T : ℝ≥0) (a : SameState R n) {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (ht : Monotone times) (hT : times (Fin.last m) ≤ T) (z : Fin (m+1) → SameState R n) :
    sameHorizonLaw R hA h c T a (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ENNReal.ofReal (DetStructures.fdd (sameKernelH R h c) (DetStructures.delta a)
        (fun i => (times i : ℝ)) z) := by
  rw [← reversedObs_cylinder times z, sameHorizonLaw_observations R hA he T a _
    (reversedObs_valid T times z ht hT)]
  exact observationMass_ofReal _ (sameKernelH_stochasticSemigroup R hA he) a times ht z

#print axioms upHorizonLaw_fdd
#print axioms sameHorizonLaw_fdd

end KM.Graphical.BlockDoobPathHistory
