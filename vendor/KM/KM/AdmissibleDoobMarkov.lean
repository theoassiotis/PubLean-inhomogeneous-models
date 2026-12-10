module

public import KM.AdmissibleDoobPathLaw

/-! Deterministic-time Markov factorization of the actual global Doob path
law against arbitrary measurable events of its complete observable past. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace KM.AdmissibleDoobMarkov
open Graphical AdmissibleKilledProcess AdmissibleKilledMarkov
open AdmissibleDoobHorizon (Eigenfunction Sample atLive)

theorem past_terminal_law (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (s T : ℝ≥0) (hsT : s ≤ T) :
    (AdmissibleDoobPathLaw.pathLaw R hA dual he x).map
      (fun f => (past R s f, PathSpace.eval T f)) =
    (AdmissibleDoobHorizon.law R dual h c T x).map
      (fun f => (past R s f, PathSpace.eval T f)) := by
  let project : (Icc (0 : ℝ) (T : ℝ) → AdmissibleKilledProcess.State R n) →
      KilledPastSpace R n s × AdmissibleKilledProcess.State R n :=
    fun f => (fun u => f ⟨u.val, ⟨u.val.2, by exact_mod_cast u.property.trans hsT⟩⟩,
      f ⟨T, ⟨T.2, le_rfl⟩⟩)
  have hm : Measurable project :=
    (Measurable.of_eval fun u => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have heq := congrArg (fun μ : Measure (Icc (0 : ℝ) (T : ℝ) → AdmissibleKilledProcess.State R n) =>
    μ.map project) (AdmissibleDoobPathLaw.pathLaw_restriction_eq_horizon R hA dual he x T)
  rw [Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T),
    Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T)] at heq
  exact heq

theorem past_terminal_event (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (s T : ℝ≥0) (hsT : s ≤ T)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C)
    (y : AdmissibleKilledProcess.State R n) :
    AdmissibleDoobPathLaw.pathLaw R hA dual he x
      {f | past R s f ∈ C ∧ PathSpace.eval T f = y} =
    AdmissibleDoobHorizon.law R dual h c T x
      {f | past R s f ∈ C ∧ PathSpace.eval T f = y} := by
  have heq := congrArg (fun μ : Measure (KilledPastSpace R n s × AdmissibleKilledProcess.State R n) =>
    μ (C ×ˢ {y})) (past_terminal_law R hA dual he x s T hsT)
  have hm := (past_measurable R (n := n) s).prodMk (PathSpace.measurable_eval T)
  rw [Measure.map_apply hm (hC.prod (measurableSet_singleton y)),
    Measure.map_apply hm (hC.prod (measurableSet_singleton y))] at heq
  exact heq

theorem past_event_bridge (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x z y : Chamber R.lattice n) (s t : ℝ≥0)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    AdmissibleDoobPathLaw.pathLaw R hA dual he x
      {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
        PathSpace.eval ((s : ℝ)+t) f = some (chamberLive y)} =
    AdmissibleDoobPathLaw.pathLaw R hA dual he x
      {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} *
      ENNReal.ofReal (AdmissibleDoobHorizon.kernel R dual h c t z y) := by
  let A : Set (KilledPastSpace R n s) := C ∩ {p | p ⟨s, le_rfl⟩ = some (chamberLive z)}
  have hA' : MeasurableSet A :=
    hC.inter (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  have heq :
      {f : Sample R n | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
          PathSpace.eval ((s : ℝ)+t) f = some (chamberLive y)} =
      {f | past R s f ∈ A ∧ PathSpace.eval (s+t : ℝ≥0) f = some (chamberLive y)} := by
    ext f
    simp only [A, mem_ofPred_eq, mem_inter_iff, past, and_assoc, NNReal.coe_add]
  rw [heq, past_terminal_event R hA dual he x s (s+t) (le_self_add) A hA' _,
    past_terminal_event R hA dual he x s s le_rfl C hC _]
  exact AdmissibleDoobFDD.law_step R hA dual he s t x z y C hC

theorem cemetery_prob_zero (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (t : ℝ≥0) :
    AdmissibleDoobPathLaw.pathLaw R hA dual he x {f | PathSpace.eval t f = none} = 0 := by
  have h := (AdmissibleDoobPathLaw.ae_pathLaw_live R hA dual he x).mono fun _ hf => hf t t.2
  rw [ae_iff] at h
  simpa only [not_not] using h

theorem canonicalDual_past_event_bridge (R : Rates) (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {n : ℕ} (x z y : Chamber R.lattice n) (s t : ℝ≥0)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    AdmissibleDoobPathLaw.canonicalDualLaw R hA hL x
      {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
        PathSpace.eval ((s : ℝ)+t) f = some (chamberLive y)} =
    AdmissibleDoobPathLaw.canonicalDualLaw R hA hL x
      {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} *
      ENNReal.ofReal (DoobTransform.lower R hL n t z y) := by
  simpa only [AdmissibleDoobPathLaw.canonicalDualLaw, AdmissibleDoobPathLaw.canonicalDual_kernel] using
    past_event_bridge R hA true (AdmissibleDoobHorizon.canonicalDual_eigenfunction R hA.1 hL
      (by simpa only [hL] using hA.2) n) x z y s t C hC

#print axioms past_event_bridge
#print axioms canonicalDual_past_event_bridge
end KM.AdmissibleDoobMarkov
