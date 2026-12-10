module
public import KM.Graphical.TransitionSemigroup
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.GraphicalFDD
open ClockPastFuture FlowShift FutureFlowIndependence PastFlowFactorization FiniteFlow InfiniteFlow TransitionSemigroup

/-- The actual finite history of one graphical trajectory. -/
def History (R : Rates) {n : ℕ} (times : Fin n → ℝ≥0) (a : Fin n → ℤ)
    (x : ℤ) (ω : Sample) : Prop := ∀ i, flow R 0 (times i) x ω = a i

theorem measurableSet_history (R : Rates) {n : ℕ} (times : Fin n → ℝ≥0)
    (a : Fin n → ℤ) (x : ℤ) : MeasurableSet {ω | History R times a x ω} := by
  simp only [History,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (flow_measurable R 0 (times i) x) measurable_const

/-- The last-step Markov factor for an arbitrary ordered finite history,
including repeated observation times and a zero next duration. -/
theorem history_last_step (E : BoundedPaths.Environment) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times) (a : Fin (n+1) → ℤ)
    (T : ℝ≥0) (hT : times (Fin.last n) ≤ T) (x y : ℤ) :
    law E.rates {ω | History E.rates times a x ω ∧ flow E.rates 0 T x ω = y} =
      law E.rates {ω | History E.rates times a x ω} *
        SiegmundFlow.transition E.rates 0 (T-times (Fin.last n) : ℝ≥0) (a (Fin.last n)) {y} := by
  let s := times (Fin.last n)
  let z := a (Fin.last n)
  let H : Set (PastFlowSpace s) := {F | ∀ i : Fin (n+1),
    F ⟨0,(show (0 : ℝ≥0) ≤ s from zero_le)⟩ ⟨times i,ht (Fin.le_last i)⟩ x = a i}
  have hH : MeasurableSet H := by
    simp only [H,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun
      ((measurable_pi_apply x).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))) measurable_const
  have hsum := past_flow_markov_event E s (T-s) x y H hH
  have htime : (s : ℝ)+(T-s : ℝ≥0) = T := by
    rw [NNReal.coe_sub hT]
    ring
  have hleft : {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 ((s : ℝ)+(T-s : ℝ≥0)) x ω = y} =
      {ω | History E.rates times a x ω ∧ flow E.rates 0 T x ω = y} := by
    ext ω
    simp only [H,mem_ofPred_eq,pastFlowMap,History,htime,NNReal.coe_zero]
  have hright (w : ℤ) : {ω | pastFlowMap E.rates s ω ∈ H ∧ flow E.rates 0 s x ω = w} =
      {ω | History E.rates times a x ω ∧ flow E.rates 0 s x ω = w} := by rfl
  rw [hleft] at hsum
  simp_rw [hright] at hsum
  rw [hsum,tsum_eq_single z]
  · congr 1
    have he : {ω | History E.rates times a x ω ∧ flow E.rates 0 s x ω = z} =
        {ω | History E.rates times a x ω} := by
      ext ω
      constructor
      · exact And.left
      · intro h
        exact ⟨h,h (Fin.last n)⟩
    rw [he]
  · intro w hw
    have he : {ω | History E.rates times a x ω ∧ flow E.rates 0 s x ω = w} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      intro hh hw'
      exact hw (hw'.symm.trans (hh (Fin.last n)))
    rw [he,measure_empty,zero_mul]

/-- Product of the actual graphical transition masses along a finite
ordered observation sequence. This is not the paper's unproved BD kernel. -/
def fddMass (R : Rates) {n : ℕ} (times : Fin (n+1) → ℝ≥0)
    (a : Fin (n+1) → ℤ) (x : ℤ) : ℝ≥0∞ :=
  SiegmundFlow.transition R 0 (times 0) x {a 0} *
    ∏ i : Fin n, SiegmundFlow.transition R 0 (times i.succ-times i.castSucc : ℝ≥0)
      (a i.castSucc) {a i.succ}

/-- The actual graphical trajectory has the full Markov finite-dimensional
law for its constructed graphical transition measures. -/
theorem history_probability (E : BoundedPaths.Environment) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times) (a : Fin (n+1) → ℤ) (x : ℤ) :
    law E.rates {ω | History E.rates times a x ω} = fddMass E.rates times a x := by
  induction n with
  | zero =>
    simp only [fddMass,Fin.prod_univ_zero,mul_one]
    rw [SiegmundFlow.transition_apply E.rates 0 (times 0) x (measurableSet_singleton (a 0))]
    congr 1
    ext ω
    exact Fin.forall_fin_one
  | succ n ih =>
    let earlier : Fin (n+1) → ℝ≥0 := fun i => times i.castSucc
    let labels : Fin (n+1) → ℤ := fun i => a i.castSucc
    have hmono : Monotone earlier := fun i j hij => ht (by exact hij)
    have hT : earlier (Fin.last n) ≤ times (Fin.last (n+1)) := ht (Fin.le_last _)
    have he : {ω | History E.rates times a x ω} =
        {ω | History E.rates earlier labels x ω ∧
          flow E.rates 0 (times (Fin.last (n+1))) x ω = a (Fin.last (n+1))} := by
      ext ω
      exact Fin.forall_fin_succ'
    rw [he,history_last_step E earlier hmono labels _ hT,ih earlier hmono labels]
    simp only [fddMass,Fin.prod_univ_castSucc,earlier,labels,Fin.castSucc_zero,
      Fin.castSucc_succ,Fin.succ_last,mul_assoc]

/-- The constructed graphical path law has the full Markov cylinder law
on its all-real evaluation path space. No Skorokhod Borel assertion or
birth--death transition identification is used. -/
theorem pathLaw_fdd (E : BoundedPaths.Environment) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times) (a : Fin (n+1) → ℤ) (x : ℤ) :
    InfiniteFlow.pathLaw E.rates 0 x {f | ∀ i, f (times i) = a i} =
      fddMass E.rates times a x := by
  have hm : MeasurableSet {f : ℝ → ℤ | ∀ i, f (times i) = a i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_pi_apply (times i : ℝ)) measurable_const
  rw [InfiniteFlow.pathLaw,Measure.map_apply (InfiniteFlow.pathMap_measurable E.rates 0 x) hm]
  exact history_probability E times ht a x

end KM.Graphical.GraphicalFDD
