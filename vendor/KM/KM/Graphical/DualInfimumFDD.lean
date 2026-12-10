module

public import KM.Graphical.DualInfimumLaw
public import KM.Graphical.NaturalDualBackwardFDD

/-! Actual finite backward histories of the dual flow's infimum inverse.
A measurable decoder reads the complementary order cut from the actual
clock field. Its composition and independence give original source-kernel
products at successive durations. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.DualInfimumFDD
open InfiniteFlow NaturalProperFlow DualInfimumProper DualInfimumInverse DualInfimumLaw
open FullPastFlowFactorization
open NaturalDualBackwardFDD (Observation Valid valid_bounds valid_ofFn)

/-- The singleton event for the source infimum inverse is the adjacent
upper-ray difference in the direct dual flow. -/
theorem backward_eq_iff {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y z : ℤ) :
    backward R s t y ω = z ↔
      y ≤ flow (dualRates R) s t z ω ∧ flow (dualRates R) s t (z-1) ω < y := by
  rw [order_backward hg s t hs hst, ← not_le, order_backward hg s t hs hst]
  omega

/-- The time window is empty at coincident endpoints. -/
theorem backward_same_time {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s : ℝ) (hs : 0 ≤ s) (y : ℤ) : backward R s s y ω = y := by
  rw [backward_eq_iff hg s s hs le_rfl, flow_same_time, flow_same_time]
  omega

/-- The whole past of the actual direct dual flow is independent of its
infimum inverse on the future interval at a deterministic cut. -/
theorem fullPastFlow_indep_futureBackward (R : Rates) (hA : AdmissibleRates R)
    (s v : ℝ≥0) (y : ℤ) :
    IndepFun (fullPastFlowMap (dualRates R) s) (backward R s ((s : ℝ)+v) y)
      (law (dualRates R)) := by
  have hi := (NaturalClockFactorization.fullPastFlow_indep_futureFlow (dualRates R) s).comp
    measurable_id (((measurable_pi_apply (y-1)).comp
      (NaturalDualBackwardFDD.futureFactor_measurable v)).add_const (1 : ℤ))
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_dual_properGood R hA] with ω hg
  exact congrArg (·+1) (congrFun (NaturalDualBackwardFDD.futureFactor_eq hg s v) (y-1))

/-- Actual backward observations in physical time. `T` is the terminal
physical time from which the backward arrows are followed. -/
def historyEvent (R : Rates) (T : ℝ≥0) (y : ℤ) (L : List Observation) : Set Sample :=
  {ω | ∀ p ∈ L, backward R p.1 T y ω = p.2}

/-- Shift the integer labels for the complementary lower-cut decoder. -/
def shiftHistory (L : List Observation) : List Observation :=
  L.map (fun p => (p.1,p.2-1))

theorem historyEvent_eq_shift (R : Rates) (T : ℝ≥0) (y : ℤ) (L : List Observation) :
    historyEvent R T y L =
      NaturalDualBackwardFDD.historyEvent (dualRates R) T (y-1) (shiftHistory L) := by
  ext ω
  simp only [historyEvent, NaturalDualBackwardFDD.historyEvent, shiftHistory,
    mem_ofPred_eq, List.forall_mem_map, backward]
  exact forall_congr' (fun p => imp_congr_right (fun _ => by omega))

theorem pastHistoryEvent_eq {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s : ℝ≥0) (a : ℤ) (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) :
    fullPastFlowMap (dualRates R) s ω ∈ NaturalDualBackwardFDD.pastHistoryEvent s (a-1)
      (shiftHistory L) ↔ ω ∈ historyEvent R s a L := by
  rw [historyEvent_eq_shift]
  apply NaturalDualBackwardFDD.pastHistoryEvent_eq hg
  simpa only [shiftHistory, List.forall_mem_map] using hL

/-- Actual finite histories factor at a deterministic physical cut by
independence of the complete real-time past and future clock fields. -/
theorem history_step (R : Rates) (hA : AdmissibleRates R) (T s : ℝ≥0) (hs : s ≤ T)
    (y a : ℤ) (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) :
    law (dualRates R) (historyEvent R T y ((s,a)::L)) =
      law (dualRates R) {ω | backward R s T y ω = a} *
      law (dualRates R) (historyEvent R s a L) := by
  have hTs : (s : ℝ)+(T-s : ℝ≥0)=T := by rw [NNReal.coe_sub hs]; ring
  have hi : IndepFun (backward R s T y) (fullPastFlowMap (dualRates R) s) (law (dualRates R)) := by
    have h := (fullPastFlow_indep_futureBackward R hA s (T-s) y).symm
    simpa only [hTs] using h
  let P := NaturalDualBackwardFDD.pastHistoryEvent s (a-1) (shiftHistory L)
  have hP : MeasurableSet P := NaturalDualBackwardFDD.pastHistoryEvent_measurable _ _ _
  have hprod := hi.measure_inter_preimage_eq_mul {a} P (measurableSet_singleton a) hP
  have he : historyEvent R T y ((s,a)::L) =ᵐ[law (dualRates R)]
      ({ω | backward R s T y ω = a} ∩ (fullPastFlowMap (dualRates R) s) ⁻¹' P) := by
    filter_upwards [ae_dual_properGood R hA] with ω hg
    apply propext
    constructor
    · intro hh
      have ha := hh (s,a) List.mem_cons_self
      refine ⟨ha,(pastHistoryEvent_eq hg s a L hL).mpr ?_⟩
      intro p hp
      have h := hh p (List.mem_cons_of_mem _ hp)
      have hc := backward_comp hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) p.1.2 (hL p hp) hs y
      rwa [hc,ha] at h
    · rintro ⟨ha,hpast⟩ p hp
      have htail := (pastHistoryEvent_eq hg s a L hL).mp hpast
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · rw [backward_comp hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) p.1.2 (hL p hp) hs y,ha]
        exact htail p hp
  change law (dualRates R) ({ω | backward R s T y ω = a} ∩ (fullPastFlowMap (dualRates R) s) ⁻¹' P) =
    law (dualRates R) {ω | backward R s T y ω = a} *
      law (dualRates R) ((fullPastFlowMap (dualRates R) s) ⁻¹' P) at hprod
  rw [measure_congr he, hprod]
  congr 1
  apply measure_congr
  filter_upwards [ae_dual_properGood R hA] with ω hg
  exact propext (pastHistoryEvent_eq hg s a L hL)

/-- Actual original one-particle endpoint factors, with the signed
extension fixing each negative half-line label. -/
def directKernel (R : Rates) (t : ℝ≥0) (y a : ℤ) : ℝ≥0∞ :=
  SiegmundFlow.transition R 0 t y {a}

theorem interval_mass (R : Rates) (hA : AdmissibleRates R) (s T : ℝ≥0) (hs : s ≤ T)
    (y a : ℤ) : law (dualRates R) {ω | backward R s T y ω = a} = directKernel R (T-s) y a := by
  have h := congrArg (fun μ : Measure ℤ => μ {a})
    (backward_endpoint_eq_direct R hA s T s.2 hs y)
  change backwardTransition R s T y {a} = _ at h
  rw [backwardTransition, Measure.map_apply (backward_measurable _ _ _ _) (measurableSet_singleton _)] at h
  simpa only [preimage_singleton, directKernel, NNReal.coe_sub hs] using h

/-- The product of successive original endpoint factors with elapsed times
measured backward from the physical terminal time. -/
def historyMass (R : Rates) : ℝ≥0 → ℤ → List Observation → ℝ≥0∞
  | _, _, [] => 1
  | T, y, (s,a)::L => directKernel R (T-s) y a * historyMass R s a L

theorem history_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ)
    (L : List Observation) (hL : Valid T L) :
    law (dualRates R) (historyEvent R T y L) = historyMass R T y L := by
  induction L generalizing T y with
  | nil => simp [historyEvent,historyMass]
  | cons p L ih =>
    rcases p with ⟨s,a⟩
    rw [history_step R hA T s hL.1 y a L (valid_bounds s L hL.2), interval_mass R hA s T hL.1 y a,
      ih s a hL.2]
    rfl

theorem historyMass_ofFn (R : Rates) (T : ℝ≥0) (y : ℤ)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ) :
    historyMass R T y (List.ofFn (fun i => (times i,a i))) =
      directKernel R (T-times 0) y (a 0) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ) (a i.castSucc) (a i.succ) := by
  induction n generalizing T y with
  | zero => simp [List.ofFn_succ,historyMass]
  | succ n ih =>
    rw [List.ofFn_succ, historyMass, ih, Fin.prod_univ_succ]
    rfl

/-- Actual backward FDD on both source lattices at arbitrary antitone cuts,
including repeated cuts. This is an evaluation law on the raw backward path. -/
theorem finite_FDD (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law (dualRates R) {ω | ∀ i, backward R (times i) T y ω = a i} =
      directKernel R (T-times 0) y (a 0) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ) (a i.castSucc) (a i.succ) := by
  have h := history_probability R hA T y (List.ofFn (fun i => (times i,a i)))
    (valid_ofFn T times a hT ht)
  rw [historyMass_ofFn R T y times a] at h
  simpa only [historyEvent, List.forall_mem_ofFn_iff] using h

/-- Each live factor is the literal original kernel of the paper. -/
theorem directKernel_live (R : Rates) (hA : AdmissibleRates R) (t : ℝ≥0)
    (x y : Site R.lattice) : directKernel R t x.val y.val = transitionMass R false t x y := by
  rw [directKernel, SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
  exact AdmissibleCoalescingLaw.active_endpoint_mass R hA false t x y

                                                                           
                                                                       
theorem finite_FDD_live (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : Site R.lattice)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → Site R.lattice)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law (dualRates R) {ω | ∀ i, backward R (times i) T y.val ω = (a i).val} =
      transitionMass R false (↑(T-times 0) : ℝ) y (a 0) *
        ∏ i : Fin n, transitionMass R false (↑(times i.castSucc-times i.succ) : ℝ)
          (a i.castSucc) (a i.succ) := by
  rw [finite_FDD R hA T y.val times (fun i => (a i).val) hT ht]
  simp only [directKernel_live R hA]

#print axioms backward_eq_iff
#print axioms history_step
#print axioms finite_FDD
#print axioms finite_FDD_live
end KM.Graphical.DualInfimumFDD
