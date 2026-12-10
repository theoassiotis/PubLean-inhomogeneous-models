module

public import KM.Graphical.DualBackwardFDD

                                                                           
                                                                           
                                                                        
                                                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.DualFiniteFDD
open DualBackwardFDD DualInfiniteFlow FullPastFlowFactorization FlowShift

abbrev Observation := ℝ≥0 × BoundedPaths.State

/-- Observations are listed in backward order from the fixed terminal time. -/
def Valid : ℝ≥0 → List Observation → Prop
  | _, [] => True
  | T, (s,_) :: L => s ≤ T ∧ Valid s L

theorem valid_bounds (T : ℝ≥0) (L : List Observation) (h : Valid T L) :
    ∀ p ∈ L, p.1 ≤ T := by
  induction L generalizing T with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨s,a⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact (ih s h.2 q hq).trans h.1

/-- A finite actual backward observation event. -/
def historyEvent (R : Rates) (T : ℝ≥0) (y : BoundedPaths.State) (L : List Observation) : Set Sample :=
  {ω | ∀ p ∈ L, dualState R p.1 T y ω = p.2}

theorem historyEvent_measurable (R : Rates) (T : ℝ≥0) (y : BoundedPaths.State) (L : List Observation) :
    MeasurableSet (historyEvent R T y L) := by
  induction L with
  | nil => simp [historyEvent]
  | cons p L ih =>
    have he : historyEvent R T y (p::L) =
        {ω | dualState R p.1 T y ω = p.2} ∩ historyEvent R T y L := by
      ext ω
      simp [historyEvent]
    rw [he]
    exact (measurableSet_eq_fun (dualState_measurable R p.1 T y) measurable_const).inter ih

/-- The same finite event as a measurable function of the whole actual primal
past through s. Out-of-range test times are clipped only to totalize the map. -/
def pastHistoryEvent (s : ℝ≥0) (a : BoundedPaths.State) (L : List Observation) : Set (FullPastSpace s) :=
  {F | ∀ p ∈ L, pastFactor (min p.1 s) s (min_le_right _ _) F a = p.2}

theorem pastHistoryEvent_measurable (s : ℝ≥0) (a : BoundedPaths.State) (L : List Observation) :
    MeasurableSet (pastHistoryEvent s a L) := by
  induction L with
  | nil => simp [pastHistoryEvent]
  | cons p L ih =>
    have he : pastHistoryEvent s a (p::L) =
        {F | pastFactor (min p.1 s) s (min_le_right _ _) F a = p.2} ∩
          pastHistoryEvent s a L := by ext F; simp [pastHistoryEvent]
    rw [he]
    exact (measurableSet_eq_fun
      ((measurable_pi_apply a).comp (pastFactor_measurable _ _ _)) measurable_const).inter ih

/-- The actual finite past dual event is recovered on the common good event. -/
theorem pastHistoryEvent_eq (E : BoundedPaths.Environment) (s : ℝ≥0) (a : BoundedPaths.State)
    (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) {ω : Sample}
    (hg : DualInfiniteFlow.Good E.rates ω) :
    fullPastFlowMap E.rates s ω ∈ pastHistoryEvent s a L ↔ ω ∈ historyEvent E.rates s a L := by
  have hp (p : Observation) (h : p ∈ L) :
      pastFactor (min p.1 s) s (min_le_right _ _) (fullPastFlowMap E.rates s ω) a =
        dualState E.rates p.1 s a ω := by
    have he := congrFun (pastFactor_eq E (min p.1 s) s (min_le_right _ _) hg) a
    simpa only [min_eq_left (hL p h)] using he
  constructor
  · intro h p hpL
    simpa only [hp p hpL] using h p hpL
  · intro h p hpL
    simpa only [hp p hpL] using h p hpL

/-- The whole primal past is independent of the actual dual future endpoint. -/
theorem fullPastFlow_indep_futureState (E : BoundedPaths.Environment) (s v : ℝ≥0) (y : BoundedPaths.State) :
    IndepFun (fullPastFlowMap E.rates s) (dualState E.rates s ((s : ℝ)+v) y) (law E.rates) := by
  have hi := (fullPastFlow_indep_futureFlow E s).comp measurable_id
    ((measurable_pi_apply y).comp (futureFactor_measurable v))
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
  exact congrFun (futureFactor_eq E s v hg) y

/-- Actual finite-history factorization at the first backward cut. -/
theorem history_step (E : BoundedPaths.Environment) (T s : ℝ≥0) (hs : s ≤ T)
    (y a : BoundedPaths.State) (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) :
    law E.rates (historyEvent E.rates T y ((s,a)::L)) =
      law E.rates {ω | dualState E.rates s T y ω = a} * law E.rates (historyEvent E.rates s a L) := by
  have hTs : (s : ℝ)+(T-s : ℝ≥0) = T := by rw [NNReal.coe_sub hs]; ring
  have hi : IndepFun (dualState E.rates s T y) (fullPastFlowMap E.rates s) (law E.rates) := by
    have h := (fullPastFlow_indep_futureState E s (T-s) y).symm
    simpa only [hTs] using h
  have hprod := hi.measure_inter_preimage_eq_mul {a} (pastHistoryEvent s a L)
    (measurableSet_singleton a) (pastHistoryEvent_measurable s a L)
  have he : historyEvent E.rates T y ((s,a)::L) =ᵐ[law E.rates]
      ({ω | dualState E.rates s T y ω = a} ∩
        (fullPastFlowMap E.rates s) ⁻¹' pastHistoryEvent s a L) := by
    filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
    apply propext
    constructor
    · intro hh
      have ha := hh (s,a) List.mem_cons_self
      refine ⟨ha, (pastHistoryEvent_eq E s a L hL hg).mpr ?_⟩
      intro p hp
      have h := hh p (List.mem_cons_of_mem _ hp)
      have hc := dualState_comp E hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) (hL p hp) hs y
      rwa [hc,ha] at h
    · rintro ⟨ha,hpast⟩ p hp
      have htail := (pastHistoryEvent_eq E s a L hL hg).mp hpast
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · rw [dualState_comp E hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) (hL p hp) hs y,ha]
        exact htail p hp
  change law E.rates ({ω | dualState E.rates s T y ω = a} ∩
      (fullPastFlowMap E.rates s) ⁻¹' pastHistoryEvent s a L) =
    law E.rates {ω | dualState E.rates s T y ω = a} *
      law E.rates ((fullPastFlowMap E.rates s) ⁻¹' pastHistoryEvent s a L) at hprod
  rw [measure_congr he, hprod]
  congr 1
  apply measure_congr
  filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
  exact propext (pastHistoryEvent_eq E s a L hL hg)

/-- The actual killed endpoint mass on any ordered nonnegative interval. -/
theorem dualState_interval_mass (E : BoundedPaths.Environment) (s T : ℝ≥0) (hs : s ≤ T)
    (y a : BoundedPaths.State) :
    law E.rates {ω | dualState E.rates s T y ω = a} =
      ENNReal.ofReal (BoundedPaths.kernel E true (T-s : ℝ≥0) y a) := by
  have h := dualState_mass E s (T-s) y a
  have hT : (s : ℝ)+(T-s : ℝ≥0) = T := by rw [NNReal.coe_sub hs]; ring
  simpa only [hT] using h

/-- Literal finite killed-chain product in backward observation order. -/
def historyMass (E : BoundedPaths.Environment) : ℝ≥0 → BoundedPaths.State → List Observation → ℝ≥0∞
  | _, _, [] => 1
  | T, y, (s,a)::L => ENNReal.ofReal (BoundedPaths.kernel E true (T-s : ℝ≥0) y a) * historyMass E s a L

/-- Full finite backward graphical FDD, including repeated cuts and cemetery
states, proved from actual independence and composition. -/
theorem history_probability (E : BoundedPaths.Environment) (T : ℝ≥0) (y : BoundedPaths.State)
    (L : List Observation) (hL : Valid T L) :
    law E.rates (historyEvent E.rates T y L) = historyMass E T y L := by
  induction L generalizing T y with
  | nil => simp [historyEvent,historyMass]
  | cons p L ih =>
    rcases p with ⟨s,a⟩
    rw [history_step E T s hL.1 y a L (valid_bounds s L hL.2),
      dualState_interval_mass E s T hL.1 y a, ih s a hL.2]
    rfl


/-- Antitone physical cut times give the literal backward list order. -/
theorem valid_ofFn (T : ℝ≥0) {n : ℕ} (times : Fin n → ℝ≥0)
    (a : Fin n → BoundedPaths.State) (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    Valid T (List.ofFn (fun i => (times i,a i))) := by
  induction n generalizing T with
  | zero => simp [Valid]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨hT 0, ih (times 0) (fun i => times i.succ) (fun i => a i.succ) ?_ ?_⟩
    · intro i
      exact ht (Fin.zero_le i.succ)
    · intro i j hij
      exact ht (Fin.succ_le_succ_iff.mpr hij)

/-- The recursive actual product is the usual finite product of successive
killed transition kernels in backward chronological order. -/
theorem historyMass_ofFn (E : BoundedPaths.Environment) (T : ℝ≥0) (y : BoundedPaths.State)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → BoundedPaths.State) :
    historyMass E T y (List.ofFn (fun i => (times i,a i))) =
      ENNReal.ofReal (BoundedPaths.kernel E true (T-times 0 : ℝ≥0) y (a 0)) *
        ∏ i : Fin n, ENNReal.ofReal (BoundedPaths.kernel E true
          (times i.castSucc-times i.succ : ℝ≥0) (a i.castSucc) (a i.succ)) := by
  induction n generalizing T y with
  | zero => simp [List.ofFn_succ,historyMass]
  | succ n ih =>
    rw [List.ofFn_succ,historyMass,ih,Fin.prod_univ_succ]
    rfl

/-- Full actual backward FDD in conventional finite-index notation. The
physical cut times decrease from the fixed terminal time, and every killed
state, including none, is retained. This is an equality of actual event
probabilities and does not impose a backward càdlàg convention. -/
theorem finite_FDD (E : BoundedPaths.Environment) (T : ℝ≥0) (y : BoundedPaths.State)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → BoundedPaths.State)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law E.rates {ω | ∀ i, dualState E.rates (times i) T y ω = a i} =
      ENNReal.ofReal (BoundedPaths.kernel E true (T-times 0 : ℝ≥0) y (a 0)) *
        ∏ i : Fin n, ENNReal.ofReal (BoundedPaths.kernel E true
          (times i.castSucc-times i.succ : ℝ≥0) (a i.castSucc) (a i.succ)) := by
  have h := history_probability E T y (List.ofFn (fun i => (times i,a i)))
    (valid_ofFn T times a hT ht)
  rw [historyMass_ofFn E T y times a] at h
  simpa only [historyEvent,List.forall_mem_ofFn_iff] using h


/-- Full actual inverse-cut graphical FDD before decoding the integer labels. -/
theorem finite_FDD_embedded (E : BoundedPaths.Environment) (T : ℝ≥0) (y : BoundedPaths.State)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → BoundedPaths.State)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law E.rates {ω | ∀ i, dualFlow E.rates (times i) T (PoissonSkeleton.embed y) ω = PoissonSkeleton.embed (a i)} =
      ENNReal.ofReal (BoundedPaths.kernel E true (T-times 0 : ℝ≥0) y (a 0)) *
        ∏ i : Fin n, ENNReal.ofReal (BoundedPaths.kernel E true
          (times i.castSucc-times i.succ : ℝ≥0) (a i.castSucc) (a i.succ)) := by
  have he : {ω | ∀ i, dualState E.rates (times i) T y ω = a i} =
      {ω | ∀ i, dualFlow E.rates (times i) T (PoissonSkeleton.embed y) ω = PoissonSkeleton.embed (a i)} := by
    ext ω
    constructor
    · intro h i
      rw [← embed_dualState E (times i) T y ω, h i]
    · intro h i
      apply PoissonSkeleton.embed_injective
      rw [embed_dualState E (times i) T y ω]
      exact h i
  rw [← he]
  exact finite_FDD E T y times a hT ht

/-- Every integer label is handled: below-cemetery observations have zero
probability; all remaining labels use the literal killed-chain product. -/
theorem finite_FDD_integer (E : BoundedPaths.Environment) (T : ℝ≥0) (y : BoundedPaths.State)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law E.rates {ω | ∀ i, dualFlow E.rates (times i) T (PoissonSkeleton.embed y) ω = a i} =
      if ∀ i, (-1 : ℤ) ≤ a i then
        ENNReal.ofReal (BoundedPaths.kernel E true (T-times 0 : ℝ≥0) y (decode (a 0))) *
          ∏ i : Fin n, ENNReal.ofReal (BoundedPaths.kernel E true
            (times i.castSucc-times i.succ : ℝ≥0) (decode (a i.castSucc)) (decode (a i.succ)))
      else 0 := by
  by_cases ha : ∀ i, (-1 : ℤ) ≤ a i
  · rw [ite_eq_left ha]
    have h := finite_FDD_embedded E T y times (fun i => decode (a i)) hT ht
    simpa only [embed_decode _ (ha _)] using h
  · rw [ite_eq_right ha]
    obtain ⟨i,hi⟩ := not_forall.mp ha
    have he : {ω | ∀ i, dualFlow E.rates (times i) T (PoissonSkeleton.embed y) ω = a i} = (∅ : Set Sample) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hy : (-1 : ℤ) ≤ PoissonSkeleton.embed y := by cases y <;> dsimp [PoissonSkeleton.embed] <;> omega
      have hge := dualFlow_ge_cemetery E hy (times i) T ω
      exact hi (by rwa [h i] at hge)
    rw [he, measure_empty]

end KM.Graphical.DualFiniteFDD
