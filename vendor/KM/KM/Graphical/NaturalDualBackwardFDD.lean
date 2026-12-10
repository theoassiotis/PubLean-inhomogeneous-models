module
public import KM.Graphical.NaturalDualBackwardLaw
/-! Finite backward physical-time histories for actual natural source
inverse-cut duals. A measurable adjacent-threshold decoder factors through
actual primal past/future fields. No càdlàg sample-path equality is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.NaturalDualBackwardFDD
open InfiniteFlow NaturalProperFlow NaturalInverseCut NaturalDualBackwardLaw FullPastFlowFactorization

/-- A fixed countable enumeration with the literal signed integer carrier. -/
def integerAt (n : ℕ) : ℤ := (Encodable.decode (α := ℤ) n).getD 0
@[simp] theorem integerAt_encode (z : ℤ) : integerAt (Encodable.encode z)=z := by
  unfold integerAt
  rw [Encodable.encodek]
  rfl

def CutAt (F : ℤ → ℤ) (y : ℤ) (n : ℕ) : Prop :=
  F (integerAt n) ≤ y ∧ y < F (integerAt n+1)

theorem exists_cut_or_no_cut (F : ℤ → ℤ) (y : ℤ) :
    ∃ n : ℕ, CutAt F y n ∨ ¬∃ k, CutAt F y k := by
  by_cases h : ∃ k, CutAt F y k
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,Or.inl hk⟩
  · exact ⟨0,Or.inr h⟩

/-- Total measurable decoder; its genuine threshold interpretation is
proved on actual proper monotone maps, rather than assumed globally. -/
def thresholdCut (F : ℤ → ℤ) (y : ℤ) : ℤ :=
  integerAt (Nat.find (exists_cut_or_no_cut F y))

theorem measurableSet_cutAt (y : ℤ) (n : ℕ) : MeasurableSet {F | CutAt F y n} :=
  (measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))

theorem thresholdCut_measurable (y : ℤ) : Measurable (fun F : ℤ → ℤ => thresholdCut F y) := by
  unfold thresholdCut
  apply Measurable.find (fun _ => measurable_const)
  intro n
  apply (measurableSet_cutAt y n).union
  change MeasurableSet {F : ℤ → ℤ | ¬∃ k, CutAt F y k}
  have he : {F : ℤ → ℤ | ¬∃ k, CutAt F y k}=(⋃ k : ℕ, {F | CutAt F y k})ᶜ := by ext F; simp
  rw [he]
  exact (MeasurableSet.iUnion (fun k => measurableSet_cutAt y k)).compl

theorem thresholdCut_eq_dualFlow {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    thresholdCut (fun x => flow R s t x ω) y=DualInfiniteFlow.dualFlow R s t y ω := by
  let z := DualInfiniteFlow.dualFlow R s t y ω
  have hz : flow R s t z ω ≤ y := (order_dualFlow hg s t hs hst z y).mpr le_rfl
  have hsucc : y < flow R s t (z+1) ω := by
    by_contra h
    have hle := (order_dualFlow hg s t hs hst (z+1) y).mp (not_lt.mp h)
    change z+1 ≤ z at hle
    omega
  have hex : ∃ n, CutAt (fun x => flow R s t x ω) y n :=
    ⟨Encodable.encode z,by simpa only [CutAt,integerAt_encode] using And.intro hz hsucc⟩
  have hp := (Nat.find_spec (exists_cut_or_no_cut (fun x => flow R s t x ω) y)).resolve_right
    (not_not_intro hex)
  have hlo := (order_dualFlow hg s t hs hst _ y).mp hp.1
  have hhi : ¬thresholdCut (fun x => flow R s t x ω) y+1 ≤ z := by
    intro h
    have hh := (order_dualFlow hg s t hs hst _ y).mpr h
    exact not_lt_of_ge hh hp.2
  change thresholdCut (fun x => flow R s t x ω) y ≤ z at hlo
  omega

def pastFactor (s u : ℝ≥0) (hsu : s ≤ u) (F : FullPastSpace u) : ℤ → ℤ :=
  fun y => thresholdCut (F ⟨s,hsu⟩ ⟨u,le_rfl⟩) y

theorem pastFactor_measurable (s u : ℝ≥0) (hsu : s ≤ u) : Measurable (pastFactor s u hsu) := by
  apply Measurable.of_eval
  intro y
  exact (thresholdCut_measurable y).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

def futureFactor (v : ℝ≥0) (G : ℝ≥0 → ℝ≥0 → ℤ → ℤ) : ℤ → ℤ :=
  fun y => thresholdCut (G 0 v) y

theorem futureFactor_measurable (v : ℝ≥0) : Measurable (futureFactor v) := by
  apply Measurable.of_eval
  intro y
  exact (thresholdCut_measurable y).comp ((measurable_pi_apply v).comp (measurable_pi_apply (0 : ℝ≥0)))

theorem pastFactor_eq {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s u : ℝ≥0) (hsu : s ≤ u) :
    pastFactor s u hsu (fullPastFlowMap R u ω)=fun y => DualInfiniteFlow.dualFlow R s u y ω := by
  funext y
  exact thresholdCut_eq_dualFlow hg s u s.2 hsu y

theorem futureFactor_eq {R : Rates} {ω : Sample} (hg : ProperGood R ω) (u v : ℝ≥0) :
    futureFactor v (FlowShift.shiftedPositiveFlowMap R u ω)=
      fun y => DualInfiniteFlow.dualFlow R u ((u : ℝ)+v) y ω := by
  funext y
  change thresholdCut (fun x => flow R ((u : ℝ)+0) ((u : ℝ)+v) x ω) y= _
  rw [add_zero]
  exact thresholdCut_eq_dualFlow hg u ((u : ℝ)+v) u.2 (le_add_of_nonneg_right v.2) y

/-- The whole actual primal past is independent of the actual dual future
endpoint, through the proved measurable decoder of the actual future field. -/
theorem fullPastFlow_indep_futureDual (R : Rates) (hA : AdmissibleRates R)
    (s v : ℝ≥0) (y : ℤ) :
    IndepFun (fullPastFlowMap R s) (DualInfiniteFlow.dualFlow R s ((s : ℝ)+v) y) (law R) := by
  have hi := (NaturalClockFactorization.fullPastFlow_indep_futureFlow R s).comp measurable_id
    ((measurable_pi_apply y).comp (futureFactor_measurable v))
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact congrFun (futureFactor_eq hg s v) y

abbrev Observation := ℝ≥0 × ℤ

def Valid : ℝ≥0 → List Observation → Prop
  | _, [] => True
  | T, (s,_)::L => s ≤ T ∧ Valid s L

theorem valid_bounds (T : ℝ≥0) (L : List Observation) (h : Valid T L) : ∀ p ∈ L, p.1 ≤ T := by
  induction L generalizing T with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨s,a⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact (ih s h.2 q hq).trans h.1

def historyEvent (R : Rates) (T : ℝ≥0) (y : ℤ) (L : List Observation) : Set Sample :=
  {ω | ∀ p ∈ L, DualInfiniteFlow.dualFlow R p.1 T y ω=p.2}

def pastHistoryEvent (s : ℝ≥0) (a : ℤ) (L : List Observation) : Set (FullPastSpace s) :=
  {F | ∀ p ∈ L, pastFactor (min p.1 s) s (min_le_right _ _) F a=p.2}

theorem pastHistoryEvent_measurable (s : ℝ≥0) (a : ℤ) (L : List Observation) :
    MeasurableSet (pastHistoryEvent s a L) := by
  induction L with
  | nil => simp [pastHistoryEvent]
  | cons p L ih =>
    have he : pastHistoryEvent s a (p::L)=
        {F | pastFactor (min p.1 s) s (min_le_right _ _) F a=p.2} ∩ pastHistoryEvent s a L := by
      ext F; simp [pastHistoryEvent]
    rw [he]
    exact (measurableSet_eq_fun ((measurable_pi_apply a).comp (pastFactor_measurable _ _ _)) measurable_const).inter ih

theorem pastHistoryEvent_eq {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s : ℝ≥0) (a : ℤ) (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) :
    fullPastFlowMap R s ω ∈ pastHistoryEvent s a L ↔ ω ∈ historyEvent R s a L := by
  have hp (p : Observation) (h : p ∈ L) :
      pastFactor (min p.1 s) s (min_le_right _ _) (fullPastFlowMap R s ω) a=
        DualInfiniteFlow.dualFlow R p.1 s a ω := by
    have he := congrFun (pastFactor_eq hg (min p.1 s) s (min_le_right _ _)) a
    simpa only [min_eq_left (hL p h)] using he
  constructor
  · intro h p hpL
    simpa only [hp p hpL] using h p hpL
  · intro h p hpL
    simpa only [hp p hpL] using h p hpL

/-- Actual backward finite histories factor at a deterministic physical
cut by genuine past/future clock independence and inverse composition. -/
theorem history_step (R : Rates) (hA : AdmissibleRates R) (T s : ℝ≥0) (hs : s ≤ T)
    (y a : ℤ) (L : List Observation) (hL : ∀ p ∈ L, p.1 ≤ s) :
    law R (historyEvent R T y ((s,a)::L))=
      law R {ω | DualInfiniteFlow.dualFlow R s T y ω=a} * law R (historyEvent R s a L) := by
  have hTs : (s : ℝ)+(T-s : ℝ≥0)=T := by rw [NNReal.coe_sub hs]; ring
  have hi : IndepFun (DualInfiniteFlow.dualFlow R s T y) (fullPastFlowMap R s) (law R) := by
    have h := (fullPastFlow_indep_futureDual R hA s (T-s) y).symm
    simpa only [hTs] using h
  have hprod := hi.measure_inter_preimage_eq_mul {a} (pastHistoryEvent s a L)
    (measurableSet_singleton a) (pastHistoryEvent_measurable s a L)
  have he : historyEvent R T y ((s,a)::L) =ᵐ[law R]
      ({ω | DualInfiniteFlow.dualFlow R s T y ω=a} ∩
        (fullPastFlowMap R s) ⁻¹' pastHistoryEvent s a L) := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    apply propext
    constructor
    · intro hh
      have ha := hh (s,a) List.mem_cons_self
      refine ⟨ha,(pastHistoryEvent_eq hg s a L hL).mpr ?_⟩
      intro p hp
      have h := hh p (List.mem_cons_of_mem _ hp)
      have hc := dualFlow_comp hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) p.1.2 (hL p hp) hs y
      rwa [hc,ha] at h
    · rintro ⟨ha,hpast⟩ p hp
      have htail := (pastHistoryEvent_eq hg s a L hL).mp hpast
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · rw [dualFlow_comp hg (s := (p.1 : ℝ)) (u := (s : ℝ)) (t := (T : ℝ)) p.1.2 (hL p hp) hs y,ha]
        exact htail p hp
  change law R ({ω | DualInfiniteFlow.dualFlow R s T y ω=a} ∩
      (fullPastFlowMap R s) ⁻¹' pastHistoryEvent s a L)=
    law R {ω | DualInfiniteFlow.dualFlow R s T y ω=a} *
      law R ((fullPastFlowMap R s) ⁻¹' pastHistoryEvent s a L) at hprod
  rw [measure_congr he,hprod]
  congr 1
  apply measure_congr
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact propext (pastHistoryEvent_eq hg s a L hL)

/-- The direct source-dual endpoint kernel, including the actual cemetery
atom on the half-line, as a genuine clock-law probability. -/
def directKernel (R : Rates) (t : ℝ≥0) (y a : ℤ) : ℝ≥0∞ :=
  SiegmundFlow.transition (dualRates R) 0 t y {a}

def Allowed (R : Rates) (y : ℤ) : Prop := R.lattice=.bilateral ∨ -1 ≤ y

theorem interval_mass (R : Rates) (hA : AdmissibleRates R) (s T : ℝ≥0) (hs : s ≤ T)
    (y a : ℤ) (hy : Allowed R y) :
    law R {ω | DualInfiniteFlow.dualFlow R s T y ω=a}=directKernel R (T-s) y a := by
  have h := congrArg (fun μ : Measure ℤ => μ {a})
    (backward_endpoint_eq_direct R hA s T s.2 hs y hy)
  rw [SiegmundFlow.dualTransition,Measure.map_apply (DualInfiniteFlow.dualFlow_measurable _ _ _ _)
    (measurableSet_singleton _)] at h
  have hp : (DualInfiniteFlow.dualFlow R s T y) ⁻¹' {a}=
      {ω | DualInfiniteFlow.dualFlow R s T y ω=a} := by ext ω; rfl
  rw [hp] at h
  simpa only [directKernel,NNReal.coe_sub hs] using h

/-- Literal product of successive actual source-dual endpoint kernels. -/
def historyMass (R : Rates) : ℝ≥0 → ℤ → List Observation → ℝ≥0∞
  | _, _, [] => 1
  | T, y, (s,a)::L => directKernel R (T-s) y a * historyMass R s a L

theorem history_probability (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ)
    (L : List Observation) (hL : Valid T L) (hy : Allowed R y) (ha : ∀ p ∈ L, Allowed R p.2) :
    law R (historyEvent R T y L)=historyMass R T y L := by
  induction L generalizing T y with
  | nil => simp [historyEvent,historyMass]
  | cons p L ih =>
    rcases p with ⟨s,a⟩
    rw [history_step R hA T s hL.1 y a L (valid_bounds s L hL.2),interval_mass R hA s T hL.1 y a hy,
      ih s a hL.2 (ha (s,a) List.mem_cons_self) (fun p hp => ha p (List.mem_cons_of_mem _ hp))]
    rfl

theorem valid_ofFn (T : ℝ≥0) {n : ℕ} (times : Fin n → ℝ≥0)
    (a : Fin n → ℤ) (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    Valid T (List.ofFn (fun i => (times i,a i))) := by
  induction n generalizing T with
  | zero => simp [Valid]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨hT 0,ih (times 0) (fun i => times i.succ) (fun i => a i.succ) ?_ ?_⟩
    · intro i
      exact ht (Fin.zero_le i.succ)
    · intro i j hij
      exact ht (Fin.succ_le_succ_iff.mpr hij)

theorem historyMass_ofFn (R : Rates) (T : ℝ≥0) (y : ℤ)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ) :
    historyMass R T y (List.ofFn (fun i => (times i,a i)))=
      directKernel R (T-times 0) y (a 0) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ) (a i.castSucc) (a i.succ) := by
  induction n generalizing T y with
  | zero => simp [List.ofFn_succ,historyMass]
  | succ n ih =>
    rw [List.ofFn_succ,historyMass,ih,Fin.prod_univ_succ]
    rfl

/-- Actual finite backward FDD at arbitrary antitone physical cuts in
[0,T], including repeated cuts and the half-line source cemetery −1. -/
theorem finite_FDD (R : Rates) (hA : AdmissibleRates R) (T : ℝ≥0) (y : ℤ)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) (hy : Allowed R y) (ha : ∀ i, Allowed R (a i)) :
    law R {ω | ∀ i, DualInfiniteFlow.dualFlow R (times i) T y ω=a i}=
      directKernel R (T-times 0) y (a 0) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ) (a i.castSucc) (a i.succ) := by
  have h := history_probability R hA T y (List.ofFn (fun i => (times i,a i)))
    (valid_ofFn T times a hT ht) hy (by simpa only [List.forall_mem_ofFn_iff] using ha)
  rw [historyMass_ofFn R T y times a] at h
  simpa only [historyEvent,List.forall_mem_ofFn_iff] using h

/-- Every live direct endpoint factor is the literal source minimal dual
kernel, with exact carrier transport on either admissible source lattice. -/
theorem directKernel_live (R : Rates) (hA : AdmissibleRates R) (t : ℝ≥0) (y a : Site R.lattice) :
    directKernel R t y.val a.val=KM.transitionMass R true t y a := by
  rw [directKernel,SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
  simp only [mem_singleton_iff]
  by_cases hL : R.lattice=.halfLine
  ·
    have hy : 0 ≤ y.val := by simpa [InLattice,hL] using y.property
    have ha : 0 ≤ a.val := by simpa [InLattice,hL] using a.property
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hy
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le ha
    have h := NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hA.1 hL
      (by simpa only [hL] using hA.2) t t.2 m n
    have hySite : (⟨(m : ℤ),Or.inr (Nat.cast_nonneg m)⟩ : Site R.lattice)=y := Subtype.ext hm.symm
    have haSite : (⟨(n : ℤ),Or.inr (Nat.cast_nonneg n)⟩ : Site R.lattice)=a := Subtype.ext hn.symm
    rw [hySite,haSite] at h
    simpa only [hm,hn] using h
  · have hB : R.lattice=.bilateral := by cases h : R.lattice <;> simp_all
    exact BilateralMinimalSemigroup.active_endpoint_eq_transitionMass R hA.1 hB
      (by simpa only [hB] using hA.2) true t t.2 y.val a.val

/-- The source cemetery remains absorbing in every direct endpoint factor. -/
theorem directKernel_from_cemetery (R : Rates) (hL : R.lattice=.halfLine) (t : ℝ≥0) (a : ℤ) :
    directKernel R t (-1) a=if a= -1 then 1 else 0 := by
  have he : flow (dualRates R) 0 t (-1)=fun _ : Sample => (-1 : ℤ) := by
    funext ω
    exact NaturalNonnegativeFlow.flow_negative_fixed (dualRates R) hL ω 0 t (-1) (by norm_num)
  unfold directKernel SiegmundFlow.transition
  rw [he,Measure.map_const]
  simp [Pi.single_apply,eq_comm]

/-- The actual source cemetery factor is exactly the mass missing from
the literal killed live minimal row; no live mass-one hypothesis is used. -/
theorem directKernel_to_cemetery (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) (t : ℝ≥0) (n : ℕ) :
    directKernel R t n (-1)=1-∑' m : ℕ,
      KM.transitionMass R true t ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨m,Or.inr (Nat.cast_nonneg m)⟩ := by
  have hge : ∀ᵐ ω ∂law (dualRates R), -1 ≤ flow (dualRates R) 0 t n ω := by
    filter_upwards [NaturalDualNonnegativeFlow.ae_nonnegativeGood R hR hL hN] with ω hg
    exact NaturalDualNonnegativeFlow.flow_ge_cemetery hg hL 0 le_rfl t n (by omega)
  have he : {ω | flow (dualRates R) 0 t n ω= -1} =ᵐ[law (dualRates R)]
      {ω | 0 ≤ flow (dualRates R) 0 t n ω}ᶜ := by
    filter_upwards [hge] with ω hg
    apply propext
    simp only [mem_ofPred_eq,mem_compl_iff]
    omega
  have hm : MeasurableSet {ω | 0 ≤ flow (dualRates R) 0 t n ω} :=
    measurableSet_le measurable_const (flow_measurable _ _ _ _)
  rw [directKernel,SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
  simp only [mem_singleton_iff]
  rw [measure_congr he,measure_compl hm (measure_ne_top _ _),measure_univ]
  congr 1
  have hset : {ω | 0 ≤ flow (dualRates R) 0 t n ω}=
      {ω | ∃ k : ℕ, flow (dualRates R) 0 t n ω=(k : ℤ)} := by
    ext ω
    constructor
    · intro h
      exact Int.eq_ofNat_of_zero_le h
    · rintro ⟨k,hk⟩
      change 0 ≤ flow (dualRates R) 0 t n ω
      rw [hk]
      exact Nat.cast_nonneg k
  have hlive := NaturalSiegmundDuality.flow_live_event (dualRates R) t n (fun _ => True)
  simp only [and_true,ite_true] at hlive
  rw [hset,hlive]
  apply tsum_congr
  intro m
  exact NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hR hL hN t t.2 n m

/-- The complete half-line killed-state FDD has no additional numeric
state-bound hypotheses: `none` is the source cemetery, `some n` is live n. -/
theorem halfLine_finite_FDD (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) (T : ℝ≥0) (y : BoundedPaths.State)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → BoundedPaths.State)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law R {ω | ∀ i, DualInfiniteFlow.dualFlow R (times i) T (PoissonSkeleton.embed y) ω=PoissonSkeleton.embed (a i)}=
      directKernel R (T-times 0) (PoissonSkeleton.embed y) (PoissonSkeleton.embed (a 0)) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ)
          (PoissonSkeleton.embed (a i.castSucc)) (PoissonSkeleton.embed (a i.succ)) := by
  apply finite_FDD R ⟨hR,by simpa only [hL] using hN⟩ T (PoissonSkeleton.embed y) times
    (fun i => PoissonSkeleton.embed (a i)) hT ht
  · apply Or.inr
    cases y <;> simp [PoissonSkeleton.embed]
  · intro i
    apply Or.inr
    cases a i <;> simp [PoissonSkeleton.embed]

theorem bilateral_finite_FDD (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (T : ℝ≥0) (y : ℤ)
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (a : Fin (n+1) → ℤ)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law R {ω | ∀ i, DualInfiniteFlow.dualFlow R (times i) T y ω=a i}=
      directKernel R (T-times 0) y (a 0) *
        ∏ i : Fin n, directKernel R (times i.castSucc-times i.succ) (a i.castSucc) (a i.succ) :=
  finite_FDD R ⟨hR,by simpa only [hL] using hN⟩ T y times a hT ht (Or.inl hL) (fun _ => Or.inl hL)

#print axioms thresholdCut_measurable
#print axioms thresholdCut_eq_dualFlow
#print axioms fullPastFlow_indep_futureDual
#print axioms history_step
#print axioms finite_FDD
#print axioms directKernel_live
#print axioms directKernel_to_cemetery
#print axioms halfLine_finite_FDD
#print axioms bilateral_finite_FDD
end KM.Graphical.NaturalDualBackwardFDD
