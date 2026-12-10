module
public import KM.Graphical.FiniteGraphicalLaw
public import KM.Graphical.LocalJumpLaw
public import KM.Graphical.ContractiveSemigroupContinuity
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.FiniteGraphicalExpansion
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FutureFlowIndependence
open PastFlowFactorization FiniteFlow InfiniteFlow TransitionSemigroup LocalJumpLaw FiniteGraphicalLaw

/-- Actual finite source channels, without a global infinite-rate sum. -/
def channels (sites : Finset ℤ) : Finset Channel := sites ×ˢ Finset.univ

def totalRate (R : Rates) (sites : Finset ℤ) : ℝ :=
  ∑ c ∈ channels sites, channelRate R c.1 c.2

def ZeroRings (R : Rates) (sites : Finset ℤ) (t : ℝ) (ω : Sample) : Prop :=
  ∀ c ∈ channels sites, channelCount R t c ω = 0

def OneRing (R : Rates) (sites : Finset ℤ) (t : ℝ) (c : Channel) (ω : Sample) : Prop :=
  ∀ d ∈ channels sites, channelCount R t d ω = if d = c then 1 else 0

theorem zeroRings_mass (E : BoundedPaths.Environment) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    law E.rates {ω | ZeroRings E.rates sites t ω} = ENNReal.ofReal (Real.exp (-totalRate E.rates sites*t)) := by
  rw [show law E.rates {ω | ZeroRings E.rates sites t ω} =
      ∏ c ∈ channels sites, ClockIncrements.mass (channelRate E.rates c.1 c.2) t 0 from
    finite_channelCount_mass E.rates t ht (channels sites) (fun _ => 0)
      (fun c _ => channelRate_nonneg E c.1 c.2)]
  simp only [ClockIncrements.mass,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun c hc => (Real.exp_pos _).le),← Real.exp_sum]
  congr 2
  simp only [totalRate,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]

theorem oneRing_mass (E : BoundedPaths.Environment) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (c : Channel) (hc : c ∈ channels sites) :
    law E.rates {ω | OneRing E.rates sites t c ω} =
      ENNReal.ofReal (Real.exp (-totalRate E.rates sites*t) * (channelRate E.rates c.1 c.2*t)) := by
  have h := finite_channelCount_mass E.rates t ht (channels sites) (fun d => if d=c then 1 else 0)
    (fun d _ => channelRate_nonneg E d.1 d.2)
  change law E.rates {ω | OneRing E.rates sites t c ω} = _ at h
  rw [h]
  have hm (d : Channel) : ClockIncrements.mass (channelRate E.rates d.1 d.2) t (if d=c then 1 else 0) =
      ENNReal.ofReal (Real.exp (-channelRate E.rates d.1 d.2*t)) *
        (if d=c then ENNReal.ofReal (channelRate E.rates d.1 d.2*t) else 1) := by
    by_cases hdc : d=c <;> simp [hdc,ClockIncrements.mass,ENNReal.ofReal_mul,(Real.exp_pos _).le]
  simp_rw [hm]
  rw [Finset.prod_mul_distrib]
  have he : (∏ d ∈ channels sites, ENNReal.ofReal (Real.exp (-channelRate E.rates d.1 d.2*t))) =
      ENNReal.ofReal (Real.exp (-totalRate E.rates sites*t)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun d hd => (Real.exp_pos _).le),← Real.exp_sum]
    congr 2
    simp only [totalRate,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]
  rw [he]
  have hp : (∏ d ∈ channels sites, if d=c then ENNReal.ofReal (channelRate E.rates d.1 d.2*t) else 1) =
      ENNReal.ofReal (channelRate E.rates c.1 c.2*t) := by
    simpa only [eq_comm,ite_eq_left hc] using Finset.prod_ite_eq (channels sites) c
      (fun d => ENNReal.ofReal (channelRate E.rates d.1 d.2*t))
  rw [hp,← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- With no finite-driver rings the complete actual event list is empty. -/
theorem finite_zeroRings (R : Rates) (sites : Finset ℤ) (t : ℝ) (x : ℤ) (ω : Sample)
    (hq : ZeroRings R sites t ω) : finite R sites 0 t x ω = x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  have he : siteEvents R sites 0 t ω = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hw := (mem_siteEvents_iff R sites 0 t ω e).mp he
    have hc : (e.2.site,e.2.direction) ∈ channels sites := by simp only [channels,Finset.mem_product,Finset.mem_univ,and_true]; exact hw.1
    exact zero_count_no_arrow R t (e.2.site,e.2.direction) ω (hq _ hc) e.1 hw.2.1 hw.2.2.1 hw.2.2.2
  rw [he]
  rfl

/-- Exactly one active channel ring gives exactly the corresponding
single-arrow update of every initial site in the common finite driver. -/
theorem finite_oneRing (R : Rates) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (c : Channel) (hc : c ∈ channels sites) (ω : Sample)
    (hn : NoSimultaneous R ω) (hg : ∀ k, GoodClock (ω k))
    (hq : OneRing R sites t c ω) (x : ℤ) :
    finite R sites 0 t x ω = FiniteArrows.update ⟨c.1,c.2⟩ x := by
  have hc1 : channelCount R t c ω = 1 := by simpa using hq c hc
  have hr : 0 < channelRate R c.1 c.2 := by
    by_contra h
    simp only [channelCount,clockCount,h,ite_false] at hc1
    omega
  have hcount : count t (ω (c.1,c.2,true)) = 1 := by
    simpa only [channelCount,clockCount,hr,ite_true] using hc1
  let τ := epoch (ω (c.1,c.2,true)) 1
  have hτpos : 0 < τ := by simpa only [τ] using Graphical.epoch_pos (hg (c.1,c.2,true)) 0
  have hτt : τ ≤ t := by
    have h := epoch_count_le (hg (c.1,c.2,true)) ht
    simpa only [hcount,τ] using h
  have har : ArrowAt R ω c.1 c.2 τ := by
    exact ⟨true,0,by simp only [arrowTime,hr,hg _,and_self,↓reduceIte,τ]⟩
  have hsite : c.1 ∈ sites := (Finset.mem_product.mp hc).1
  let A : TimedArrow := (τ,⟨c.1,c.2⟩)
  have hA : A ∈ siteEvents R sites 0 t ω := actual_mem_siteEvents R sites 0 t ω hsite hτpos hτt har
  have huniq : ∀ e ∈ siteEvents R sites 0 t ω, e = A := by
    intro e he
    have hw := (mem_siteEvents_iff R sites 0 t ω e).mp he
    let d : Channel := (e.2.site,e.2.direction)
    have hd : d ∈ channels sites := by simp only [d,channels,Finset.mem_product,Finset.mem_univ,and_true]; exact hw.1
    by_cases hdc : d=c
    · obtain ⟨_,_,n,hn'⟩ := (positive_arrow_iff_general hw.2.1).mp hw.2.2.2
      have hcd : channelCount R t d ω = 1 := by simpa only [hdc,ite_true] using hq d hd
      have hrd : 0 < channelRate R d.1 d.2 := by simpa only [hdc] using hr
      have hcountd : count t (ω (d.1,d.2,true)) = 1 := by
        simpa only [channelCount,clockCount,hrd,ite_true] using hcd
      have hle : n+1 ≤ count t (ω (d.1,d.2,true)) :=
        (le_count_iff (hg _) ht (n+1)).mpr (hn'.trans_le hw.2.2.1)
      rw [hcountd] at hle
      have hn0 : n=0 := by omega
      subst n
      have hsrc := congrArg Prod.fst hdc
      have hdir := congrArg Prod.snd hdc
      change e.2.site = c.1 at hsrc
      change e.2.direction = c.2 at hdir
      rw [hsrc,hdir] at hn'
      apply Prod.ext hn'.symm
      exact congrArg (fun p : Channel => (⟨p.1,p.2⟩ : FiniteArrows.Arrow)) hdc
    · have hzero : channelCount R t d ω = 0 := by simpa only [hdc,ite_false] using hq d hd
      exact False.elim (zero_count_no_arrow R t d ω hzero e.1 hw.2.1 hw.2.2.1 hw.2.2.2)
  have hevents : siteEvents R sites 0 t ω = [A] := by
    apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (by simp)
      (siteEvents_sorted _ _ _ _ _) (by simp)
    · intro e he
      exact ((mem_siteEvents_iff R sites 0 t ω e).mp he).2.2.2
    · intro e he
      have he' : e=A := List.mem_singleton.mp he
      subst e
      exact har
    · intro e
      simp only [List.mem_singleton]
      constructor
      · exact huniq e
      · intro he
        simpa only [he] using hA
  rw [DualInfiniteFlow.finite_eq_run_all,hevents]
  rfl

/-- Elementary finite-event expansion with an explicit residual event.
Its hypotheses will be supplied by the actual zero/one-ring clock events. -/
theorem finite_partition_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℤ) (hF : Measurable F)
    (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (v : I → ℤ) (hv : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A i → F ω = v i) (y : ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1-∑ i, μ.real (A i) ∧
      μ.real {ω | F ω = y} = (∑ i, if v i=y then μ.real (A i) else 0) + r := by
  let G : Set Ω := {ω | F ω=y}
  let C : Set Ω := ⋃ i, A i
  let r := μ.real (G \ C)
  have hG : MeasurableSet G := hF (measurableSet_singleton y)
  have hC : MeasurableSet C := MeasurableSet.iUnion hA
  have hci : μ.real C = ∑ i, μ.real (A i) := measureReal_iUnion_fintype hd hA
  have hint : μ.real (G ∩ C) = ∑ i, if v i=y then μ.real (A i) else 0 := by
    have hdi : Pairwise (fun i j => Disjoint (G ∩ A i) (G ∩ A j)) :=
      fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
    have he : G ∩ C = ⋃ i, G ∩ A i := inter_iUnion G A
    rw [he,measureReal_iUnion_fintype hdi (fun i => hG.inter (hA i))]
    apply Finset.sum_congr rfl
    intro i hi
    have he' : G ∩ A i =ᵐ[μ] if v i=y then A i else ∅ := by
      filter_upwards [hv i] with ω hω
      by_cases hiy : v i=y
      · simp only [hiy,ite_true,mem_inter_iff]
        apply propext
        exact ⟨And.right,fun ha => ⟨(hω ha).trans hiy,ha⟩⟩
      · simp only [hiy,ite_false,mem_empty_iff_false,mem_inter_iff]
        apply propext
        constructor
        · rintro ⟨hg,ha⟩
          exact hiy ((hω ha).symm.trans hg)
        · exact False.elim
    rw [measureReal_congr he']
    split_ifs <;> simp
  have hr : r ≤ 1-∑ i, μ.real (A i) := by
    have hsub : G \ C ⊆ Cᶜ := fun _ h => h.2
    have hm := measureReal_mono (μ := μ) hsub
    rw [measureReal_compl hC,probReal_univ,hci] at hm
    exact hm
  refine ⟨r,measureReal_nonneg,hr,?_⟩
  have he := measureReal_inter_add_sdiff (μ := μ) (s := G) hC
  rw [hint] at he
  exact he.symm

abbrev RingCase (sites : Finset ℤ) := Option {c : Channel // c ∈ channels sites}

def caseEvent (R : Rates) (sites : Finset ℤ) (t : ℝ) : RingCase sites → Set Sample
  | none => {ω | ZeroRings R sites t ω}
  | some c => {ω | OneRing R sites t c.1 ω}

def caseValue (sites : Finset ℤ) (x : ℤ) : RingCase sites → ℤ
  | none => x
  | some c => FiniteArrows.update ⟨c.1.1,c.1.2⟩ x

theorem caseEvent_measurable (R : Rates) (sites : Finset ℤ) (t : ℝ) (i : RingCase sites) :
    MeasurableSet (caseEvent R sites t i) := by
  cases i with
  | none =>
    simp only [caseEvent,ZeroRings,Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (channelCount_measurable R t c) measurable_const
  | some c =>
    simp only [caseEvent,OneRing,Set.ofPred_forall]
    exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (channelCount_measurable R t d) measurable_const

theorem caseEvent_disjoint (R : Rates) (sites : Finset ℤ) (t : ℝ) :
    Pairwise (fun i j : RingCase sites => Disjoint (caseEvent R sites t i) (caseEvent R sites t j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some d =>
      have h0 := hi d.1 d.2
      have h1 := hj d.1 d.2
      simp only [ite_true] at h1
      omega
  | some c =>
    cases j with
    | none =>
      have h0 := hj c.1 c.2
      have h1 := hi c.1 c.2
      simp only [ite_true] at h1
      omega
    | some d =>
      have hne : c.1 ≠ d.1 := by intro h; exact hij (congrArg some (Subtype.ext h))
      have hc := hi c.1 c.2
      have hd := hj c.1 c.2
      simp only [ite_true,hne,ite_false] at hc hd
      omega

theorem caseEvent_value (R : Rates) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) (x : ℤ)
    (i : RingCase sites) :
    ∀ᵐ ω ∂law R, ω ∈ caseEvent R sites t i → finite R sites 0 t x ω = caseValue sites x i := by
  cases i with
  | none => exact Filter.Eventually.of_forall fun ω hω => finite_zeroRings R sites t x ω hω
  | some c =>
    filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hg hω
    exact finite_oneRing R sites t ht c.1 c.2 ω hn hg hω x

def caseWeight (R : Rates) (sites : Finset ℤ) (t : ℝ) : RingCase sites → ℝ
  | none => Real.exp (-totalRate R sites*t)
  | some c => Real.exp (-totalRate R sites*t) * (channelRate R c.1.1 c.1.2*t)

def caseDerivative (R : Rates) (sites : Finset ℤ) : RingCase sites → ℝ
  | none => -totalRate R sites
  | some c => channelRate R c.1.1 c.1.2

theorem caseEvent_weight (E : BoundedPaths.Environment) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (i : RingCase sites) : (law E.rates).real (caseEvent E.rates sites t i) = caseWeight E.rates sites t i := by
  cases i with
  | none =>
    rw [measureReal_def,caseEvent,zeroRings_mass E sites t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  | some c =>
    rw [measureReal_def,caseEvent,oneRing_mass E sites t ht c.1 c.2,ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (channelRate_nonneg E _ _) ht)

theorem sum_caseWeight (R : Rates) (sites : Finset ℤ) (t : ℝ) :
    (∑ i : RingCase sites, caseWeight R sites t i) = Real.exp (-totalRate R sites*t)*(1+totalRate R sites*t) := by
  rw [Fintype.sum_option]
  simp only [caseWeight]
  rw [← Finset.mul_sum,← Finset.sum_mul]
  have hsum : (∑ c : {c : Channel // c ∈ channels sites}, channelRate R c.1.1 c.1.2) = totalRate R sites :=
    Finset.sum_coe_sort (channels sites) (fun c => channelRate R c.1 c.2)
  rw [hsum]
  ring

def leading (R : Rates) (sites : Finset ℤ) (t : ℝ) (x y : ℤ) : ℝ :=
  ∑ i : RingCase sites, if caseValue sites x i=y then caseWeight R sites t i else 0

def firstGenerator (R : Rates) (sites : Finset ℤ) (x y : ℤ) : ℝ :=
  ∑ i : RingCase sites, if caseValue sites x i=y then caseDerivative R sites i else 0

def remainderBound (R : Rates) (sites : Finset ℤ) (t : ℝ) : ℝ :=
  1-Real.exp (-totalRate R sites*t)*(1+totalRate R sites*t)

/-- Actual finite endpoint probability differs from its exact zero/one
arrow contribution by a nonnegative residual of at most the multi-ring mass. -/
theorem finite_probability_error (E : BoundedPaths.Environment) (sites : Finset ℤ)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ remainderBound E.rates sites t ∧
      (law E.rates).real {ω | finite E.rates sites 0 t x ω = y} = leading E.rates sites t x y + r := by
  obtain ⟨r,hr,hrb,he⟩ := finite_partition_error (law E.rates) (finite E.rates sites 0 t x)
    (finite_measurable E.rates sites 0 t x) (caseEvent E.rates sites t)
    (caseEvent_measurable E.rates sites t) (caseEvent_disjoint E.rates sites t)
    (caseValue sites x) (caseEvent_value E.rates sites t ht x) y
  simp_rw [caseEvent_weight E sites t ht] at hrb he
  rw [sum_caseWeight] at hrb
  exact ⟨r,hr,hrb,he⟩

theorem caseWeight_hasDerivAt_zero (R : Rates) (sites : Finset ℤ) (i : RingCase sites) :
    HasDerivAt (fun t => caseWeight R sites t i) (caseDerivative R sites i) 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-totalRate R sites*t)) (-totalRate R sites) 0 := by
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (HasDerivAt.const_mul (-totalRate R sites) (hasDerivAt_id (0 : ℝ))).exp
  cases i with
  | none => exact he
  | some c =>
    convert he.mul (HasDerivAt.const_mul (channelRate R c.1.1 c.1.2) (hasDerivAt_id (0 : ℝ))) using 1 <;>
      simp [caseWeight,caseDerivative]
    funext u
    rfl

theorem leading_hasDerivAt_zero (R : Rates) (sites : Finset ℤ) (x y : ℤ) :
    HasDerivAt (fun t => leading R sites t x y) (firstGenerator R sites x y) 0 := by
  apply HasDerivAt.fun_sum
  intro i hi
  by_cases h : caseValue sites x i=y
  · simpa only [h,ite_true] using caseWeight_hasDerivAt_zero R sites i
  · simpa only [h,ite_false] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem remainderBound_hasDerivAt_zero (R : Rates) (sites : Finset ℤ) :
    HasDerivAt (remainderBound R sites) 0 0 := by
  have he := caseWeight_hasDerivAt_zero R sites none
  have hl : HasDerivAt (fun t : ℝ => 1+totalRate R sites*t) (totalRate R sites) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (HasDerivAt.const_mul (totalRate R sites) (hasDerivAt_id (0 : ℝ))) using 1 <;> simp
    funext u
    rfl
  have hp := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (he.mul hl)
  convert hp using 1 <;> simp [caseWeight,caseDerivative]
  funext u
  simp [remainderBound]

/-- A zero-derivative bound on an actual error transfers a right derivative.
This is ordinary calculus, not a generator assumption on the graphical law. -/
theorem hasDerivWithinAt_of_error_bound (F L r : ℝ → ℝ) (d : ℝ)
    (hL : HasDerivAt L d 0) (hr : HasDerivAt r 0 0) (hr0 : r 0=0)
    (hF0 : F 0=L 0) (hbound : ∀ t, 0 ≤ t → ‖F t-L t‖ ≤ r t) :
    HasDerivWithinAt F d (Ici 0) 0 := by
  let e : ℝ → ℝ := fun t => F t-L t
  have he0 : e 0=0 := sub_eq_zero.mpr hF0
  have hEr : HasDerivWithinAt e 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto]
    have hrt := hasDerivWithinAt_iff_tendsto.mp (hr.hasDerivWithinAt (s := Ici 0))
    simp only [sub_zero,hr0,smul_zero] at hrt
    simp only [he0,sub_zero,smul_zero]
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun t => mul_nonneg (inv_nonneg.mpr (norm_nonneg t)) (norm_nonneg (e t))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hb : ‖e t‖ ≤ ‖r t‖ := (hbound t ht).trans (by simpa only [Real.norm_eq_abs] using le_abs_self (r t))
      exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg t))
    · exact hrt
  have hsum := hEr.add hL.hasDerivWithinAt
  convert hsum using 1
  · funext t
    simp [e]
  · simp

/-- The actual finite graphical transition has its explicit finite-arrow
generator as a right derivative at zero. -/
theorem finite_probability_hasDerivWithinAt_zero (E : BoundedPaths.Environment)
    (sites : Finset ℤ) (x y : ℤ) :
    HasDerivWithinAt (fun t => (law E.rates).real {ω | finite E.rates sites 0 t x ω=y})
      (firstGenerator E.rates sites x y) (Ici 0) 0 := by
  let F : ℝ → ℝ := fun t => (law E.rates).real {ω | finite E.rates sites 0 t x ω=y}
  apply hasDerivWithinAt_of_error_bound F (fun t => leading E.rates sites t x y)
    (remainderBound E.rates sites) (firstGenerator E.rates sites x y)
    (leading_hasDerivAt_zero E.rates sites x y) (remainderBound_hasDerivAt_zero E.rates sites)
  · simp [remainderBound]
  · obtain ⟨r,hr,hrb,he⟩ := finite_probability_error E sites 0 le_rfl x y
    have hrle : r ≤ 0 := by simpa [remainderBound] using hrb
    have hr0 : r=0 := le_antisymm hrle hr
    simpa only [hr0,add_zero] using he
  · intro t ht
    obtain ⟨r,hr,hrb,he⟩ := finite_probability_error E sites t ht x y
    change ‖(law E.rates).real {ω | finite E.rates sites 0 t x ω=y}-leading E.rates sites t x y‖ ≤ _
    rw [he]
    simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hr] using hrb

/-- Actual killed live-box matrix entries have the proved right generator. -/
theorem liveKernel_entry_hasDerivWithinAt_zero (E : BoundedPaths.Environment) (B : ℕ)
    (i j : Fin (2*B+1)) :
    HasDerivWithinAt (fun t => liveKernel E.rates B t i j)
      (firstGenerator E.rates (signedSites B) (boxSite B i) (boxSite B j)) (Ici 0) 0 := by
  have he : (fun t => liveKernel E.rates B t i j) =
      (fun t => (law E.rates).real {ω | finite E.rates (signedSites B) 0 t (boxSite B i) ω=boxSite B j}) := by
    funext t
    have h := transition_apply E.rates (signedSites B) t (boxSite B i) (measurableSet_singleton (boxSite B j))
    simpa only [liveKernel,liveMass,measureReal_def,mem_singleton_iff] using congrArg ENNReal.toReal h
  rw [he]
  exact finite_probability_hasDerivWithinAt_zero E (signedSites B) (boxSite B i) (boxSite B j)

def arrowGenerator (R : Rates) (sites : Finset ℤ) (x y : ℤ) : ℝ :=
  ∑ c ∈ channels sites, channelRate R c.1 c.2 *
    ((if FiniteArrows.update ⟨c.1,c.2⟩ x=y then 1 else 0) - (if x=y then 1 else 0))

theorem firstGenerator_eq_arrowGenerator (R : Rates) (sites : Finset ℤ) (x y : ℤ) :
    firstGenerator R sites x y = arrowGenerator R sites x y := by
  unfold firstGenerator
  rw [Fintype.sum_option]
  change ((if x=y then -totalRate R sites else 0) +
    ∑ c : {c : Channel // c ∈ channels sites}, if FiniteArrows.update ⟨c.1.1,c.1.2⟩ x=y then channelRate R c.1.1 c.1.2 else 0) = _
  rw [show (∑ c : {c : Channel // c ∈ channels sites},
      if FiniteArrows.update ⟨c.1.1,c.1.2⟩ x=y then channelRate R c.1.1 c.1.2 else 0) =
      ∑ c ∈ channels sites, if FiniteArrows.update ⟨c.1,c.2⟩ x=y then channelRate R c.1 c.2 else 0 from
    Finset.sum_coe_sort (channels sites)
      (fun c : Channel => if FiniteArrows.update ⟨c.1,c.2⟩ x=y then channelRate R c.1 c.2 else 0)]
  unfold arrowGenerator
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have he : (∑ c ∈ channels sites, channelRate R c.1 c.2 *
      (if FiniteArrows.update ⟨c.1,c.2⟩ x=y then 1 else 0)) =
      ∑ c ∈ channels sites, if FiniteArrows.update ⟨c.1,c.2⟩ x=y then channelRate R c.1 c.2 else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs <;> simp
  rw [he]
  by_cases hxy : x=y <;> simp [hxy,totalRate]
  ring

/-- Only the source site's two channels contribute to its generator;
all other finite-driver arrows are actual identity updates at that site. -/
theorem arrowGenerator_source (R : Rates) (sites : Finset ℤ) {x : ℤ} (hx : x ∈ sites) (y : ℤ) :
    arrowGenerator R sites x y =
      channelRate R x .right * ((if x+1=y then 1 else 0)-(if x=y then 1 else 0)) +
      channelRate R x .left * ((if x-1=y then 1 else 0)-(if x=y then 1 else 0)) := by
  unfold arrowGenerator channels
  rw [Finset.sum_product]
  have he := Finset.sum_eq_single (s := sites) (f := fun z : ℤ =>
    ∑ d : Direction, channelRate R z d *
      ((if FiniteArrows.update ⟨z,d⟩ x=y then 1 else 0)-(if x=y then 1 else 0))) x
    (by intro z hz hzx; simp [FiniteArrows.update,Ne.symm hzx]) (by intro h; exact False.elim (h hx))
  rw [he]
  have hdir : (Finset.univ : Finset Direction) = {.right,.left} := by
    ext d
    cases d <;> simp
  rw [hdir]
  simp [FiniteArrows.update]

private theorem birthDeath_delta_formula (b d : ℝ) (x y : ℤ) :
    b*((if x+1=y then 1 else 0)-(if x=y then 1 else 0)) +
      d*((if x-1=y then 1 else 0)-(if x=y then 1 else 0)) =
      if y=x then -(b+d) else if y=x+1 then b else if y=x-1 then d else 0 := by
  by_cases he : y=x
  · subst y
    have hp : x+1 ≠ x := by omega
    have hm : x-1 ≠ x := by omega
    simp [hp,hm]
    ring
  · by_cases hp : y=x+1
    · subst y
      have hm : x-1 ≠ x+1 := by omega
      simp [Ne.symm he,hm]
    · by_cases hm : y=x-1
      · subst y
        simp [he,Ne.symm he,hp,Ne.symm hp]
      · simp [he,Ne.symm he,hp,Ne.symm hp,hm,Ne.symm hm]

                                                                     
                                                                                
theorem firstGenerator_eq_source (E : BoundedPaths.Environment) (sites : Finset ℤ)
    {x : ℤ} (hx : x ∈ sites) (y : ℤ) :
    firstGenerator E.rates sites x y = KM.generator E.rates false x y := by
  rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source E.rates sites hx,birthDeath_delta_formula]
  by_cases hx0 : 0 ≤ x
  · have hlx : InLattice E.rates.lattice x := Or.inr hx0
    by_cases hy0 : 0 ≤ y
    · have hly : InLattice E.rates.lattice y := Or.inr hy0
      simp [channelRate,hlx,KM.generator,activeRates,hly]
    · have hly : ¬ InLattice E.rates.lattice y := by simpa [InLattice,E.halfLine] using hy0
      have hxy : y ≠ x := by omega
      have hr : y ≠ x+1 := by omega
      by_cases hxzero : x=0
      · subst x
        have hr' : y ≠ (1 : ℤ) := by omega
        simp [channelRate,hlx,KM.generator,hly,hxy,hr',E.positive.2.2 E.halfLine]
      · have hl : y ≠ x-1 := by omega
        simp [hlx,KM.generator,hly,hxy,hr,hl]
  · have hlx : ¬ InLattice E.rates.lattice x := by simpa [InLattice,E.halfLine] using hx0
    simp [channelRate,hlx,KM.generator]

/-- The actual killed live-box kernel has the source generator as a
right derivative at zero, without a generator identification premise. -/
theorem liveKernel_entry_source_derivative (E : BoundedPaths.Environment) (B : ℕ)
    (i j : Fin (2*B+1)) :
    HasDerivWithinAt (fun t => liveKernel E.rates B t i j)
      (KM.boxGenerator E.rates false B i j) (Ici 0) 0 := by
  have h := liveKernel_entry_hasDerivWithinAt_zero E B i j
  rw [firstGenerator_eq_source E (signedSites B) (boxSite_mem B i)] at h
  exact h

open scoped Matrix.Norms.Operator

/-- Deterministic endpoint matrix of one zero/one-ring case. -/
def caseMatrix (B : ℕ) (c : RingCase (signedSites B)) : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ :=
  fun i j => if caseValue (signedSites B) (boxSite B i) c=boxSite B j then 1 else 0

def leadingMatrix (R : Rates) (B : ℕ) (t : ℝ) : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ :=
  ∑ c : RingCase (signedSites B), caseWeight R (signedSites B) t c • caseMatrix B c

theorem leadingMatrix_apply (R : Rates) (B : ℕ) (t : ℝ) (i j : Fin (2*B+1)) :
    leadingMatrix R B t i j = leading R (signedSites B) t (boxSite B i) (boxSite B j) := by
  simp only [leadingMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,caseMatrix,leading]
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> simp

theorem leadingMatrix_hasDerivAt_zero (E : BoundedPaths.Environment) (B : ℕ) :
    HasDerivAt (leadingMatrix E.rates B) (KM.boxGenerator E.rates false B) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun c hc =>
    (caseWeight_hasDerivAt_zero E.rates (signedSites B) c).smul_const (caseMatrix B c))
  have he : (∑ c : RingCase (signedSites B), caseDerivative E.rates (signedSites B) c • caseMatrix B c) =
      KM.boxGenerator E.rates false B := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,caseMatrix]
    have hh : (∑ c : RingCase (signedSites B), caseDerivative E.rates (signedSites B) c *
        (if caseValue (signedSites B) (boxSite B i) c=boxSite B j then 1 else 0)) =
        firstGenerator E.rates (signedSites B) (boxSite B i) (boxSite B j) := by
      apply Finset.sum_congr rfl
      intro c hc
      split_ifs <;> simp
    rw [hh,firstGenerator_eq_source E (signedSites B) (boxSite_mem B i)]
    rfl
  rw [he] at h
  exact h

/-- Uniform entry bounds control the operator norm of a finite matrix. -/
theorem matrix_norm_le_card_mul {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hM : ∀ i j, ‖M i j‖ ≤ r) : ‖M‖ ≤ Fintype.card S*r := by
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : S) : ((∑ j : S, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ Fintype.card S*r := by
    rw [NNReal.coe_sum]
    calc
      _ ≤ ∑ _j : S, r := by
        apply Finset.sum_le_sum
        intro j hj
        exact hM i j
      _ = _ := by simp
  have hs : (Finset.univ.sup fun i : S => ∑ j : S, ‖M i j‖₊) ≤
      Real.toNNReal (Fintype.card S*r) := by
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hr)]
    exact hrow i
  have hsc : ((Finset.univ.sup fun i : S => ∑ j : S, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
      (Real.toNNReal (Fintype.card S*r) : ℝ) := by exact_mod_cast hs
  simpa only [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hr)] using hsc

/-- Norm-valued version of the proved zero-error derivative transfer. -/
theorem hasDerivWithinAt_of_norm_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F L : ℝ → V) (r : ℝ → ℝ) (d : V)
    (hL : HasDerivAt L d 0) (hr : HasDerivAt r 0 0) (hr0 : r 0=0)
    (hF0 : F 0=L 0) (hbound : ∀ t, 0 ≤ t → ‖F t-L t‖ ≤ r t) :
    HasDerivWithinAt F d (Ici 0) 0 := by
  let e : ℝ → V := fun t => F t-L t
  have he0 : e 0=0 := sub_eq_zero.mpr hF0
  have hEr : HasDerivWithinAt e 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto]
    have hrt := hasDerivWithinAt_iff_tendsto.mp (hr.hasDerivWithinAt (s := Ici 0))
    simp only [sub_zero,hr0,smul_zero] at hrt
    simp only [he0,sub_zero,smul_zero]
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun t => mul_nonneg (inv_nonneg.mpr (norm_nonneg t)) (norm_nonneg (e t))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hb : ‖e t‖ ≤ ‖r t‖ := (hbound t ht).trans (by simpa only [Real.norm_eq_abs] using le_abs_self (r t))
      exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg t))
    · exact hrt
  have hsum := hEr.add hL.hasDerivWithinAt
  convert hsum using 1
  · funext t
    simp [e]
  · simp

theorem liveKernel_eq_probability (R : Rates) (B : ℕ) (t : ℝ) (i j : Fin (2*B+1)) :
    liveKernel R B t i j = (law R).real {ω | finite R (signedSites B) 0 t (boxSite B i) ω=boxSite B j} := by
  have h := transition_apply R (signedSites B) t (boxSite B i) (measurableSet_singleton (boxSite B j))
  simpa only [liveKernel,liveMass,measureReal_def,mem_singleton_iff] using congrArg ENNReal.toReal h

theorem liveKernel_norm_error (E : BoundedPaths.Environment) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖liveKernel E.rates B t-leadingMatrix E.rates B t‖ ≤
      Fintype.card (Fin (2*B+1))*remainderBound E.rates (signedSites B) t := by
  have hr : 0 ≤ remainderBound E.rates (signedSites B) t := by
    obtain ⟨r,hr,hrb,_⟩ := finite_probability_error E (signedSites B) t ht 0 0
    exact hr.trans hrb
  apply matrix_norm_le_card_mul _ _ hr
  intro i j
  simp only [Matrix.sub_apply,leadingMatrix_apply,liveKernel_eq_probability]
  obtain ⟨r,hr,hrb,he⟩ := finite_probability_error E (signedSites B) t ht (boxSite B i) (boxSite B j)
  rw [he]
  simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hr] using hrb

/-- The actual finite killed transition matrix has the source generator
as its operator-norm right derivative at zero. -/
theorem liveKernel_hasDerivWithinAt_zero (E : BoundedPaths.Environment) (B : ℕ) :
    HasDerivWithinAt (liveKernel E.rates B) (KM.boxGenerator E.rates false B) (Ici 0) 0 := by
  let c := (Fintype.card (Fin (2*B+1)) : ℝ)
  have hr : HasDerivAt (fun t => c*remainderBound E.rates (signedSites B) t) 0 0 := by
    simpa only [mul_zero] using HasDerivAt.const_mul c (remainderBound_hasDerivAt_zero E.rates (signedSites B))
  apply hasDerivWithinAt_of_norm_error (liveKernel E.rates B) (leadingMatrix E.rates B)
    (fun t => c*remainderBound E.rates (signedSites B) t) (KM.boxGenerator E.rates false B)
    (leadingMatrix_hasDerivAt_zero E B) hr
  · simp [remainderBound]
  · have h := liveKernel_norm_error E B 0 le_rfl
    have he : ‖liveKernel E.rates B 0-leadingMatrix E.rates B 0‖ = 0 :=
      le_antisymm (by simpa [remainderBound] using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · exact liveKernel_norm_error E B

/-- Finite live rows have mass at most one: exits are absorbed outside. -/
theorem liveKernel_row_sum_le_one (R : Rates) (B : ℕ) (t : ℝ) (i : Fin (2*B+1)) :
    (∑ j : Fin (2*B+1), liveKernel R B t i j) ≤ 1 := by
  let μ := FiniteGraphicalLaw.transition R (signedSites B) t (boxSite B i)
  have hd : Pairwise (fun j k : Fin (2*B+1) => Disjoint ({boxSite B j} : Set ℤ) {boxSite B k}) := by
    intro j k hjk
    exact disjoint_singleton.mpr (fun he => hjk (boxSite_injective B he))
  change (∑ j : Fin (2*B+1), μ.real {boxSite B j}) ≤ 1
  rw [← measureReal_iUnion_fintype hd (fun j => measurableSet_singleton (boxSite B j))]
  exact (measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ

/-- The actual killed finite transition is a contraction in the matrix
operator norm, obtained from its actual subprobability rows. -/
theorem liveKernel_norm_le_one (R : Rates) (B : ℕ) (t : ℝ) : ‖liveKernel R B t‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun i : Fin (2*B+1) => ∑ j : Fin (2*B+1), ‖liveKernel R B t i j‖₊) ≤ (1 : ℝ≥0) := by
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum,coe_nnnorm,NNReal.coe_one]
    have hn (j : Fin (2*B+1)) : ‖liveKernel R B t i j‖ = liveKernel R B t i j :=
      Real.norm_of_nonneg (liveKernel_nonneg R B t i j)
    simp_rw [hn]
    exact liveKernel_row_sum_le_one R B t i
  exact_mod_cast hs

theorem liveKernel_comp_real (R : Rates) (B : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    liveKernel R B (s+t)=liveKernel R B s*liveKernel R B t :=
  liveKernel_comp R B ⟨s,hs⟩ ⟨t,ht⟩

/-- Actual finite graphical transition matrices are norm continuous on
the nonnegative time domain, using only their actual CK and contraction. -/
theorem liveKernel_continuousOn (E : BoundedPaths.Environment) (B : ℕ) :
    ContinuousOn (liveKernel E.rates B) (Ici 0) := by
  exact ContractiveSemigroupContinuity.continuousOn_of_right_zero (liveKernel E.rates B)
    (liveKernel_zero E.rates B) (liveKernel_comp_real E.rates B)
    (fun t _ => liveKernel_norm_le_one E.rates B t)
    (liveKernel_hasDerivWithinAt_zero E B).continuousWithinAt

                                                                        
                                                                   
                                                  
theorem liveKernel_eq_source_exp (E : BoundedPaths.Environment) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    liveKernel E.rates B t = NormedSpace.exp (t • KM.boxGenerator E.rates false B) := by
  exact BanachSemigroupUniqueness.eq_exp_of_right_semigroup (liveKernel E.rates B)
    (KM.boxGenerator E.rates false B) (liveKernel_zero E.rates B)
    (liveKernel_continuousOn E B) (liveKernel_comp_real E.rates B)
    (liveKernel_hasDerivWithinAt_zero E B) t ht

                                                                     
                                                                    
theorem finiteTransition_eq_actual_finite_probability
    (E : BoundedPaths.Environment) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (i j : Fin (2*B+1)) :
    KM.finiteTransition E.rates false B t (boxSite B i) (boxSite B j) =
      (law E.rates).real {ω | finite E.rates (signedSites B) 0 t (boxSite B i) ω=boxSite B j} := by
  rw [← liveKernel_eq_probability]
  rw [liveKernel_eq_source_exp E B t ht]
  have hi (a : Fin (2*B+1)) : boxSite B a=boxSite B i ↔ a=i :=
    (boxSite_injective B).eq_iff
  have hj (a : Fin (2*B+1)) : boxSite B a=boxSite B j ↔ a=j :=
    (boxSite_injective B).eq_iff
  simp [KM.finiteTransition,hi,hj,ite_and]

end KM.Graphical.FiniteGraphicalExpansion
