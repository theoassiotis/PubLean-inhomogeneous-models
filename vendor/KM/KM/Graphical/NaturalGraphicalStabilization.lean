module
public import KM.Graphical.FiniteLyapunov
public import KM.BoundedRateLocalization
public import Mathlib.MeasureTheory.Integral.Indicator
/-! Finite-driver localization from actual surviving paths, followed by
fixed nonnegative-start stabilization for natural half-line rates. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalGraphicalStabilization
open FiniteArrows FiniteFlow InfiniteFlow FiniteGraphicalLaw FiniteLyapunov

theorem run_filter_of_filtered_prefixes (A : List Arrow) (sites : Finset ℤ) (x : ℤ)
    (h : ∀ n, run (((A.take n).filter (fun a => decide (a.site ∈ sites)))) x ∈ sites) :
    run A x=run (A.filter (fun a => decide (a.site ∈ sites))) x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih =>
    have hx : x ∈ sites := by simpa using h 0
    by_cases ha : a.site ∈ sites
    · simp only [List.filter_cons,ha,decide_true,↓reduceIte,run_cons]
      apply ih
      intro n
      simpa only [List.take_succ_cons,List.filter_cons,ha,decide_true,↓reduceIte,run_cons] using h (n+1)
    · have hfix : update a x=x := by
        have hne : x ≠ a.site := fun he => ha (he ▸ hx)
        simp [update,hne]
      simp only [List.filter_cons,ha,decide_false,Bool.false_eq_true,↓reduceIte,run_cons,hfix]
      apply ih
      intro n
      simpa only [List.take_succ_cons,List.filter_cons,ha,decide_false,Bool.false_eq_true,↓reduceIte] using h (n+1)

/-- Every prefix of a strictly chronological finite list is realized by
an actual real-time cut, including the empty and complete prefixes. -/
theorem prefix_realized (A : List TimedArrow) (hA : A.Pairwise (fun a b => a.1 < b.1))
    (s t : ℝ) (hst : s ≤ t) (hlo : ∀ a ∈ A, s < a.1) (hhi : ∀ a ∈ A, a.1 ≤ t) (n : ℕ) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ A.take n=A.filter (fun a => decide (a.1 ≤ u)) := by
  induction A generalizing s n with
  | nil => exact ⟨s,le_rfl,hst,by simp⟩
  | cons a A ih =>
    have hpair := List.pairwise_cons.mp hA
    cases n with
    | zero =>
      refine ⟨s,le_rfl,hst,?_⟩
      simp only [List.take_zero]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      simpa using not_le_of_gt (hlo b hb)
    | succ n =>
      obtain ⟨u,hu,hut,he⟩ := ih hpair.2 a.1 (hhi a List.mem_cons_self) hpair.1
        (fun b hb => hhi b (List.mem_cons_of_mem a hb)) n
      refine ⟨u,(hlo a List.mem_cons_self).le.trans hu,hut,?_⟩
      simp only [List.take_succ_cons,List.filter_cons,hu,decide_true,↓reduceIte,he]

/-- No simultaneous actual arrows makes the finite chronology strict. -/
theorem siteEvents_strict {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    (sites : Finset ℤ) (s t : ℝ) :
    (siteEvents R sites s t ω).Pairwise (fun a b => a.1 < b.1) := by
  apply List.Pairwise.imp_of_mem ?_ ((siteEvents_sorted R sites s t ω).and
    (List.nodup_iff_pairwise_ne.mp (siteEvents_nodup R sites s t ω)))
  intro a b ha hb hab
  by_contra hlt
  have ht : a.1=b.1 := le_antisymm hab.1 (not_lt.mp hlt)
  have he := hn a.2.site a.2.direction b.2.site b.2.direction a.1
    ((mem_siteEvents_iff R sites s t ω a).mp ha).2.2.2
    (ht ▸ ((mem_siteEvents_iff R sites s t ω b).mp hb).2.2.2)
  apply hab.2
  apply Prod.ext ht
  rcases a with ⟨_,⟨_,_⟩⟩
  rcases b with ⟨_,⟨_,_⟩⟩
  exact congrArg₂ Arrow.mk he.1 he.2

/-- A surviving smaller-driver trajectory makes every larger-only arrow
irrelevant. This uses actual path values, without quiet-channel barriers. -/
theorem finite_congr_of_stays {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    {small large : Finset ℤ} (hsub : small ⊆ large) (s t : ℝ) (hst : s ≤ t) (x : ℤ)
    (hstay : ∀ u, s ≤ u → u ≤ t → finite R small s u x ω ∈ small) :
    finite R large s t x ω=finite R small s t x ω := by
  let A := siteEvents R large s t ω
  have hf : A.filter (fun a => decide (a.2.site ∈ small))=siteEvents R small s t ω := by
    rw [← siteEvents_restrict hn hsub le_rfl le_rfl]
    apply List.filter_congr
    intro a ha
    have hw := (mem_siteEvents_iff R large s t ω a).mp ha
    simp only [hw.2.1,hw.2.2.1,and_true]
  rw [finite_eq_run hn,finite_eq_run hn,← hf]
  have hmap : (A.map Prod.snd).filter (fun a : Arrow => decide (a.site ∈ small)) =
      (A.filter (fun a => decide (a.2.site ∈ small))).map Prod.snd := List.filter_map
  change run (A.map Prod.snd) x=run ((A.filter (fun a => decide (a.2.site ∈ small))).map Prod.snd) x
  rw [← hmap]
  apply run_filter_of_filtered_prefixes
  intro n
  obtain ⟨u,hsu,hut,he⟩ := prefix_realized A (siteEvents_strict hn large s t) s t hst
    (fun a ha => ((mem_siteEvents_iff R large s t ω a).mp ha).2.1)
    (fun a ha => ((mem_siteEvents_iff R large s t ω a).mp ha).2.2.1) n
  have hsmall : (A.take n).filter (fun a => decide (a.2.site ∈ small))=siteEvents R small s u ω := by
    rw [he,List.filter_filter,← siteEvents_restrict hn hsub le_rfl hut]
    apply List.filter_congr
    intro a ha
    have hw := (mem_siteEvents_iff R large s t ω a).mp ha
    simp [hw.2.1]
  rw [← List.map_take,List.filter_map]
  change run (((A.take n).filter (fun a => decide (a.2.site ∈ small))).map Prod.snd) x ∈ small
  rw [hsmall,← finite_eq_run hn]
  exact hstay u hsu hut

/-- A live finite endpoint supplies localization of the whole bounded
trajectory in every larger source driver. -/
theorem finite_congr_of_survival {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    {small large : Finset ℤ} (hsub : small ⊆ large) (t : ℝ) (ht : 0 ≤ t) (x : ℤ)
    (hsurv : finite R small 0 t x ω ∈ small) :
    ∀ u, 0 ≤ u → u ≤ t → finite R large 0 u x ω=finite R small 0 u x ω := by
  have hstay := (finite_survival_iff_stays hn small x t ht).mp hsurv
  intro u hu hut
  exact finite_congr_of_stays hn hsub 0 u hu x (fun v hv hvu => hstay v hv (hvu.trans hut))

def Localized (R : Rates) (T : ℝ) (n : ℕ) (ω : Sample) : Prop :=
  ∃ B : ℕ, n ≤ B ∧ finite R (box B) 0 T n ω ∈ box B

theorem measurableSet_localized (R : Rates) (T : ℝ) (n : ℕ) :
    MeasurableSet {ω | Localized R T n ω} := by
  simp only [Localized,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro B
  by_cases h : n ≤ B
  · have he : {ω | n ≤ B ∧ finite R (box B) 0 T n ω ∈ box B} =
        {ω | finite R (box B) 0 T n ω ∈ box B} := by ext ω; simp [h]
    rw [he]
    exact (finite_measurable R (box B) 0 T n) (Finset.measurableSet (box B))
  · have he : {ω | n ≤ B ∧ finite R (box B) 0 T n ω ∈ box B}=∅ := by ext ω; simp [h]
    rw [he]
    exact MeasurableSet.empty

/-- The literal natural-boundary condition supplies an actual surviving
finite driver almost surely; no static empty-channel event is assumed. -/
theorem ae_localized (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law R, Localized R T n ω := by
  have he (B : ℕ) (hB : n ≤ B) :
      survival R B T n ≤ (law R).real {ω | Localized R T n ω} := by
    rw [survival_eq_live_probability]
    simp only [boxSite_naturalLabel,Nat.min_eq_left hB]
    exact measureReal_mono (μ := law R) (fun ω hω => ⟨B,hB,hω⟩) (measure_ne_top _ _)
  have hge : 1 ≤ (law R).real {ω | Localized R T n ω} :=
    le_of_tendsto (survival_tendsto_one R hR hL hN T hT n)
      (eventually_atTop.mpr ⟨n,fun B hB => he B hB⟩)
  have hprob : (law R).real {ω | Localized R T n ω}=1 := by
    apply le_antisymm _ hge
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply (ae_iff_measure_eq (measurableSet_localized R T n).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hprob

/-- Actual bounded-horizon stabilization, uniform in every observation
time, for one fixed natural initial site. -/
theorem ae_horizon_stabilization (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law R, ∃ B : ℕ, n ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T → finite R (box N) 0 u n ω=finite R (box B) 0 u n ω) ∧
      (∀ u, 0 ≤ u → u ≤ T → flow R 0 u n ω=finite R (box B) 0 u n ω) := by
  filter_upwards [ae_noSimultaneous R,ae_localized R hR hL hN T hT n] with ω hn hω
  obtain ⟨B,hnB,hB⟩ := hω
  have hstab (N : ℕ) (hN : B ≤ N) :
      ∀ u, 0 ≤ u → u ≤ T → finite R (box N) 0 u n ω=finite R (box B) 0 u n ω := by
    apply finite_congr_of_survival hn (t := T) (x := (n : ℤ)) _ hT hB
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  refine ⟨B,hnB,hstab,?_⟩
  intro u hu huT
  exact flow_eq_of_eventually ⟨B,fun N hN => hstab N hN u hu huT⟩

/-- The total definition is the unchanged initial value before its start. -/
theorem finite_before (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ht : t ≤ s) (x : ℤ) (ω : Sample) :
    finite R sites s t x ω=x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  have he : siteEvents R sites s t ω=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hw := (mem_siteEvents_iff R sites s t ω a).mp ha
    exact (not_lt_of_ge (hw.2.2.1.trans ht)) hw.2.1
  rw [he]
  rfl

theorem flow_before (R : Rates) (s t : ℝ) (ht : t ≤ s) (x : ℤ) (ω : Sample) :
    flow R s t x ω=x :=
  flow_eq_of_eventually ⟨0,fun N _ => finite_before R (box N) s t ht x ω⟩

/-- Forward local finiteness for every natural initial site and every
integer horizon. It asserts no static quiet-channel barrier condition. -/
def ForwardGood (R : Rates) (ω : Sample) : Prop := NoSimultaneous R ω ∧
  ∀ n K : ℕ, ∃ B : ℕ, ∀ u, 0 ≤ u → u ≤ (K : ℝ) →
    flow R 0 u n ω=finite R (box B) 0 u n ω

theorem ae_forwardGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, ForwardGood R ω := by
  have ha : ∀ᵐ ω ∂law R, ∀ n K : ℕ, ∃ B : ℕ, n ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ (K : ℝ) → finite R (box N) 0 u n ω=finite R (box B) 0 u n ω) ∧
      (∀ u, 0 ≤ u → u ≤ (K : ℝ) → flow R 0 u n ω=finite R (box B) 0 u n ω) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun K =>
      ae_horizon_stabilization R hR hL hN K (Nat.cast_nonneg _) n
  filter_upwards [ae_noSimultaneous R,ha] with ω hn hω
  refine ⟨hn,?_⟩
  intro n K
  obtain ⟨B,_,_,hB⟩ := hω n K
  exact ⟨B,hB⟩

theorem forward_flow_locally_finite {R : Rates} {ω : Sample} (hg : ForwardGood R ω)
    (n : ℕ) (t : ℝ) : ∃ (sites : Finset ℤ) (T : ℝ), ∀ᶠ v in 𝓝 t,
      flow R 0 v n ω=siteFlow R sites 0 T 0 v n ω := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (t+1) 0)
  obtain ⟨B,hB⟩ := hg.2 n K
  refine ⟨box B,K,?_⟩
  filter_upwards [Iio_mem_nhds (show t < (K : ℝ) by have := (le_max_left (t+1) 0).trans_lt hK; linarith)] with v hv
  have he : flow R 0 v n ω=finite R (box B) 0 v n ω := by
    by_cases hv0 : 0 ≤ v
    · exact hB v hv0 hv.le
    · rw [flow_before R 0 v (not_le.mp hv0).le n ω,finite_before R (box B) 0 v (not_le.mp hv0).le n ω]
  rw [he,finite_eq_run hg.1,siteFlow_eq_run hg.1 (box B) le_rfl hv.le]

/-- For each natural initial site the actual total graphical trajectory
is càdlàg, simultaneously for all real observation times. -/
theorem forward_flow_isCadlag {R : Rates} {ω : Sample} (hg : ForwardGood R ω) (n : ℕ) :
    IsCadlag (fun t => flow R 0 t n ω) := by
  constructor
  · intro t
    obtain ⟨sites,T,he⟩ := forward_flow_locally_finite hg n t
    have hc := (siteFlow_isCadlag R sites 0 T 0 n ω).isRightContinuous t
    change Tendsto (fun v => flow R 0 v n ω) (𝓝[>] t) (𝓝 (flow R 0 t n ω))
    rw [he.self_of_nhds]
    have he' : (fun v => siteFlow R sites 0 T 0 v n ω) =ᶠ[𝓝[>] t] (fun v => flow R 0 v n ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact hc.congr' he' 
  · intro t
    obtain ⟨sites,T,he⟩ := forward_flow_locally_finite hg n t
    obtain ⟨z,hz⟩ := (siteFlow_isCadlag R sites 0 T 0 n ω).tendsto_nhdsLT t
    have he' : (fun v => siteFlow R sites 0 T 0 v n ω) =ᶠ[𝓝[<] t] (fun v => flow R 0 v n ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact ⟨z,hz.congr' he'⟩

theorem ae_forward_paths_cadlag (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) :
    ∀ᵐ ω ∂law R, ∀ n : ℕ, IsCadlag (fun t => flow R 0 t n ω) := by
  filter_upwards [ae_forwardGood R hR hL hN] with ω hω
  exact forward_flow_isCadlag hω

/-- Exact finite source endpoint law once both natural labels are live. -/
theorem finiteTransition_endpoint_mass (R : Rates) (hR : PositiveRates R)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    ENNReal.ofReal (KM.finiteTransition R false B t n m)=
      law R {ω | finite R (box B) 0 t n ω=(m : ℤ)} := by
  have h := FiniteGraphicalGeneral.finiteTransition_eq_actual_finite_probability R hR B t ht
    (naturalLabel B n) (naturalLabel B m)
  simp only [boxSite_naturalLabel,Nat.min_eq_left hn,Nat.min_eq_left hm] at h
  rw [h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- The existing total graphical flow has the literal source minimal
endpoint law for unbounded natural reflecting half-line rates. -/
theorem flow_endpoint_eq_transitionMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law R {ω | flow R 0 t n ω=(m : ℤ)} =
      KM.transitionMass R false t ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨m,Or.inr (Nat.cast_nonneg m)⟩ := by
  let A : Set Sample := {ω | flow R 0 t n ω=(m : ℤ)}
  let As : ℕ → Set Sample := fun B => {ω | finite R (box B) 0 t n ω=(m : ℤ)}
  have hA : MeasurableSet A := (flow_measurable R 0 t n) (measurableSet_singleton (m : ℤ))
  have hAs (B : ℕ) : MeasurableSet (As B) :=
    (finite_measurable R (box B) 0 t n) (measurableSet_singleton (m : ℤ))
  have hae : ∀ᵐ ω ∂law R, ∀ᶠ B : ℕ in atTop, ω ∈ As B ↔ ω ∈ A := by
    filter_upwards [ae_horizon_stabilization R hR hL hN t ht n] with ω hω
    obtain ⟨B,_,hstab,hflow⟩ := hω
    filter_upwards [eventually_ge_atTop B] with N hN
    change finite R (box N) 0 t n ω=(m : ℤ) ↔ flow R 0 t n ω=(m : ℤ)
    rw [hstab N hN t ht le_rfl,hflow t ht le_rfl]
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAs hae
  have he : (fun B : ℕ => ENNReal.ofReal (KM.finiteTransition R false B t n m)) =ᶠ[atTop]
      (fun B => law R (As B)) := by
    filter_upwards [eventually_ge_atTop (max n m)] with B hB
    exact finiteTransition_endpoint_mass R hR B t ht n m ((le_max_left n m).trans hB) ((le_max_right n m).trans hB)
  have hsource := tendsto_atTop_iSup (BoundedRateLocalization.finiteTransition_mass_monotone hR hL false t ht n m)
  have hactual := hlim.congr' he.symm
  exact (tendsto_nhds_unique hactual hsource)

/-- The same actual finite localization holds after each fixed
nonnegative deterministic start, by the proved residual clock law. -/
theorem ae_shifted_horizon_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law R, ∃ B : ℕ, n ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T → finite R (box N) s (s+u) n ω=finite R (box B) s (s+u) n ω) ∧
      (∀ u, 0 ≤ u → u ≤ T → flow R s (s+u) n ω=finite R (box B) s (s+u) n ω) ∧
      (∀ u, 0 ≤ u → u ≤ T → flow R s (s+u) n ω=flow R 0 u n (FlowShift.futureSample s ω)) := by
  have hshift : ∀ᵐ ω ∂law R, ∃ B : ℕ, n ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T → finite R (box N) 0 u n (FlowShift.futureSample s ω)=finite R (box B) 0 u n (FlowShift.futureSample s ω)) ∧
      (∀ u, 0 ≤ u → u ≤ T → flow R 0 u n (FlowShift.futureSample s ω)=finite R (box B) 0 u n (FlowShift.futureSample s ω)) := by
    have h0 := ae_horizon_stabilization R hR hL hN T hT n
    rw [← FlowShift.map_futureSample R hs] at h0
    exact ae_of_ae_map (FlowShift.futureSample_measurable s).aemeasurable h0
  filter_upwards [hshift,ae_noSimultaneous R,ae_all_good R] with ω hω hn hg
  obtain ⟨B,hnB,hstab,hflow⟩ := hω
  have he (N : ℕ) (u : ℝ) : finite R (box N) 0 u n (FlowShift.futureSample s ω)=finite R (box N) s (s+u) n ω := by
    simpa only [add_zero] using FlowShift.finite_translation (s := s) (a := 0) (b := u) hs le_rfl hg hn (box N) n
  have hstab' (N : ℕ) (hNB : B ≤ N) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
      finite R (box N) s (s+u) n ω=finite R (box B) s (s+u) n ω := by
    rw [← he N u,← he B u]
    exact hstab N hNB u hu huT
  have hflow' (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
      flow R s (s+u) n ω=finite R (box B) s (s+u) n ω :=
    flow_eq_of_eventually ⟨B,fun N hNB => hstab' N hNB u hu huT⟩
  refine ⟨B,hnB,hstab',hflow',?_⟩
  intro u hu huT
  rw [hflow' u hu huT,hflow u hu huT,he B u]

/-- Actual graphical minimal-kernel marginals hold from every fixed
nonnegative deterministic start. This is not a simultaneous all-start flow
regularity assertion. -/
theorem shifted_flow_endpoint_eq_transitionMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n m : ℕ) :
    law R {ω | flow R s (s+t) n ω=(m : ℤ)} =
      KM.transitionMass R false t ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨m,Or.inr (Nat.cast_nonneg m)⟩ := by
  have he : (fun ω => flow R s (s+t) n ω) =ᵐ[law R]
      (fun ω => flow R 0 t n (FlowShift.futureSample s ω)) := by
    filter_upwards [ae_shifted_horizon_stabilization R hR hL hN s t hs ht n] with ω hω
    obtain ⟨B,_,_,_,hB⟩ := hω
    exact hB t ht le_rfl
  have hset : {ω | flow R s (s+t) n ω=(m : ℤ)} =ᵐ[law R]
      FlowShift.futureSample s ⁻¹' {ω | flow R 0 t n ω=(m : ℤ)} := by
    filter_upwards [he] with ω hω
    exact congrArg (fun z : ℤ => z=(m : ℤ)) hω
  rw [measure_congr hset]
  have hp : MeasurePreserving (FlowShift.futureSample s) (law R) (law R) :=
    ⟨FlowShift.futureSample_measurable s,FlowShift.map_futureSample R hs⟩
  have hm := hp.measure_preimage ((flow_measurable R 0 t n) (measurableSet_singleton (m : ℤ))).nullMeasurableSet
  exact hm.trans (flow_endpoint_eq_transitionMass R hR hL hN t ht n m)

end KM.Graphical.NaturalGraphicalStabilization
