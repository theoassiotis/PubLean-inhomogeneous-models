module
public import KM.Graphical.NaturalFlowStationarity
/-! One common sample event supports all nonnegative real starting times
of the actual natural reflecting half-line flow. Countably many rational
starts suffice, because local arrow finiteness gives a quiet right interval
at each newly chosen initial site. No spatial properness or negative-start
assertion is made. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalNonnegativeFlow
open FiniteArrows FiniteFlow InfiniteFlow NaturalGraphicalStabilization

/-- Every site has an outgoing-arrow-free right interval after every real
time. Arrows at the initial time itself are immaterial for `(s,t]`. -/
theorem exists_quiet_right (R : Rates) (ω : Sample) (s : ℝ) (x : ℤ) :
    ∃ e : ℝ, s < e ∧ ∀ v, s < v → v ≤ e → ∀ d, ¬ ArrowAt R ω x d v := by
  let A : Set ℝ := {v | s ≤ v ∧ v ≤ s+1 ∧ ArrowAt R ω x .left v} ∪
    {v | s ≤ v ∧ v ≤ s+1 ∧ ArrowAt R ω x .right v}
  have hA : A.Finite := (locallyFinite R ω x .left s (s+1)).union
    (locallyFinite R ω x .right s (s+1))
  have hnh : (A \ {s})ᶜ ∈ 𝓝 s :=
    (hA.sdiff (t := {s})).isClosed.compl_mem_nhds (by simp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnh
  let δ := min ε 1 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨s+δ,by linarith,?_⟩
  intro v hsv hve d ha
  have hdist : dist v s < ε := by
    rw [Real.dist_eq,abs_of_pos (by linarith : 0 < v-s)]
    have : δ < ε := by dsimp [δ]; linarith [min_le_left ε 1]
    linarith
  have hv : v ∈ A := by
    have hv1 : v ≤ s+1 := by
      have : δ ≤ 1 := by dsimp [δ]; linarith [min_le_right ε 1]
      linarith
    cases d
    · exact Or.inr ⟨hsv.le,hv1,ha⟩
    · exact Or.inl ⟨hsv.le,hv1,ha⟩
  exact (hball hdist) ⟨hv,by simpa using ne_of_gt hsv⟩

theorem finite_eq_initial_of_quiet {R : Rates} {ω : Sample}
    (hn : NoSimultaneous R ω) (sites : Finset ℤ) (s t : ℝ) (x : ℤ)
    (hq : ∀ v, s < v → v ≤ t → ∀ d, ¬ ArrowAt R ω x d v) :
    finite R sites s t x ω=x := by
  have h := finite_mem_Icc hn sites (show x ∈ Icc x x from ⟨le_rfl,le_rfl⟩)
    (fun v hv hvt => hq v hv hvt .left) (fun v hv hvt => hq v hv hvt .right)
  exact le_antisymm h.2 h.1

/-- Countably many rational-start finite-driver stabilization statements. -/
def RationalGood (R : Rates) (ω : Sample) : Prop := NoSimultaneous R ω ∧
  ∀ q : ℚ, 0 ≤ q → ∀ x : ℤ, ∀ K : ℕ, ∃ B : ℕ,
    ∀ N ≥ B, ∀ u : ℝ, (q : ℝ) ≤ u → u ≤ (q : ℝ)+K →
      finite R (box N) q u x ω=finite R (box B) q u x ω

/-- Actual finite-driver localization uniformly in observation time, on
one common event for every nonnegative real starting time and integer site. -/
def NonnegativeGood (R : Rates) (ω : Sample) : Prop := NoSimultaneous R ω ∧
  ∀ s : ℝ, 0 ≤ s → ∀ T : ℝ, s ≤ T → ∀ x : ℤ, ∃ B : ℕ,
    ∀ N ≥ B, ∀ u : ℝ, s ≤ u → u ≤ T →
      flow R s u x ω=finite R (box N) s u x ω

theorem nonnegativeGood_of_rationalGood {R : Rates} {ω : Sample} (hg : RationalGood R ω) :
    NonnegativeGood R ω := by
  refine ⟨hg.1,?_⟩
  intro s hs T hsT x
  obtain ⟨e,hse,hquiet⟩ := exists_quiet_right R ω s x
  obtain ⟨q,hsq,hqe⟩ := exists_rat_btwn hse
  have hq0 : 0 ≤ q := by exact_mod_cast (hs.trans hsq.le)
  obtain ⟨K,hK⟩ := exists_nat_gt (T-(q : ℝ))
  obtain ⟨B,hB⟩ := hg.2 q hq0 x K
  have hstab (N : ℕ) (hN : B ≤ N) (u : ℝ) (hsu : s ≤ u) (huT : u ≤ T) :
      finite R (box N) s u x ω=finite R (box B) s u x ω := by
    by_cases huq : u ≤ q
    · rw [finite_eq_initial_of_quiet hg.1 _ s u x
        (fun v hv hvu => hquiet v hv (hvu.trans (huq.trans hqe.le))),
        finite_eq_initial_of_quiet hg.1 _ s u x
        (fun v hv hvu => hquiet v hv (hvu.trans (huq.trans hqe.le)))]
    · have hqu : (q : ℝ) ≤ u := (not_le.mp huq).le
      rw [finite_comp hg.1 _ hsq.le hqu,finite_comp hg.1 _ hsq.le hqu,
        finite_eq_initial_of_quiet hg.1 _ s q x (fun v hv hvq => hquiet v hv (hvq.trans hqe.le)),
        finite_eq_initial_of_quiet hg.1 _ s q x (fun v hv hvq => hquiet v hv (hvq.trans hqe.le))]
      exact hB N hN u hqu (by linarith)
  refine ⟨B,?_⟩
  intro N hN u hsu huT
  have hf : flow R s u x ω=finite R (box B) s u x ω :=
    flow_eq_of_eventually ⟨B,fun M hM => hstab M hM u hsu huT⟩
  exact hf.trans (hstab N hN u hsu huT).symm

theorem finite_negative_fixed (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (sites : Finset ℤ) (s t : ℝ) (x : ℤ) (hx : x < 0) :
    finite R sites s t x ω=x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  apply run_fixes_negative _ _ hx
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have hae := ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  by_contra hn
  exact no_arrows_outside R ω e.2.site (by simp [InLattice,hL,hn]) e.2.direction e.1 hae

theorem ae_rationalGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, RationalGood R ω := by
  have ha : ∀ᵐ ω ∂law R, ∀ q : ℚ, 0 ≤ q → ∀ n K : ℕ, ∃ B : ℕ,
      ∀ N ≥ B, ∀ u : ℝ, (q : ℝ) ≤ u → u ≤ (q : ℝ)+K →
        finite R (box N) q u n ω=finite R (box B) q u n ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 ≤ q
    · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
      have hn := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun K : ℕ =>
        ae_shifted_horizon_stabilization R hR hL hN q K hq' (Nat.cast_nonneg K) n
      filter_upwards [hn] with ω hω _ n K
      obtain ⟨B,_,hB,_,_⟩ := hω n K
      refine ⟨B,?_⟩
      intro N hN u hqu huK
      simpa only [add_sub_cancel] using hB N hN (u-(q : ℝ)) (by linarith) (by linarith)
    · exact ae_of_all _ (fun _ => by simp [hq])
  filter_upwards [ae_noSimultaneous R,ha] with ω hn hω
  refine ⟨hn,?_⟩
  intro q hq x K
  by_cases hx : 0 ≤ x
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx
    exact hω q hq n K
  · refine ⟨0,?_⟩
    intro N _ u _ _
    rw [finite_negative_fixed R hL ω _ _ _ x (not_le.mp hx),
      finite_negative_fixed R hL ω _ _ _ x (not_le.mp hx)]

theorem ae_nonnegativeGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, NonnegativeGood R ω := by
  filter_upwards [ae_rationalGood R hR hL hN] with ω hω
  exact nonnegativeGood_of_rationalGood hω

/-- Every fixed endpoint is represented by every sufficiently large finite
driver; before the initial time both total definitions equal the initial site. -/
theorem eventually_finite_eq {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (x : ℤ) :
    ∀ᶠ N : ℕ in atTop, finite R (box N) s t x ω=flow R s t x ω := by
  by_cases hst : s ≤ t
  · obtain ⟨B,hB⟩ := hg.2 s hs t hst x
    exact eventually_atTop.mpr ⟨B,fun N hN => (hB N hN t hst le_rfl).symm⟩
  · have hts : t ≤ s := (not_le.mp hst).le
    exact Eventually.of_forall fun N => by rw [finite_before R _ s t hts,flow_before R s t hts]

/-- All nonnegative real starting times obey actual flow composition on
this one common event. -/
theorem flow_comp {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (x : ℤ) :
    flow R s t x ω=flow R u t (flow R s u x ω) ω := by
  obtain ⟨N,hst,hsu',hut'⟩ := ((eventually_finite_eq hg s hs t x).and
    ((eventually_finite_eq hg s hs u x).and
      (eventually_finite_eq hg u (hs.trans hsu) t (flow R s u x ω)))).exists
  rw [← hst,← hut',finite_comp hg.1 _ hsu hut,hsu']

/-- Initial order is preserved for every integer label, simultaneously at
all nonnegative starts and all real observation times. -/
theorem flow_monotone {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : Monotone (fun x => flow R s t x ω) := by
  intro x y hxy
  obtain ⟨N,hx,hy⟩ := ((eventually_finite_eq hg s hs t x).and
    (eventually_finite_eq hg s hs t y)).exists
  change flow R s t x ω ≤ flow R s t y ω
  rw [← hx,← hy]
  exact finite_monotone R (box N) s t ω hxy

theorem flow_permanent_coalescence {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) {x y : ℤ}
    (hmeet : flow R s u x ω=flow R s u y ω) : flow R s t x ω=flow R s t y ω := by
  rw [flow_comp hg hs hsu hut x,flow_comp hg hs hsu hut y,hmeet]

/-- A locally fixed finite master list represents the actual path near
every real observation time, including at its starting time. -/
theorem flow_locally_finite {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (s : ℝ) (hs : 0 ≤ s) (x : ℤ) (t : ℝ) :
    ∃ (sites : Finset ℤ) (T : ℝ), ∀ᶠ v in 𝓝 t,
      flow R s v x ω=siteFlow R sites s T s v x ω := by
  let T := max s (t+1)
  obtain ⟨B,hB⟩ := hg.2 s hs T (le_max_left _ _) x
  refine ⟨box B,T,?_⟩
  filter_upwards [Iio_mem_nhds (show t < T by dsimp [T]; linarith [le_max_right s (t+1)])] with v hv
  have he : flow R s v x ω=finite R (box B) s v x ω := by
    by_cases hsv : s ≤ v
    · exact hB B le_rfl v hsv hv.le
    · rw [flow_before R s v (not_le.mp hsv).le,finite_before R _ s v (not_le.mp hsv).le]
  rw [he,finite_eq_run hg.1,siteFlow_eq_run hg.1 _ le_rfl hv.le]

/-- Actual paths are càdlàg, simultaneously for every nonnegative real
start and integer site. The path is extended constantly before its start. -/
theorem flow_isCadlag {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (s : ℝ) (hs : 0 ≤ s) (x : ℤ) : IsCadlag (fun t => flow R s t x ω) := by
  constructor
  · intro t
    obtain ⟨sites,T,he⟩ := flow_locally_finite hg s hs x t
    have hc := (siteFlow_isCadlag R sites s T s x ω).isRightContinuous t
    change Tendsto (fun v => flow R s v x ω) (𝓝[>] t) (𝓝 (flow R s t x ω))
    rw [he.self_of_nhds]
    have he' : (fun v => siteFlow R sites s T s v x ω) =ᶠ[𝓝[>] t] (fun v => flow R s v x ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact hc.congr' he'
  · intro t
    obtain ⟨sites,T,he⟩ := flow_locally_finite hg s hs x t
    obtain ⟨z,hz⟩ := (siteFlow_isCadlag R sites s T s x ω).tendsto_nhdsLT t
    have he' : (fun v => siteFlow R sites s T s v x ω) =ᶠ[𝓝[<] t] (fun v => flow R s v x ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact ⟨z,hz.congr' he'⟩

theorem flow_negative_fixed (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (s t : ℝ) (x : ℤ) (hx : x < 0) : flow R s t x ω=x :=
  flow_eq_of_eventually ⟨0,fun _N _ => finite_negative_fixed R hL ω _ s t x hx⟩

theorem flow_nonneg {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (x : ℤ) (hx : 0 ≤ x) : 0 ≤ flow R s t x ω := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨N,hN⟩ := (eventually_finite_eq hg s hs t n).exists
  rw [← hN]
  exact FiniteLyapunov.finite_halfLine_nonneg R hR hL _ s t n ω

/-- One probability-one event carries the full nonnegative-start flow
properties, with all real-time and integer-site quantifiers inside it. -/
theorem ae_flow_properties (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R,
      NonnegativeGood R ω ∧
      (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → ∀ x,
        flow R s t x ω=flow R u t (flow R s u x ω) ω) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t, Monotone (fun x => flow R s t x ω)) ∧
      (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → ∀ x y,
        flow R s u x ω=flow R s u y ω → flow R s t x ω=flow R s t y ω) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ x, IsCadlag (fun t => flow R s t x ω)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t x, 0 ≤ x → 0 ≤ flow R s t x ω) ∧
      (∀ s t : ℝ, ∀ x : ℤ, x < 0 → flow R s t x ω=x) := by
  filter_upwards [ae_nonnegativeGood R hR hL hN] with ω hg
  exact ⟨hg,fun _ _ _ hs hsu hut x => flow_comp hg hs hsu hut x,
    fun s hs t => flow_monotone hg s hs t,
    fun _ _ _ hs hsu hut _ _ hm => flow_permanent_coalescence hg hs hsu hut hm,
    fun s hs x => flow_isCadlag hg s hs x,
    fun s hs t x hx => flow_nonneg hg hR hL s hs t x hx,
    fun s t x hx => flow_negative_fixed R hL ω s t x hx⟩

#print axioms exists_quiet_right
#print axioms nonnegativeGood_of_rationalGood
#print axioms ae_nonnegativeGood
#print axioms flow_comp
#print axioms flow_isCadlag
#print axioms ae_flow_properties
end KM.Graphical.NaturalNonnegativeFlow
