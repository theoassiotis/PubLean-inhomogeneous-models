module
public import KM.Graphical.BilateralClockComparison
public import KM.Graphical.NaturalNonnegativeFlow
/-! Actual bilateral finite-driver localization from two explicit reflecting
half-line auxiliaries. Both source tails enter through their literal natural
series. No desired path law or trapping event is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.BilateralGraphicalStabilization
open FiniteFlow InfiniteFlow BilateralNaturalComparisons BilateralClockComparison
  NaturalGraphicalStabilization FiniteLyapunov

/-- The actual finite right auxiliary has the same endpoint law under
bilateral source clocks as under its own clocks, so it localizes a.s. -/
theorem ae_right_localized (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hQ : NaturalHalfLine (rightReflected R)) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law R, Localized (rightReflected R) T n ω := by
  have hp := right_positive hR hL
  have he (B : ℕ) (hB : n ≤ B) : survival (rightReflected R) B T n ≤
      (law R).real {ω | Localized (rightReflected R) T n ω} := by
    rw [survival_eq_live_probability]
    simp only [boxSite_naturalLabel,Nat.min_eq_left hB]
    have hm := right_finiteLaw_eq R hL (box B) 0 T n
    have hmeasure := congrArg (fun μ : Measure ℤ => μ (box B)) hm
    rw [Measure.map_apply (finite_measurable _ _ _ _ _) (Finset.measurableSet _),
      Measure.map_apply (finite_measurable _ _ _ _ _) (Finset.measurableSet _)] at hmeasure
    have hr : (law (rightReflected R)).real {ω | finite (rightReflected R) (box B) 0 T n ω ∈ box B}=
        (law R).real {ω | finite (rightReflected R) (box B) 0 T n ω ∈ box B} :=
      congrArg ENNReal.toReal hmeasure.symm
    change (law (rightReflected R)).real {ω | finite (rightReflected R) (box B) 0 T n ω ∈ box B} ≤ _
    rw [hr]
    exact measureReal_mono (μ := law R) (fun ω hω => ⟨B,hB,hω⟩) (measure_ne_top _ _)
  have hge : 1 ≤ (law R).real {ω | Localized (rightReflected R) T n ω} :=
    le_of_tendsto (survival_tendsto_one (rightReflected R) hp rfl hQ T hT n)
      (eventually_atTop.mpr ⟨n,fun B hB => he B hB⟩)
  have hprob : (law R).real {ω | Localized (rightReflected R) T n ω}=1 := by
    apply le_antisymm _ hge
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply (ae_iff_measure_eq (measurableSet_localized (rightReflected R) T n).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hprob

/-- The reflected clock field samples the explicit left auxiliary with its
own finite-driver law. No full reflected bilateral natural condition is used. -/
theorem ae_left_localized (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law R, Localized (rightReflected (mirrorRates R)) T n (mirrorSample ω) := by
  have h0 := ae_right_localized (mirrorRates R) (mirror_positive hR hL) rfl
    (by simpa using left_naturalHalfLine hR hL hN) T hT n
  rw [← map_mirrorSample R hL] at h0
  exact ae_of_ae_map mirrorSample_measurable.aemeasurable h0

/-- Both surviving explicit auxiliaries bound an actual source driver
above and below throughout the entire real-time horizon. -/
theorem stays_of_two_auxiliary_survivals (R : Rates) (hL : R.lattice=.bilateral)
    {ω : Sample} (hn : NoSimultaneous R ω) (T : ℝ) (hT : 0 ≤ T) (x : ℤ)
    (b c : ℕ) (n : ℕ) (hxn : x ≤ n) (hmxn : -x ≤ n)
    (hb : finite (rightReflected R) (box b) 0 T n ω ∈ box b)
    (hc : finite (rightReflected (mirrorRates R)) (box c) 0 T n (mirrorSample ω) ∈ box c) :
    ∀ u, 0 ≤ u → u ≤ T → finite R (box (max b c)) 0 u x ω ∈ box (max b c) := by
  have hnright := noSimultaneous_right hL hn
  have hnmirror := noSimultaneous_mirror hL hn
  have hnleft := noSimultaneous_right rfl hnmirror
  have hbsub : box b ⊆ box (max b c) := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  have hcsub : box c ⊆ box (max b c) := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  have hbpath := finite_congr_of_survival hnright hbsub T hT n hb
  have hcpath := finite_congr_of_survival hnleft hcsub T hT n hc
  have hbstay := (finite_survival_iff_stays hnright (box b) n T hT).mp hb
  have hcstay := (finite_survival_iff_stays hnleft (box c) n T hT).mp hc
  intro u hu huT
  have hhi := finite_le_right R hL hn (box (max b c)) 0 u x n hxn (Nat.cast_nonneg n)
  rw [hbpath u hu huT] at hhi
  have hbhi : finite (rightReflected R) (box b) 0 u n ω ≤ (max b c : ℕ) :=
    (Finset.mem_Icc.mp (hbsub (hbstay u hu huT))).2
  have hlo := finite_le_right (mirrorRates R) rfl hnmirror (box (max b c)) 0 u (-x) n hmxn (Nat.cast_nonneg n)
  rw [finite_mirror R hL hn,hcpath u hu huT] at hlo
  have hchi : finite (rightReflected (mirrorRates R)) (box c) 0 u n (mirrorSample ω) ≤ (max b c : ℕ) :=
    (Finset.mem_Icc.mp (hcsub (hcstay u hu huT))).2
  exact Finset.mem_Icc.mpr ⟨by linarith,hhi.trans hbhi⟩

/-- Actual original bilateral finite drivers stabilize uniformly on every
bounded nonnegative horizon, for each fixed integer initial site. -/
theorem ae_horizon_stabilization (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (T : ℝ) (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂law R, ∃ B : ℕ,
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T → finite R (box N) 0 u x ω=finite R (box B) 0 u x ω) ∧
      (∀ u, 0 ≤ u → u ≤ T → flow R 0 u x ω=finite R (box B) 0 u x ω) := by
  filter_upwards [ae_noSimultaneous R,
    ae_right_localized R hR hL (right_naturalHalfLine hR hL hN) T hT x.natAbs,
    ae_left_localized R hR hL hN T hT x.natAbs] with ω hn hright hleft
  obtain ⟨b,_,hb⟩ := hright
  obtain ⟨c,_,hc⟩ := hleft
  let B := max b c
  have hstay := stays_of_two_auxiliary_survivals R hL hn T hT x b c x.natAbs
    (show x ≤ (x.natAbs : ℤ) from Int.le_natAbs)
    (by simpa only [Int.natAbs_neg] using (show -x ≤ ((-x).natAbs : ℤ) from Int.le_natAbs)) hb hc
  have hstab (N : ℕ) (hN : B ≤ N) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
      finite R (box N) 0 u x ω=finite R (box B) 0 u x ω := by
    apply finite_congr_of_stays hn _ 0 u hu x (fun v hv hvu => hstay v hv (hvu.trans huT))
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  refine ⟨B,hstab,?_⟩
  intro u hu huT
  exact flow_eq_of_eventually ⟨B,fun N hN => hstab N hN u hu huT⟩

/-- Residual clocks transport the proved bilateral finite stabilization to
every fixed nonnegative deterministic start. -/
theorem ae_shifted_finite_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R)
    (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂law R, ∃ B : ℕ, ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
      finite R (box N) s (s+u) x ω=finite R (box B) s (s+u) x ω := by
  have hshift : ∀ᵐ ω ∂law R, ∃ B : ℕ, ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
      finite R (box N) 0 u x (FlowShift.futureSample s ω)=finite R (box B) 0 u x (FlowShift.futureSample s ω) := by
    have h0 : ∀ᵐ ω ∂law R, ∃ B : ℕ, ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        finite R (box N) 0 u x ω=finite R (box B) 0 u x ω := by
      filter_upwards [ae_horizon_stabilization R hR hL hN T hT x] with ω hω
      exact ⟨hω.choose,hω.choose_spec.1⟩
    rw [← FlowShift.map_futureSample R hs] at h0
    exact ae_of_ae_map (FlowShift.futureSample_measurable s).aemeasurable h0
  filter_upwards [hshift,ae_noSimultaneous R,ae_all_good R] with ω hω hn hg
  obtain ⟨B,hB⟩ := hω
  have he (N : ℕ) (u : ℝ) : finite R (box N) 0 u x (FlowShift.futureSample s ω)=finite R (box N) s (s+u) x ω := by
    simpa only [add_zero] using FlowShift.finite_translation (s := s) (a := 0) (b := u)
      hs le_rfl hg hn (box N) x
  refine ⟨B,?_⟩
  intro N hN u hu huT
  rw [← he N u,← he B u]
  exact hB N hN u hu huT

/-- One common event supports every nonnegative real starting time. The
generic finite-driver consequences include composition, order and càdlàg. -/
theorem ae_nonnegativeGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) : ∀ᵐ ω ∂law R, NaturalNonnegativeFlow.NonnegativeGood R ω := by
  have ha : ∀ᵐ ω ∂law R, ∀ q : ℚ, 0 ≤ q → ∀ x : ℤ, ∀ K : ℕ, ∃ B : ℕ,
      ∀ N ≥ B, ∀ u : ℝ, (q : ℝ) ≤ u → u ≤ (q : ℝ)+K →
        finite R (box N) q u x ω=finite R (box B) q u x ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 ≤ q
    · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
      have hn := ae_all_iff.mpr fun x : ℤ => ae_all_iff.mpr fun K : ℕ =>
        ae_shifted_finite_stabilization R hR hL hN q K hq' (Nat.cast_nonneg K) x
      filter_upwards [hn] with ω hω _ x K
      obtain ⟨B,hB⟩ := hω x K
      refine ⟨B,?_⟩
      intro N hN u hqu huK
      simpa only [add_sub_cancel] using hB N hN (u-(q : ℝ)) (by linarith) (by linarith)
    · exact ae_of_all _ (fun _ => by simp [hq])
  filter_upwards [ae_noSimultaneous R,ha] with ω hn hω
  exact NaturalNonnegativeFlow.nonnegativeGood_of_rationalGood ⟨hn,hω⟩

theorem finiteTransition_endpoint_mass (R : Rates) (hR : PositiveRates R)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) (hx : x ∈ box B) (hy : y ∈ box B) :
    ENNReal.ofReal (KM.finiteTransition R false B t x y)=
      law R {ω | finite R (box B) 0 t x ω=y} := by
  obtain ⟨i,rfl⟩ := FiniteGraphicalLaw.boxSite_surjective B hx
  obtain ⟨j,rfl⟩ := FiniteGraphicalLaw.boxSite_surjective B hy
  have h := FiniteGraphicalGeneral.finiteTransition_eq_actual_finite_probability R hR B t ht i j
  rw [h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- The source finite selector vanishes when either endpoint is outside
its signed box, for arbitrary rates and either parity. -/
theorem finiteTransition_zero_outside (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : ℤ) (hout : x ∉ box B ∨ y ∉ box B) : KM.finiteTransition R dual B t x y=0 := by
  unfold KM.finiteTransition
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · rcases hout with hx | hy
    · exact False.elim (hx (h.1 ▸ FiniteGraphicalLaw.boxSite_mem B i))
    · exact False.elim (hy (h.2 ▸ FiniteGraphicalLaw.boxSite_mem B j))
  · rfl

/-- Actual finite-driver event inclusion proves monotonicity of the source
original finite masses, including every signed endpoint. -/
theorem finiteTransition_mass_monotone (R : Rates) (hR : PositiveRates R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    Monotone (fun B : ℕ => ENNReal.ofReal (KM.finiteTransition R false B t x y)) := by
  intro B C hBC
  dsimp only
  have hsub : box B ⊆ box C := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  by_cases hx : x ∈ box B
  · by_cases hy : y ∈ box B
    · rw [finiteTransition_endpoint_mass R hR B t ht x y hx hy,
        finiteTransition_endpoint_mass R hR C t ht x y (hsub hx) (hsub hy)]
      apply measure_mono_ae
      filter_upwards [ae_noSimultaneous R] with ω hn hend
      have hs : finite R (box B) 0 t x ω ∈ box B := hend ▸ hy
      rw [finite_congr_of_survival hn hsub t ht x hs t ht le_rfl,hend]
    · rw [finiteTransition_zero_outside R false B t x y (Or.inr hy),ENNReal.ofReal_zero]
      exact zero_le
  · rw [finiteTransition_zero_outside R false B t x y (Or.inl hx),ENNReal.ofReal_zero]
    exact zero_le

/-- The actual natural bilateral source endpoint has exactly the literal
minimal source kernel, with all signed starting and target sites admitted. -/
theorem flow_endpoint_eq_transitionMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    law R {ω | flow R 0 t x ω=y}=
      KM.transitionMass R false t ⟨x,Or.inl hL⟩ ⟨y,Or.inl hL⟩ := by
  let A : Set Sample := {ω | flow R 0 t x ω=y}
  let As : ℕ → Set Sample := fun B => {ω | finite R (box B) 0 t x ω=y}
  have hA : MeasurableSet A := (flow_measurable R 0 t x) (measurableSet_singleton y)
  have hAs (B : ℕ) : MeasurableSet (As B) := (finite_measurable R (box B) 0 t x) (measurableSet_singleton y)
  have hae : ∀ᵐ ω ∂law R, ∀ᶠ B : ℕ in atTop, ω ∈ As B ↔ ω ∈ A := by
    filter_upwards [ae_horizon_stabilization R hR hL hN t ht x] with ω hω
    obtain ⟨B,hstab,hflow⟩ := hω
    filter_upwards [eventually_ge_atTop B] with N hN
    change finite R (box N) 0 t x ω=y ↔ flow R 0 t x ω=y
    rw [hstab N hN t ht le_rfl,hflow t ht le_rfl]
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAs hae
  obtain ⟨B,hB⟩ := exists_interval_subset_box (min x y) (max x y)
  have he : (fun B : ℕ => ENNReal.ofReal (KM.finiteTransition R false B t x y)) =ᶠ[atTop]
      (fun B => law R (As B)) := by
    filter_upwards [eventually_ge_atTop B] with N hN
    exact finiteTransition_endpoint_mass R hR N t ht x y
      (hB N hN (Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩))
      (hB N hN (Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩))
  have hsource := tendsto_atTop_iSup (finiteTransition_mass_monotone R hR t ht x y)
  exact tendsto_nhds_unique (hlim.congr' he.symm) hsource

#print axioms ae_right_localized
#print axioms stays_of_two_auxiliary_survivals
#print axioms ae_horizon_stabilization
#print axioms ae_nonnegativeGood
#print axioms finiteTransition_mass_monotone
#print axioms flow_endpoint_eq_transitionMass
end KM.Graphical.BilateralGraphicalStabilization
