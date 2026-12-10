module
public import KM.Graphical.NaturalDualFiniteLaw
public import KM.Graphical.IndependentFiniteLocality
public import KM.Graphical.FiniteWindowCongruence

                                                                             
                                                                        
                                                                       
                                                                    

                                                               
                                                                       
                                                                             
                                                                             
  
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace KM.Graphical.NaturalRateApproximation
open InfiniteFlow FiniteClockLocality NaturalGraphicalStabilization
  FiniteWindowCongruence BoundedRateLocalization

/-- Event probabilities differ by at most the probability on which their
underlying measurable observations can disagree. -/
theorem event_error {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (f g : α → β) (hf : Measurable f) (hg : Measurable g)
    (D : Set α) (A : Set β) (hA : MeasurableSet A)
    (he : ∀ᵐ ω ∂μ, ω ∉ D → f ω=g ω) :
    |μ.real (f ⁻¹' A)-μ.real (g ⁻¹' A)| ≤ μ.real D := by
  have hsub : ((f ⁻¹' A) ∆ (g ⁻¹' A)) ≤ᵐ[μ] D := by
    filter_upwards [he] with ω hω hmem
    by_contra hD
    have hfg := hω hD
    simp only [mem_symmDiff,mem_preimage,hfg,and_not_self,or_self] at hmem
  exact (abs_measureReal_sub_le_measureReal_symmDiff (hf hA).nullMeasurableSet
    (hg hA).nullMeasurableSet).trans
      (ENNReal.toReal_mono (measure_ne_top μ D) (measure_mono_ae hsub))

/-- Actual localization error for arbitrary rates and arbitrary endpoint
events. The killed cemetery is treated as an ordinary integer endpoint. -/
theorem full_finite_error (R : Rates) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : ℤ)
    (A : Set ℤ) :
    |(law R).real {ω | flow R 0 t x ω ∈ A}-
      (law R).real {ω | finite R (box B) 0 t x ω ∈ A}| ≤
      (law R).real {ω | finite R (box B) 0 t x ω ∉ box B} := by
  apply event_error (law R) (flow R 0 t x) (finite R (box B) 0 t x)
    (flow_measurable R 0 t x) (finite_measurable R (box B) 0 t x)
    {ω | finite R (box B) 0 t x ω ∉ box B} A (Set.to_countable A).measurableSet
  filter_upwards [ae_noSimultaneous R] with ω hn hsurv
  exact flow_eq_of_finite_survival hn B t ht x (not_not.mp hsurv) t ht le_rfl

/-- Uniform finite-horizon localization for both actual source clock laws.
For dual=true the finite box includes cemetery−1; no alive-mass-one claim. -/
theorem ae_active_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∀ᵐ ω ∂law (activeRates R dual), ∃ B : ℕ, ∀ N ≥ B,
      finite (activeRates R dual) (box N) 0 t n ω=flow (activeRates R dual) 0 t n ω ∧
      finite (activeRates R dual) (box N) 0 t n ω ∈ box N := by
  have hgeneral (S : Rates)
      (ha : ∀ᵐ ω ∂law S, ∃ B : ℕ, ∀ N ≥ B,
        finite S (box N) 0 t n ω=flow S 0 t n ω) :
      ∀ᵐ ω ∂law S, ∃ B : ℕ, ∀ N ≥ B,
        finite S (box N) 0 t n ω=flow S 0 t n ω ∧
        finite S (box N) 0 t n ω ∈ box N := by
    filter_upwards [ha] with ω hω
    obtain ⟨B,hB⟩ := hω
    obtain ⟨C,hC⟩ := exists_interval_subset_box (flow S 0 t n ω) (flow S 0 t n ω)
    refine ⟨max B C,fun N hN => ⟨hB N ((le_max_left _ _).trans hN),?_⟩⟩
    rw [hB N ((le_max_left _ _).trans hN)]
    exact hC N ((le_max_right _ _).trans hN) (by simp)
  cases dual with
  | false =>
    apply hgeneral R
    filter_upwards [NaturalGraphicalStabilization.ae_horizon_stabilization R hR hL hN t ht n]
      with ω hω
    obtain ⟨B,_,hstab,hflow⟩ := hω
    exact ⟨B,fun N hNB => (hstab N hNB t ht le_rfl).trans (hflow t ht le_rfl).symm⟩
  | true =>
    apply hgeneral (dualRates R)
    filter_upwards [NaturalDualStabilization.ae_horizon_stabilization R hR hL hN t ht n]
      with ω hω
    obtain ⟨B,_,_,hstab,hflow⟩ := hω
    exact ⟨B,fun N hNB => (hstab N hNB t ht le_rfl).trans (hflow t ht le_rfl).symm⟩

/-- The shifted dual birth at z reads the original death at z+1, hence the
localization index is B+1 in both cases. -/
theorem active_channel_localized (R : Rates) (hL : R.lattice=.halfLine)
    (dual : Bool) (B : ℕ) (z : ℤ) (hz : z ∈ box B) (d : Direction) :
    channelRate (activeRates R dual) z d=
      channelRate (activeRates (localizedRates R (B+1)) dual) z d := by
  cases dual with
  | false => exact IndependentFiniteLocality.channelRate_localized_box hL B (B+1) (by omega) z hz d
  | true =>
    by_cases hz0 : 0 ≤ z
    · have hzB := (Finset.mem_Icc.mp hz).2
      have hzB' : z ≤ (B+1 : ℕ) := by omega
      have hnext : z+1 ≤ (B+1 : ℕ) := by omega
      have hzl : InLattice R.lattice z := Or.inr hz0
      have hcl : InLattice (localizedRates R (B+1)).lattice z := Or.inr hz0
      cases d <;> simp only [activeRates,ite_true,channelRate,dualRates,hzl,hcl,ite_true]
      · exact (localizedRates_death R (B+1) (z+1) (by omega) hnext).symm
      · exact (localizedRates_birth R (B+1) z hz0 hzB').symm
    · have hzl : ¬ InLattice R.lattice z := by simp [InLattice,hL,hz0]
      have hcl : ¬ InLattice (localizedRates R (B+1)).lattice z := by simp [InLattice,hz0]
      simp [activeRates,channelRate,dualRates,InLattice,hL,hz0]

/-- Exact finite endpoint law under rate localization, before any limit. -/
theorem finite_event_localized (R : Rates) (hL : R.lattice=.halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (A : Set ℤ) :
    law (activeRates R dual) {ω | finite (activeRates R dual) (box B) 0 t n ω ∈ A}=
      law (activeRates (localizedRates R (B+1)) dual)
        {ω | finite (activeRates (localizedRates R (B+1)) dual) (box B) 0 t n ω ∈ A} := by
  have h := congrArg (fun μ : Measure (ℝ≥0 → ℤ) => μ {p | p ⟨t,ht⟩ ∈ A})
    (trajectoryLaw_eq (activeRates R dual) (activeRates (localizedRates R (B+1)) dual)
      (box B) (fun z hz d => active_channel_localized R hL dual B z hz d) n)
  have hm : MeasurableSet {p : ℝ≥0 → ℤ | p ⟨t,ht⟩ ∈ A} :=
    (measurable_pi_apply (⟨t,ht⟩ : ℝ≥0)) (Set.to_countable A).measurableSet
  rw [Measure.map_apply (trajectory_measurable _ _ _) hm,
    Measure.map_apply (trajectory_measurable _ _ _) hm] at h
  exact h

/-- Setwise endpoint convergence of actual bounded extensions, for either
parity. Arbitrary upper tails and the cemetery atom are included. -/
theorem endpoint_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (A : Set ℤ) :
    Tendsto (fun B : ℕ =>
      law (activeRates (localizedRates R (B+1)) dual)
        {ω | flow (activeRates (localizedRates R (B+1)) dual) 0 t n ω ∈ A}) atTop
      (𝓝 (law (activeRates R dual) {ω | flow (activeRates R dual) 0 t n ω ∈ A})) := by
  let S := activeRates R dual
  let S' : ℕ → Rates := fun B => activeRates (localizedRates R (B+1)) dual
  let F : Set Sample := {ω | flow S 0 t n ω ∈ A}
  let G : ℕ → Set Sample := fun B => {ω | finite S (box B) 0 t n ω ∈ A}
  let D : ℕ → Set Sample := fun B => {ω | finite S (box B) 0 t n ω ∉ box B}
  have hmA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hG := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    ((flow_measurable S 0 t n) hmA)
    (fun B => (finite_measurable S (box B) 0 t n) hmA)
    (by
      filter_upwards [ae_active_stabilization R hR hL hN dual t ht n] with ω hω
      obtain ⟨B,hB⟩ := hω
      filter_upwards [eventually_ge_atTop B] with N hN
      change finite S (box N) 0 t n ω ∈ A ↔ flow S 0 t n ω ∈ A
      rw [(hB N hN).1])
  have hD : Tendsto (fun B => law S (D B)) atTop (𝓝 0) := by
    have hD0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := law S) (A := (∅ : Set Sample)) (As := D) MeasurableSet.empty
      (fun B => (finite_measurable S (box B) 0 t n) (Finset.measurableSet (box B)).compl)
      (by
        filter_upwards [ae_active_stabilization R hR hL hN dual t ht n] with ω hω
        obtain ⟨B,hB⟩ := hω
        filter_upwards [eventually_ge_atTop B] with N hN
        change (finite S (box N) 0 t n ω ∉ box N) ↔ False
        simp only [iff_false,not_not]
        exact (hB N hN).2)
    simpa only [measure_empty] using hD0
  have hGr : Tendsto (fun B => (law S).real (G B)) atTop (𝓝 ((law S).real F)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (law S) F)).comp hG
  have hDr : Tendsto (fun B => (law S).real (D B)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hD
  have he (B : ℕ) :
      |(law (S' B)).real {ω | flow (S' B) 0 t n ω ∈ A}-(law S).real (G B)| ≤
        (law S).real (D B) := by
    have h := full_finite_error (S' B) B t ht n A
    have hGA := congrArg ENNReal.toReal (finite_event_localized R hL dual B t ht n A)
    have hDA := congrArg ENNReal.toReal (finite_event_localized R hL dual B t ht n (box B : Set ℤ)ᶜ)
    change (law S).real (G B)=(law (S' B)).real {ω | finite (S' B) (box B) 0 t n ω ∈ A} at hGA
    change (law S).real (D B)=(law (S' B)).real {ω | finite (S' B) (box B) 0 t n ω ∉ box B} at hDA
    rw [← hGA,← hDA] at h
    exact h
  have hdiff : Tendsto (fun B =>
      (law (S' B)).real {ω | flow (S' B) 0 t n ω ∈ A}-(law S).real (G B)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun B => by simpa only [Real.norm_eq_abs] using he B) hDr
  have hreal : Tendsto (fun B => (law (S' B)).real {ω | flow (S' B) 0 t n ω ∈ A}) atTop
      (𝓝 ((law S).real F)) := by
    simpa only [sub_add_cancel,zero_add] using hdiff.add hGr
  have hmass := ENNReal.tendsto_ofReal hreal
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hmass

end KM.Graphical.NaturalRateApproximation
