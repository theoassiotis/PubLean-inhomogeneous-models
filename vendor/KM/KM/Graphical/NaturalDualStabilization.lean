module
public import KM.Graphical.NaturalDualComparison
/-! Actual killed source-dual localization at infinity for natural half-line
rates. Only the auxiliary reflected process has live mass one. The source
wall clock at zero is retained, and its cemetery remains absorbing. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalDualStabilization
open FiniteArrows FiniteFlow InfiniteFlow FiniteClockLocality AuxiliaryDualClockLaw
  ReflectedDualLyapunov NaturalDualComparison NaturalGraphicalStabilization FiniteLyapunov

theorem reflected_finiteLaw_under_dual_eq (R : Rates) (hL : R.lattice=.halfLine)
    (sites : Finset ℤ) (x : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (law (dualRates R)).map (fun ω => finite (reflectedDual R) sites 0 t x ω) =
      (law (reflectedDual R)).map (fun ω => finite (reflectedDual R) sites 0 t x ω) := by
  calc
    _ = ((law (dualRates R)).map (trajectory (reflectedDual R) sites x)).map
        (fun p : ℝ≥0 → ℤ => p ⟨t,ht⟩) :=
      (Measure.map_map (measurable_pi_apply (⟨t,ht⟩ : ℝ≥0))
        (trajectory_measurable (reflectedDual R) sites x)).symm
    _ = ((law (reflectedDual R)).map (trajectory (reflectedDual R) sites x)).map
        (fun p : ℝ≥0 → ℤ => p ⟨t,ht⟩) := by
      rw [reflected_trajectoryLaw_under_dual_eq R hL sites x]
    _ = _ := Measure.map_map (measurable_pi_apply (⟨t,ht⟩ : ℝ≥0))
      (trajectory_measurable (reflectedDual R) sites x)

/-- The reflected auxiliary survives in some finite driver under source
killed-dual clock sampling, because its complete finite path law agrees. -/
theorem ae_reflected_localized (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law (dualRates R), Localized (reflectedDual R) T n ω := by
  have hp := reflectedDual_positive hR
  have hnatural := ReflectedDualNatural.reflectedDual_naturalHalfLine hR hN
  have he (B : ℕ) (hB : n ≤ B) :
      survival (reflectedDual R) B T n ≤
        (law (dualRates R)).real {ω | Localized (reflectedDual R) T n ω} := by
    rw [survival_eq_live_probability]
    simp only [boxSite_naturalLabel,Nat.min_eq_left hB]
    have hm := reflected_finiteLaw_under_dual_eq R hL (box B) n T hT
    have hmeasure := congrArg (fun μ : Measure ℤ => μ (box B)) hm
    rw [Measure.map_apply (finite_measurable _ _ _ _ _) (Finset.measurableSet _),
      Measure.map_apply (finite_measurable _ _ _ _ _) (Finset.measurableSet _)] at hmeasure
    have hr : (law (reflectedDual R)).real {ω | finite (reflectedDual R) (box B) 0 T n ω ∈ box B} =
        (law (dualRates R)).real {ω | finite (reflectedDual R) (box B) 0 T n ω ∈ box B} := by
      exact congrArg ENNReal.toReal hmeasure.symm
    change (law (reflectedDual R)).real {ω | finite (reflectedDual R) (box B) 0 T n ω ∈ box B} ≤ _
    rw [hr]
    exact measureReal_mono (μ := law (dualRates R)) (fun ω hω => ⟨B,hB,hω⟩) (measure_ne_top _ _)
  have hge : 1 ≤ (law (dualRates R)).real {ω | Localized (reflectedDual R) T n ω} :=
    le_of_tendsto (survival_tendsto_one (reflectedDual R) hp rfl hnatural T hT n)
      (eventually_atTop.mpr ⟨n,fun B hB => he B hB⟩)
  have hprob : (law (dualRates R)).real {ω | Localized (reflectedDual R) T n ω}=1 := by
    apply le_antisymm _ hge
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply (ae_iff_measure_eq (measurableSet_localized (reflectedDual R) T n).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hprob

/-- A reflected finite trajectory surviving a larger box bounds the actual
killed dual before and after wall absorption. -/
theorem killed_stays_of_reflected_survival (R : Rates) (hL : R.lattice=.halfLine)
    {ω : Sample} (hn : NoSimultaneous (dualRates R) ω)
    (B : ℕ) (hB : 1 ≤ B) (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (hs : finite (reflectedDual R) (box B) 0 T n ω ∈ box B) :
    ∀ u, 0 ≤ u → u ≤ T → finite (dualRates R) (box B) 0 u n ω ∈ box B := by
  have href := (finite_survival_iff_stays (noSimultaneous_reflected_of_dual R hL hn)
    (box B) (n : ℤ) T hT).mp hs
  intro u hu huT
  have hlo := finite_dual_ge_cemetery R hL ω (box B) 0 u n (by omega)
  have hhi := (finite_dual_le_reflected R hL hn (box B) 0 u n).trans
    (Finset.mem_Icc.mp (href u hu huT)).2
  exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩

/-- The source killed finite drivers stabilize uniformly throughout each
bounded horizon. This permits killing at the wall and asserts no live mass. -/
theorem ae_horizon_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law (dualRates R), ∃ B : ℕ, n ≤ B ∧ 1 ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        finite (dualRates R) (box N) 0 u n ω=finite (dualRates R) (box B) 0 u n ω) ∧
      (∀ u, 0 ≤ u → u ≤ T →
        flow (dualRates R) 0 u n ω=finite (dualRates R) (box B) 0 u n ω) := by
  filter_upwards [ae_noSimultaneous (dualRates R),ae_reflected_localized R hR hL hN T hT n]
    with ω hn hω
  obtain ⟨b,hnb,hb⟩ := hω
  let B := max b 1
  have hsub : box b ⊆ box B := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    have : b ≤ B := le_max_left _ _
    constructor <;> omega
  have href := finite_congr_of_survival (noSimultaneous_reflected_of_dual R hL hn) hsub T hT n hb
  have hs : finite (reflectedDual R) (box B) 0 T n ω ∈ box B := by
    rw [href T hT le_rfl]
    exact hsub hb
  have hstay := killed_stays_of_reflected_survival R hL hn B (le_max_right _ _) T hT n hs
  have hstab (N : ℕ) (hN : B ≤ N) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
      finite (dualRates R) (box N) 0 u n ω=finite (dualRates R) (box B) 0 u n ω := by
    apply finite_congr_of_stays hn _ 0 u hu n
      (fun v hv hvu => hstay v hv (hvu.trans huT))
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  refine ⟨B,hnb.trans (le_max_left _ _),le_max_right _ _,hstab,?_⟩
  intro u hu huT
  exact flow_eq_of_eventually ⟨B,fun N hN => hstab N hN u hu huT⟩

#print axioms ae_reflected_localized
#print axioms ae_horizon_stabilization
end KM.Graphical.NaturalDualStabilization
