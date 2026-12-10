module
public import KM.Graphical.NaturalRateApproximation

/-! Actual setwise endpoint approximation by arbitrary finite-channel-matching
rate arrays. The finite-driver stability premise is an explicit intermediate
clock property, supplied from constructed source processes in applications.
No transition or duality identity is assumed. This reuses the exact actual
finite-clock locality and full/finite probability-error proof of
NaturalRateApproximation; all probability laws remain their own actual laws.
-/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.FiniteRateApproximation
open InfiniteFlow FiniteClockLocality NaturalRateApproximation

theorem finite_event_eq (R : Rates) (R' : ℕ → Rates)
    (hchannels : ∀ B : ℕ, ∀ z ∈ box B, ∀ d, channelRate R z d=channelRate (R' B) z d)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) (A : Set ℤ) :
    law R {ω | finite R (box B) 0 t x ω ∈ A}=
      law (R' B) {ω | finite (R' B) (box B) 0 t x ω ∈ A} := by
  have h := congrArg (fun μ : Measure (ℝ≥0 → ℤ) => μ {p | p ⟨t,ht⟩ ∈ A})
    (trajectoryLaw_eq R (R' B) (box B) (hchannels B) x)
  have hm : MeasurableSet {p : ℝ≥0 → ℤ | p ⟨t,ht⟩ ∈ A} :=
    (measurable_pi_apply (⟨t,ht⟩ : ℝ≥0)) (Set.to_countable A).measurableSet
  rw [Measure.map_apply (trajectory_measurable _ _ _) hm,
    Measure.map_apply (trajectory_measurable _ _ _) hm] at h
  exact h

/-- Genuine setwise endpoint convergence, including arbitrary infinite tails.
The rates and independent clock measures on the two sides may differ. -/
theorem endpoint_tendsto (R : Rates) (R' : ℕ → Rates)
    (hchannels : ∀ B : ℕ, ∀ z ∈ box B, ∀ d, channelRate R z d=channelRate (R' B) z d)
    (t : ℝ) (ht : 0 ≤ t) (x : ℤ)
    (hae : ∀ᵐ ω ∂law R, ∃ B : ℕ, ∀ N ≥ B,
      finite R (box N) 0 t x ω=flow R 0 t x ω ∧ finite R (box N) 0 t x ω ∈ box N)
    (A : Set ℤ) :
    Tendsto (fun B : ℕ => law (R' B) {ω | flow (R' B) 0 t x ω ∈ A}) atTop
      (𝓝 (law R {ω | flow R 0 t x ω ∈ A})) := by
  let S := R
  let S' : ℕ → Rates := R'
  let F : Set Sample := {ω | flow S 0 t x ω ∈ A}
  let G : ℕ → Set Sample := fun B => {ω | finite S (box B) 0 t x ω ∈ A}
  let D : ℕ → Set Sample := fun B => {ω | finite S (box B) 0 t x ω ∉ box B}
  have hmA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hG := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    ((flow_measurable S 0 t x) hmA)
    (fun B => (finite_measurable S (box B) 0 t x) hmA)
    (by
      filter_upwards [hae] with ω hω
      obtain ⟨B,hB⟩ := hω
      filter_upwards [eventually_ge_atTop B] with N hN
      change finite S (box N) 0 t x ω ∈ A ↔ flow S 0 t x ω ∈ A
      rw [(hB N hN).1])
  have hD : Tendsto (fun B => law S (D B)) atTop (𝓝 0) := by
    have hD0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := law S) (A := (∅ : Set Sample)) (As := D) MeasurableSet.empty
      (fun B => (finite_measurable S (box B) 0 t x) (Finset.measurableSet (box B)).compl)
      (by
        filter_upwards [hae] with ω hω
        obtain ⟨B,hB⟩ := hω
        filter_upwards [eventually_ge_atTop B] with N hN
        change (finite S (box N) 0 t x ω ∉ box N) ↔ False
        simp only [iff_false,not_not]
        exact (hB N hN).2)
    simpa only [measure_empty] using hD0
  have hGr : Tendsto (fun B => (law S).real (G B)) atTop (𝓝 ((law S).real F)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (law S) F)).comp hG
  have hDr : Tendsto (fun B => (law S).real (D B)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hD
  have he (B : ℕ) :
      |(law (S' B)).real {ω | flow (S' B) 0 t x ω ∈ A}-(law S).real (G B)| ≤
        (law S).real (D B) := by
    have h := full_finite_error (S' B) B t ht x A
    have hGA := congrArg ENNReal.toReal (finite_event_eq R R' hchannels B t ht x A)
    have hDA := congrArg ENNReal.toReal (finite_event_eq R R' hchannels B t ht x (box B : Set ℤ)ᶜ)
    change (law S).real (G B)=(law (S' B)).real {ω | finite (S' B) (box B) 0 t x ω ∈ A} at hGA
    change (law S).real (D B)=(law (S' B)).real {ω | finite (S' B) (box B) 0 t x ω ∉ box B} at hDA
    rw [← hGA,← hDA] at h
    exact h
  have hdiff : Tendsto (fun B =>
      (law (S' B)).real {ω | flow (S' B) 0 t x ω ∈ A}-(law S).real (G B)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun B => by simpa only [Real.norm_eq_abs] using he B) hDr
  have hreal : Tendsto (fun B => (law (S' B)).real {ω | flow (S' B) 0 t x ω ∈ A}) atTop
      (𝓝 ((law S).real F)) := by
    simpa only [sub_add_cancel,zero_add] using hdiff.add hGr
  have hmass := ENNReal.tendsto_ofReal hreal
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hmass

end KM.Graphical.FiniteRateApproximation
