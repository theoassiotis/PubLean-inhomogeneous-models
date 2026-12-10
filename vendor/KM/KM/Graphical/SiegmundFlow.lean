module

public import KM.Graphical.DualInfiniteFlow

/-! Probability duality for the constructed graphical marginals. These are
actual shared-clock flow laws. Identifying them with the paper's
birth--death semigroups remains a separate obligation. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace KM.Graphical.SiegmundFlow
open InfiniteFlow DualInfiniteFlow

/-- Endpoint distribution of the actual infinite graphical flow. -/
def transition (R : Rates) (s t : ℝ) (x : ℤ) : Measure ℤ :=
  (law R).map (flow R s t x)

instance transition_probability (R : Rates) (s t : ℝ) (x : ℤ) :
    IsProbabilityMeasure (transition R s t x) := by
  unfold transition
  infer_instance

theorem transition_apply (R : Rates) (s t : ℝ) (x : ℤ) {A : Set ℤ} (hA : MeasurableSet A) :
    transition R s t x A = law R {ω | flow R s t x ω ∈ A} := by
  exact Measure.map_apply (flow_measurable R s t x) hA

/-- Distribution of the actual backward shifted flow, keeping `(s,t]`
primal and `[-t,-s)` dual arrow endpoints. -/
def dualTransition (R : Rates) (s t : ℝ) (y : ℤ) : Measure ℤ :=
  (law R).map (dualFlow R s t y)

instance dualTransition_probability (R : Rates) (s t : ℝ) (y : ℤ) :
    IsProbabilityMeasure (dualTransition R s t y) := by
  unfold dualTransition
  infer_instance

/-- Integrating the simultaneous pathwise inverse relation gives actual
graphical marginal duality before any source-kernel identification. -/
theorem pathwise_probability_duality (E : BoundedPaths.Environment) (s t : ℝ) (x y : ℤ) :
    transition E.rates s t x (Iic y) = dualTransition E.rates s t y (Ici x) := by
  rw [transition_apply E.rates s t x measurableSet_Iic,
    dualTransition,Measure.map_apply (dualFlow_measurable E.rates s t y) measurableSet_Ici]
  apply measure_congr
  filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
  exact propext (order_dualFlow hg s t x y)

/-- For fixed deterministic endpoints, the exact backward graphical law
agrees with the ordinary flow law of the actual transformed clocks.
Endpoint arrows have zero probability; the pathwise conventions remain distinct. -/
theorem dualTransition_eq_transformed (E : BoundedPaths.Environment) (s t : ℝ) (y : ℤ) :
    dualTransition E.rates s t y = transition (dualRates E.rates) (-t) (-s) y := by
  have he : dualFlow E.rates s t y =ᵐ[law E.rates]
      (fun ω => flow (dualRates E.rates) (-t) (-s) y (dualSample ω)) := by
    filter_upwards [ae_dualFlow_eq_transformed E s t] with ω hω
    exact hω y
  unfold dualTransition transition
  rw [Measure.map_congr he,← map_dualSample E.rates E.positive,Measure.map_map]
  · rfl
  · exact flow_measurable (dualRates E.rates) (-t) (-s) y
  · exact measurable_dualSample

/-- Siegmund duality for the constructed graphical transition measures.
The transformed interval is `(-t,-s]` in distribution only. -/
theorem probability_duality (E : BoundedPaths.Environment) (s t : ℝ) (x y : ℤ) :
    transition E.rates s t x (Iic y) =
      transition (dualRates E.rates) (-t) (-s) y (Ici x) := by
  rw [pathwise_probability_duality E s t x y,dualTransition_eq_transformed E s t y]

/-- Direct event form of graphical Siegmund duality. -/
theorem arrow_flow_probability_duality (E : BoundedPaths.Environment) (s t : ℝ) (x y : ℤ) :
    law E.rates {ω | flow E.rates s t x ω ≤ y} =
      law (dualRates E.rates) {ω | x ≤ flow (dualRates E.rates) (-t) (-s) y ω} := by
  simpa only [transition_apply _ _ _ _ measurableSet_Iic,
    transition_apply _ _ _ _ measurableSet_Ici,mem_Iic,mem_Ici]
    using probability_duality E s t x y

/-- The actual backward graphical transition has absorbing cemetery -1. -/
theorem dualTransition_cemetery (E : BoundedPaths.Environment) (s t : ℝ) :
    dualTransition E.rates s t (-1) = Measure.dirac (-1) := by
  unfold dualTransition
  have he : dualFlow E.rates s t (-1) = fun _ : Sample => (-1 : ℤ) := by
    funext ω
    exact dualFlow_cemetery E s t ω
  rw [he,Measure.map_const,measure_univ,one_smul]

/-- The reflecting graphical law has no mass below zero. -/
theorem transition_no_negative (E : BoundedPaths.Environment) (s t : ℝ) {x : ℤ} (hx : 0 ≤ x) :
    transition E.rates s t x (Iio 0) = 0 := by
  rw [transition_apply E.rates s t x measurableSet_Iio]
  have he : {ω : Sample | flow E.rates s t x ω ∈ Iio 0} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq,mem_Iio,mem_empty_iff_false,iff_false]
    exact not_lt_of_ge (flow_halfLine_nonneg E hx)
  rw [he,measure_empty]

end KM.Graphical.SiegmundFlow
