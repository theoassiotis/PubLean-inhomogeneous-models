module
public import KM.Graphical.NaturalInverseCut
public import KM.Graphical.NaturalClockFactorization
                                                                         
                                                                         
                                                                        
                                                                 
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalDualBackwardLaw
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow NaturalInverseCut

/-- Generic deterministic nonnegative-start stationarity of complete
actual endpoint measures, including all signed integer labels. -/
theorem transition_from_zero (R : Rates) (s t : ℝ) (hs : 0 ≤ s) (x : ℤ) :
    SiegmundFlow.transition R s t x=SiegmundFlow.transition R 0 (t-s) x := by
  have he : flow R s t x =ᵐ[law R] fun ω => flow R 0 (t-s) x (FlowShift.futureSample s ω) := by
    filter_upwards [NaturalFlowStationarity.ae_flow_translation R] with ω hω
    have h := hω s 0 (t-s) hs le_rfl x
    simpa only [add_zero,add_sub_cancel] using h.symm
  calc
    _ = (law R).map (fun ω => flow R 0 (t-s) x (FlowShift.futureSample s ω)) := Measure.map_congr he
    _ = ((law R).map (FlowShift.futureSample s)).map (flow R 0 (t-s) x) :=
      (Measure.map_map (flow_measurable _ _ _ _) (FlowShift.futureSample_measurable s)).symm
    _ = _ := by rw [FlowShift.map_futureSample R hs]; rfl

/-- Actual inverse-cut pathwise order gives upper-ray probabilities with
the exact unchanged `(s,t]` source driver. -/
theorem backward_Ici (R : Rates) (hA : AdmissibleRates R) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℤ) :
    SiegmundFlow.dualTransition R s t y (Ici x)=SiegmundFlow.transition R s t x (Iic y) := by
  rw [SiegmundFlow.dualTransition,Measure.map_apply (DualInfiniteFlow.dualFlow_measurable _ _ _ _) measurableSet_Ici,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic]
  apply measure_congr
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact propext (order_dualFlow hg s t hs hst x y).symm

theorem measure_Ici_eq_one_of_ae_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℤ) (hXm : Measurable X)
    (a x : ℤ) (ha : ∀ᵐ ω ∂μ, a ≤ X ω) (hx : x ≤ a) : μ {ω | x ≤ X ω}=1 := by
  have hm : MeasurableSet {ω | x ≤ X ω} := measurableSet_le measurable_const hXm
  have h : ∀ᵐ ω ∂μ, x ≤ X ω := ha.mono (fun _ h => hx.trans h)
  exact ((ae_iff_measure_eq hm.nullMeasurableSet).mp h).trans measure_univ

theorem ae_backward_cemetery (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂law R, DualInfiniteFlow.dualFlow R s t (-1) ω = -1 := by
  filter_upwards [ae_halfLine_properGood R hR hL hN] with ω hg
  have hge := NaturalInverseCut.dualFlow_ge_cemetery hg hL s t hs hst (y := -1) le_rfl
  have hnonneg := flow_nonneg hg.1 hR hL s hs t 0 le_rfl
  have hlt : ¬(0 ≤ DualInfiniteFlow.dualFlow R s t (-1) ω) := by
    intro h
    have hh := (order_dualFlow hg s t hs hst 0 (-1)).mpr h
    omega
  omega

/-- The source half-line inverse-cut dual has exactly the direct killed
source dual endpoint measure, including the absorbing cemetery atom. -/
theorem halfLine_endpoint_eq_direct (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (y : ℤ) (hy : -1 ≤ y) :
    SiegmundFlow.dualTransition R s t y=SiegmundFlow.transition (dualRates R) 0 (t-s) y := by
  have hA : AdmissibleRates R := ⟨hR,by simpa only [hL] using hN⟩
  by_cases hy0 : 0 ≤ y
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hy0
    apply Measure.ext_of_Ici
    intro x
    by_cases hx0 : 0 ≤ x
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx0
      rw [backward_Ici R hA s t hs hst,transition_from_zero R s t hs,
        SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic,
        SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici]
      exact NaturalSiegmundDuality.probability_duality R hR hL hN (t-s) (sub_nonneg.mpr hst) n m
    · have hx : x ≤ -1 := by omega
      rw [SiegmundFlow.dualTransition,
        Measure.map_apply (DualInfiniteFlow.dualFlow_measurable _ _ _ _) measurableSet_Ici,
        SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici]
      have hback : ∀ᵐ ω ∂law R, -1 ≤ DualInfiniteFlow.dualFlow R s t m ω := by
        filter_upwards [ae_halfLine_properGood R hR hL hN] with ω hg
        exact NaturalInverseCut.dualFlow_ge_cemetery hg hL s t hs hst (by omega)
      have hforward : ∀ᵐ ω ∂law (dualRates R), -1 ≤ flow (dualRates R) 0 (t-s) m ω := by
        filter_upwards [NaturalDualNonnegativeFlow.ae_nonnegativeGood R hR hL hN] with ω hg
        exact NaturalDualNonnegativeFlow.flow_ge_cemetery hg hL 0 le_rfl (t-s) m (by omega)
      exact (measure_Ici_eq_one_of_ae_ge _ _ (DualInfiniteFlow.dualFlow_measurable _ _ _ _) _ x hback hx).trans
        (measure_Ici_eq_one_of_ae_ge _ _ (flow_measurable _ _ _ _) _ x hforward hx).symm
  · have he : y= -1 := by omega
    subst y
    have hback := ae_backward_cemetery R hR hL hN s t hs hst
    have hforward : (flow (dualRates R) 0 (t-s) (-1)) = fun _ : Sample => (-1 : ℤ) := by
      funext ω
      exact flow_negative_fixed (dualRates R) hL ω 0 (t-s) (-1) (by norm_num)
    unfold SiegmundFlow.dualTransition SiegmundFlow.transition
    rw [Measure.map_congr hback,hforward,Measure.map_const,Measure.map_const]
    simp

/-- The bilateral inverse-cut endpoint measure agrees at every signed
initial site with the actual direct source dual endpoint distribution. -/
theorem bilateral_endpoint_eq_direct (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    SiegmundFlow.dualTransition R s t y=SiegmundFlow.transition (dualRates R) 0 (t-s) y := by
  have hA : AdmissibleRates R := ⟨hR,by simpa only [hL] using hN⟩
  apply Measure.ext_of_Ici
  intro x
  rw [backward_Ici R hA s t hs hst,transition_from_zero R s t hs,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici]
  exact BilateralSiegmundDuality.probability_duality R hR hL hN (t-s) (sub_nonneg.mpr hst) x y

/-- Full endpoint-measure identity for exact admissibility on either
source lattice; the half-line includes its source cemetery −1. -/
theorem backward_endpoint_eq_direct (R : Rates) (hA : AdmissibleRates R)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) (hy : R.lattice=.bilateral ∨ -1 ≤ y) :
    SiegmundFlow.dualTransition R s t y=SiegmundFlow.transition (dualRates R) 0 (t-s) y := by
  cases hL : R.lattice with
  | halfLine =>
    exact halfLine_endpoint_eq_direct R hA.1 hL (by simpa only [hL] using hA.2) s t hs hst y
      (hy.resolve_left (by simp [hL]))
  | bilateral =>
    exact bilateral_endpoint_eq_direct R hA.1 hL (by simpa only [hL] using hA.2) s t hs hst y

#print axioms transition_from_zero
#print axioms halfLine_endpoint_eq_direct
#print axioms bilateral_endpoint_eq_direct
#print axioms backward_endpoint_eq_direct
end KM.Graphical.NaturalDualBackwardLaw
