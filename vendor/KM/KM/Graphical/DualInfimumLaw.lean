module

public import KM.Graphical.DualInfimumInverse

/-! The complete endpoint law of the actual dual-flow infimum inverse.
The finite reversed drivers are literal original arrows on `[-t,-s)`;
stationarity and source duality identify the fixed-interval marginal. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.DualInfimumLaw
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow
open DualInfimumProper DualInfimumInverse NaturalDualBackwardLaw
open FiniteFlow FiniteArrows
open DualInfiniteFlow (primalArrow)

/-- The inverse permutation of the actual shifted reflected clock indices. -/
def primalIndex : Index → Index
  | (x, .left, b) => (x-1, .right, !b)
  | (x, .right, b) => (x, .left, !b)

theorem dualIndex_primalIndex (k : Index) : dualIndex (primalIndex k) = k := by
  rcases k with ⟨x,d,b⟩
  cases d <;> simp [dualIndex, primalIndex]

theorem primalIndex_dualIndex (k : Index) : primalIndex (dualIndex k) = k := by
  rcases k with ⟨x,d,b⟩
  cases d <;> simp [dualIndex, primalIndex]

/-- A direct dual sample can equivalently be represented by the shifted
reflection of this actual original sample. -/
def primalSample (ω : Sample) : Sample := fun k => ω (primalIndex k)

theorem primalSample_measurable : Measurable primalSample :=
  Measurable.of_eval fun _ => measurable_pi_apply _

@[simp] theorem primalSample_dualSample (ω : Sample) : primalSample (dualSample ω) = ω := by
  funext k
  exact congrArg ω (dualIndex_primalIndex k)

@[simp] theorem dualSample_primalSample (ω : Sample) : dualSample (primalSample ω) = ω := by
  funext k
  exact congrArg ω (primalIndex_dualIndex k)

/-- The inverse permutation recovers the original law, including the
half-line forbidden down-at-zero channel. -/
theorem map_primalSample (R : Rates) (hR : PositiveRates R) :
    (law (dualRates R)).map primalSample = law R := by
  rw [← map_dualSample R hR, Measure.map_map primalSample_measurable measurable_dualSample]
  have h : primalSample ∘ dualSample = id := funext primalSample_dualSample
  rw [h, Measure.map_id]

/-- The exact membership of the reversed timed driver. Its finite spatial
cutoff is at the source of the dual arrow, before reflection and shift. -/
theorem mem_primalEvents_iff (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) (a : TimedArrow) :
    a ∈ primalEvents R sites s t ω ↔
      (dualArrow a.2).site ∈ sites ∧ -t ≤ a.1 ∧ a.1 < -s ∧
        ArrowAt R (primalSample ω) a.2.site a.2.direction a.1 := by
  have he (e : TimedArrow) : ArrowAt (dualRates R) ω e.2.site e.2.direction e.1 ↔
      ArrowAt R (primalSample ω) (primalArrow e.2).site (primalArrow e.2).direction (-e.1) := by
    have h := DualInfiniteFlow.dualArrow_actual_iff R hR (primalSample ω) (primalArrow e.2) (-e.1)
    simpa only [dualSample_primalSample, DualInfiniteFlow.dualArrow_primalArrow, neg_neg] using h
  constructor
  · intro ha
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp ha
    have hm := (mem_siteEvents_iff (dualRates R) sites s t ω e).mp (List.mem_reverse.mp he')
    exact ⟨by simpa only [DualInfiniteFlow.dualArrow_primalArrow] using hm.1,
      neg_le_neg hm.2.2.1, neg_lt_neg hm.2.1, (he e).mp hm.2.2.2⟩
  · rintro ⟨hx, ht, hs, ha⟩
    apply List.mem_map.mpr
    let e : TimedArrow := (-a.1, dualArrow a.2)
    refine ⟨e, List.mem_reverse.mpr ?_, ?_⟩
    · apply (mem_siteEvents_iff (dualRates R) sites s t ω e).mpr
      refine ⟨hx, by dsimp [e]; linarith, by dsimp [e]; linarith, (he e).mpr ?_⟩
      simpa only [e, DualInfiniteFlow.primalArrow_dualArrow, neg_neg] using ha
    · simp only [e, DualInfiniteFlow.primalArrow_dualArrow, neg_neg, Prod.mk.eta]

/-- Endpoint measure of the actual stabilized backward primal driver. -/
def backwardTransition (R : Rates) (s t : ℝ) (y : ℤ) : Measure ℤ :=
  (law (dualRates R)).map (backward R s t y)

instance backwardTransition_probability (R : Rates) (s t : ℝ) (y : ℤ) :
    IsProbabilityMeasure (backwardTransition R s t y) := by
  unfold backwardTransition
  infer_instance

/-- The pathwise upper-preimage order identifies each lower-ray mass of
the infimum inverse with one upper-ray mass of the actual direct dual. -/
theorem backward_Iic (R : Rates) (hA : AdmissibleRates R) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℤ) :
    backwardTransition R s t y (Iic x) = SiegmundFlow.transition (dualRates R) s t x (Ici y) := by
  rw [backwardTransition, Measure.map_apply (backward_measurable _ _ _ _) measurableSet_Iic,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici]
  apply measure_congr
  filter_upwards [ae_dual_properGood R hA] with ω hg
  exact propext (order_backward hg s t hs hst x y).symm

/-- The source probability order holds on the entire signed carrier with
frozen negative labels below the half-line cemetery. -/
theorem probability_duality_signed (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    law R {ω | flow R 0 t x ω ≤ y} =
      law (dualRates R) {ω | x ≤ flow (dualRates R) 0 t y ω} := by
  by_cases hy : R.lattice = .bilateral ∨ -1 ≤ y
  · exact probability_duality R hA t ht x y hy
  · have hL : R.lattice = .halfLine := by
      cases h : R.lattice
      · rfl
      · exact (hy (Or.inl h)).elim
    have hy' : y < -1 := lt_of_not_ge (fun hy' => hy (Or.inr hy'))
    have hprimal : law R {ω | flow R 0 t x ω ≤ y} = law R {ω | x ≤ y} := by
      apply measure_congr
      filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA false] with ω hg
      change (flow R 0 t x ω ≤ y) = (x ≤ y)
      by_cases hx : x < 0
      · rw [flow_negative_fixed R hL ω 0 t x hx]
      · have hf : 0 ≤ flow R 0 t x ω := flow_nonneg hg hA.1 hL 0 le_rfl t x (le_of_not_gt hx)
        exact propext (iff_of_false (by omega) (by omega))
    have he : {ω | x ≤ flow (dualRates R) 0 t y ω} = {ω : Sample | x ≤ y} := by
      ext ω
      change x ≤ flow (dualRates R) 0 t y ω ↔ x ≤ y
      rw [flow_negative_fixed (dualRates R) hL ω 0 t y (by omega)]
    rw [hprimal, he]
    by_cases hxy : x ≤ y <;> simp [hxy]

/-- The actual backward primal endpoint measure is the direct original
endpoint measure at duration t−s on both source lattices. -/
theorem backward_endpoint_eq_direct (R : Rates) (hA : AdmissibleRates R)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    backwardTransition R s t y = SiegmundFlow.transition R 0 (t-s) y := by
  apply Measure.ext_of_Iic
  intro x
  rw [backward_Iic R hA s t hs hst, transition_from_zero (dualRates R) s t hs,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic]
  exact (probability_duality_signed R hA (t-s) (sub_nonneg.mpr hst) y x).symm

                                                                    
                                                                          
theorem backward_transitionMass (R : Rates) (hA : AdmissibleRates R)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Site R.lattice) :
    backwardTransition R s t y.val {x.val} = transitionMass R false (t-s) y x := by
  rw [backward_endpoint_eq_direct R hA s t hs hst,
    SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
  exact AdmissibleCoalescingLaw.active_endpoint_mass R hA false ⟨t-s, sub_nonneg.mpr hst⟩ y x

#print axioms map_primalSample
#print axioms mem_primalEvents_iff
#print axioms probability_duality_signed
#print axioms backward_endpoint_eq_direct
#print axioms backward_transitionMass
end KM.Graphical.DualInfimumLaw
