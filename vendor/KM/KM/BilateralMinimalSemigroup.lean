module
public import KM.BilateralDualNatural
public import KM.Graphical.BilateralGraphicalStabilization
public import KM.Graphical.NaturalFlowMarkov
/-! Honest source bilateral minimal kernels for both original and dual
parities. Actual source clock endpoints identify the literal finite-box
supremum; probability and the proved full-past Markov event factorization
supply conservativity and Chapman--Kolmogorov on the exact signed carrier. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.BilateralMinimalSemigroup
open Graphical Graphical.InfiniteFlow

/-- Every integer is an actual source site in the bilateral branch. -/
def siteEquiv (R : Rates) (hL : R.lattice=.bilateral) : ℤ ≃ Site R.lattice where
  toFun z := ⟨z,Or.inl hL⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem active_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) (dual : Bool) :
    PositiveRates (activeRates R dual) := by
  cases dual
  · exact hR
  · exact BilateralDualNatural.dual_positive hR hL

theorem active_natural {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (dual : Bool) : NaturalBilateral (activeRates R dual) := by
  cases dual
  · exact hN
  · exact BilateralDualNatural.dual_naturalBilateral hR hL hN

theorem active_lattice (R : Rates) (hL : R.lattice=.bilateral) (dual : Bool) :
    (activeRates R dual).lattice=.bilateral := by cases dual <;> exact hL

theorem ae_active_good (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (dual : Bool) :
    ∀ᵐ ω ∂law (activeRates R dual), Graphical.NaturalNonnegativeFlow.NonnegativeGood (activeRates R dual) ω :=
  Graphical.BilateralGraphicalStabilization.ae_nonnegativeGood (activeRates R dual)
    (active_positive hR hL dual) (active_lattice R hL dual) (active_natural hR hL hN dual)

/-- The false generator of the actual dual rates is exactly the source
true generator. The carrier is the unchanged bilateral lattice. -/
theorem dual_finiteTransition (R : Rates) (B : ℕ) (t : ℝ) (x y : ℤ) :
    finiteTransition (dualRates R) false B t x y=finiteTransition R true B t x y := rfl

theorem active_endpoint_eq_transitionMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    law (activeRates R dual) {ω | flow (activeRates R dual) 0 t x ω=y}=
      transitionMass R dual t ⟨x,Or.inl hL⟩ ⟨y,Or.inl hL⟩ := by
  cases dual
  · exact Graphical.BilateralGraphicalStabilization.flow_endpoint_eq_transitionMass R hR hL hN t ht x y
  · exact Graphical.BilateralGraphicalStabilization.flow_endpoint_eq_transitionMass (dualRates R)
      (BilateralDualNatural.dual_positive hR hL) hL
      (BilateralDualNatural.dual_naturalBilateral hR hL hN) t ht x y

theorem transitionMass_le_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) : transitionMass R dual t x y ≤ 1 := by
  rw [← active_endpoint_eq_transitionMass R hR hL hN dual t ht x.val y.val]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem transition_finite {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) : transitionMass R dual t x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (transitionMass_le_one hR hL hN dual t ht x y)

/-- Both bilateral source parities have total mass one. In contrast to the
half-line branch there is no cemetery, and every integer endpoint is live. -/
theorem transitionMass_row_eq_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y : Site R.lattice, transitionMass R dual t x y)=1 := by
  rw [← (siteEquiv R hL).tsum_eq (fun y => transitionMass R dual t x y)]
  have hm (y : ℤ) : Graphical.SiegmundFlow.transition (activeRates R dual) 0 t x.val {y}=
      transitionMass R dual t x (siteEquiv R hL y) := by
    rw [Graphical.SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
    simp only [mem_singleton_iff]
    exact active_endpoint_eq_transitionMass R hR hL hN dual t ht x.val y
  simp_rw [← hm]
  have h := Measure.tsum_indicator_apply_singleton
    (Graphical.SiegmundFlow.transition (activeRates R dual) 0 t x.val) Set.univ MeasurableSet.univ
  simpa only [Set.indicator_univ,measure_univ] using h

theorem transitionMass_row_le_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y : Site R.lattice, transitionMass R dual t x y) ≤ 1 :=
  (transitionMass_row_eq_one hR hL hN dual t ht x).le

/-- Source Chapman--Kolmogorov on signed coordinates follows from actual
flow composition and actual past/future clock independence. -/
theorem transitionMass_comp_signed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℤ) :
    transitionMass R dual (s+t) ⟨x,Or.inl hL⟩ ⟨y,Or.inl hL⟩=
      ∑' z : ℤ, transitionMass R dual s ⟨x,Or.inl hL⟩ ⟨z,Or.inl hL⟩ *
        transitionMass R dual t ⟨z,Or.inl hL⟩ ⟨y,Or.inl hL⟩ := by
  have h := Graphical.NaturalFlowMarkov.full_past_markov_event_of_good (activeRates R dual)
    (ae_active_good R hR hL hN dual) (⟨s,hs⟩ : ℝ≥0) (⟨t,ht⟩ : ℝ≥0)
    0 le_rfl hs x y Set.univ MeasurableSet.univ
  simp only [mem_univ,true_and] at h
  have hm (z : ℤ) : Graphical.SiegmundFlow.transition (activeRates R dual) 0 t z {y}=
      transitionMass R dual t ⟨z,Or.inl hL⟩ ⟨y,Or.inl hL⟩ := by
    rw [Graphical.SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
    simp only [mem_singleton_iff]
    exact active_endpoint_eq_transitionMass R hR hL hN dual t ht z y
  calc
    _ = law (activeRates R dual) {ω | flow (activeRates R dual) 0 (s+t) x ω=y} :=
      (active_endpoint_eq_transitionMass R hR hL hN dual (s+t) (add_nonneg hs ht) x y).symm
    _ = _ := h
    _ = _ := by
      apply tsum_congr
      intro z
      exact congrArg₂ (fun a b : ℝ≥0∞ => a*b)
        (active_endpoint_eq_transitionMass R hR hL hN dual s hs x z) (hm z)

                                                                     
                                                  
theorem transitionMass_comp {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Site R.lattice) :
    transitionMass R dual (s+t) x y=
      ∑' z : Site R.lattice, transitionMass R dual s x z * transitionMass R dual t z y := by
  rw [← (siteEquiv R hL).tsum_eq (fun z => transitionMass R dual s x z * transitionMass R dual t z y)]
  exact transitionMass_comp_signed hR hL hN dual s t hs ht x.val y.val

/-- The real source row is a genuine counting probability distribution. -/
theorem transition_countingProbability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    DetStructures.CountingProbability (transition R dual t x) := by
  have hrow := transitionMass_row_eq_one hR hL hN dual t ht x
  have hs := ENNReal.hasSum_toReal (show (∑' y, transitionMass R dual t x y) ≠ ∞ by rw [hrow]; simp)
  have hv : (∑' y, (transitionMass R dual t x y).toReal)=1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y => transition_finite hR hL hN dual t ht x y),hrow]
    rfl
  have hsum : HasSum (transition R dual t x) 1 := hv ▸ hs
  exact ⟨fun _ => ENNReal.toReal_nonneg,hsum.summable,hsum.tsum_eq⟩

/-- Source real kernels are nonnegative by their literal ENNReal meaning. -/
theorem transition_nonneg (R : Rates) (dual : Bool) (t : ℝ) (x y : Site R.lattice) :
    0 ≤ transition R dual t x y := ENNReal.toReal_nonneg

theorem transition_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) : HasSum (transition R dual t x) 1 := by
  have hrow := transitionMass_row_eq_one hR hL hN dual t ht x
  have hs := ENNReal.hasSum_toReal (show (∑' y, transitionMass R dual t x y) ≠ ∞ by rw [hrow]; simp)
  have hv : (∑' y, (transitionMass R dual t x y).toReal)=1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y => transition_finite hR hL hN dual t ht x y),hrow]
    rfl
  exact hv ▸ hs

theorem transition_summable {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) : Summable (transition R dual t x) :=
  (transition_hasSum hR hL hN dual t ht x).summable

theorem finiteTransition_nonneg_false (R : Rates) (hR : PositiveRates R)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) : 0 ≤ finiteTransition R false B t x y := by
  by_cases hx : x ∈ box B
  · by_cases hy : y ∈ box B
    · obtain ⟨i,rfl⟩ := Graphical.FiniteGraphicalLaw.boxSite_surjective B hx
      obtain ⟨j,rfl⟩ := Graphical.FiniteGraphicalLaw.boxSite_surjective B hy
      rw [Graphical.FiniteGraphicalGeneral.finiteTransition_eq_actual_finite_probability R hR B t ht i j]
      exact measureReal_nonneg
    · rw [Graphical.BilateralGraphicalStabilization.finiteTransition_zero_outside R false B t x y (Or.inr hy)]
  · rw [Graphical.BilateralGraphicalStabilization.finiteTransition_zero_outside R false B t x y (Or.inl hx)]

theorem finiteTransition_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (dual : Bool) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    0 ≤ finiteTransition R dual B t x y := by
  cases dual
  · exact finiteTransition_nonneg_false R hR B t ht x y
  · exact finiteTransition_nonneg_false (dualRates R) (BilateralDualNatural.dual_positive hR hL) B t ht x y

theorem finiteTransition_mass_monotone {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    Monotone (fun B : ℕ => ENNReal.ofReal (finiteTransition R dual B t x y)) := by
  cases dual
  · exact Graphical.BilateralGraphicalStabilization.finiteTransition_mass_monotone R hR t ht x y
  · exact Graphical.BilateralGraphicalStabilization.finiteTransition_mass_monotone
      (dualRates R) (BilateralDualNatural.dual_positive hR hL) t ht x y

/-- The exact source finite matrices converge to their literal real minimal
kernel, for all signed endpoints and both bilateral source parities. -/
theorem finiteTransition_tendsto {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Tendsto (fun B : ℕ => finiteTransition R dual B t x.val y.val) atTop (𝓝 (transition R dual t x y)) := by
  have hm := finiteTransition_mass_monotone hR hL dual t ht x.val y.val
  have h := (ENNReal.tendsto_toReal (transition_finite hR hL hN dual t ht x y)).comp (tendsto_atTop_iSup hm)
  change Tendsto (fun B : ℕ => (ENNReal.ofReal (finiteTransition R dual B t x.val y.val)).toReal)
    atTop (𝓝 (transition R dual t x y)) at h
  simpa only [ENNReal.toReal_ofReal (finiteTransition_nonneg hR hL dual _ t ht x.val y.val)] using h

#print axioms active_endpoint_eq_transitionMass
#print axioms transition_finite
#print axioms transitionMass_row_eq_one
#print axioms transitionMass_comp
#print axioms transition_countingProbability
#print axioms finiteTransition_tendsto
end KM.BilateralMinimalSemigroup
