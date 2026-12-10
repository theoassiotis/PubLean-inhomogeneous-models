module

public import KM.Graphical.NaturalDualBackwardLaw
public import KM.Graphical.AdmissibleCoalescingLaw

/-! Spatial properness of the actual direct dual source map. The one-particle
probability duality controls the two spatial tails at all integer horizons.
The resulting common event controls every nonnegative real interval. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace KM.Graphical.DualInfimumProper
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow NaturalDualBackwardLaw

/-- The probability order duality holds for every signed original start. On
the half-line the dual start is either a live site or its cemetery −1. -/
theorem probability_duality (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) (hy : R.lattice = .bilateral ∨ -1 ≤ y) :
    law R {ω | flow R 0 t x ω ≤ y} =
      law (dualRates R) {ω | x ≤ flow (dualRates R) 0 t y ω} := by
  have h := congrArg (fun μ : Measure ℤ => μ (Ici x))
    (backward_endpoint_eq_direct R hA 0 t le_rfl ht y hy)
  change SiegmundFlow.dualTransition R 0 t y (Ici x) =
    SiegmundFlow.transition (dualRates R) 0 (t-0) y (Ici x) at h
  rw [sub_zero, backward_Ici R hA 0 t le_rfl ht,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic,
    SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici] at h
  exact h

/-- Complementing probability duality gives the strict opposite inequality,
including the positive half-line death rate at the wall. -/
theorem probability_complement (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) (hy : R.lattice = .bilateral ∨ -1 ≤ y) :
    law R {ω | y < flow R 0 t x ω} =
      law (dualRates R) {ω | flow (dualRates R) 0 t y ω < x} := by
  have hP : {ω | y < flow R 0 t x ω} = {ω | flow R 0 t x ω ≤ y}ᶜ := by ext; simp
  have hD : {ω | flow (dualRates R) 0 t y ω < x} =
      {ω | x ≤ flow (dualRates R) 0 t y ω}ᶜ := by ext; simp
  rw [hP, hD, measure_compl (measurableSet_le (flow_measurable _ _ _ _) measurable_const)
    (measure_ne_top _ _), measure_compl (measurableSet_le measurable_const (flow_measurable _ _ _ _))
    (measure_ne_top _ _), measure_univ, measure_univ, probability_duality R hA t ht x y hy]

/-- Actual direct dual maps attain values above every integer threshold at
integer horizons. The Y-start tends to positive infinity while the paired
original X-start stays fixed at the given threshold (plus one). -/
theorem ae_integer_upper (R : Rates) (hA : AdmissibleRates R) (K : ℕ) (y : ℤ) :
    ∀ᵐ ω ∂law (dualRates R), ∃ n : ℕ, y < flow (dualRates R) 0 K n ω := by
  let D := dualRates R
  let E : Set Sample := {ω | ∀ n : ℕ, flow D 0 K n ω ≤ y}
  have hbound (n : ℕ) : law D E ≤ law R {ω | (n : ℤ) ≤ flow R 0 K (y+1) ω} := by
    calc
      law D E ≤ law D {ω | flow D 0 K n ω < y+1} :=
        measure_mono (fun ω hω => Int.lt_add_one_iff.mpr (hω n))
      _ = law R {ω | (n : ℤ) < flow R 0 K (y+1) ω} :=
        (probability_complement R hA K (Nat.cast_nonneg K) (y+1) n (Or.inr (by omega))).symm
      _ ≤ _ := measure_mono (fun ω hw => by
        change (n : ℤ) < flow R 0 K (y+1) ω at hw
        exact hw.le)
  have hzero : law D E = 0 :=
    le_antisymm (ge_of_tendsto
      (upper_tail_tendsto_zero (law R) (flow R 0 K (y+1)) (flow_measurable _ _ _ _))
      (Eventually.of_forall hbound)) zero_le
  rw [ae_iff]
  simpa only [not_exists, not_lt, E, D] using hzero

/-- On the bilateral lattice, dual maps attain values below every fixed
threshold; the paired original start again remains fixed. -/
theorem ae_bilateral_integer_lower (R : Rates) (hA : AdmissibleRates R)
    (hL : R.lattice = .bilateral) (K : ℕ) (y : ℤ) :
    ∀ᵐ ω ∂law (dualRates R), ∃ n : ℕ, flow (dualRates R) 0 K (-(n : ℤ)-1) ω ≤ y := by
  let D := dualRates R
  let E : Set Sample := {ω | ∀ n : ℕ, y < flow D 0 K (-(n : ℤ)-1) ω}
  have hbound (n : ℕ) : law D E ≤ law R {ω | flow R 0 K (y+1) ω < -(n : ℤ)} := by
    calc
      law D E ≤ law D {ω | y+1 ≤ flow D 0 K (-(n : ℤ)-1) ω} :=
        measure_mono (fun ω hω => Int.add_one_le_iff.mpr (hω n))
      _ = law R {ω | flow R 0 K (y+1) ω ≤ -(n : ℤ)-1} :=
        (probability_duality R hA K (Nat.cast_nonneg K) (y+1) _ (Or.inl hL)).symm
      _ ≤ _ := measure_mono (fun ω h => by
        change flow R 0 K (y+1) ω ≤ -(n : ℤ)-1 at h
        change flow R 0 K (y+1) ω < -(n : ℤ)
        omega)
  have hzero : law D E = 0 :=
    le_antisymm (ge_of_tendsto
      (lower_tail_tendsto_zero (law R) (flow R 0 K (y+1)) (flow_measurable _ _ _ _))
      (Eventually.of_forall hbound)) zero_le
  rw [ae_iff]
  simpa only [not_exists, not_le, E, D] using hzero

/-- Actual direct dual graphical flow is spatially proper at all
nonnegative real starting times, simultaneously almost surely. -/
theorem ae_dual_properGood (R : Rates) (hA : AdmissibleRates R) :
    ∀ᵐ ω ∂law (dualRates R), ProperGood (dualRates R) ω := by
  have hgood : ∀ᵐ ω ∂law (dualRates R), NonnegativeGood (dualRates R) ω :=
    AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA true
  have hU := ae_all_iff.mpr fun K : ℕ => ae_all_iff.mpr fun y : ℤ => ae_integer_upper R hA K y
  cases hL : R.lattice with
  | halfLine =>
    filter_upwards [hgood, hU] with ω hg hu
    refine properGood_of_integerHorizons hg (fun K y => ?_) (halfLine_lower (dualRates R) hL ω)
    obtain ⟨n, hn⟩ := hu K y
    exact ⟨n, hn⟩
  | bilateral =>
    have hD := ae_all_iff.mpr fun K : ℕ => ae_all_iff.mpr fun y : ℤ =>
      ae_bilateral_integer_lower R hA hL K y
    filter_upwards [hgood, hU, hD] with ω hg hu hd
    refine properGood_of_integerHorizons hg (fun K y => ?_) (fun K y => ?_)
    · obtain ⟨n, hn⟩ := hu K y
      exact ⟨n, hn⟩
    · obtain ⟨n, hn⟩ := hd K y
      exact ⟨-(n : ℤ)-1, hn⟩

#print axioms probability_duality
#print axioms ae_dual_properGood
end KM.Graphical.DualInfimumProper
