module

public import KM.Graphical.LocalJumpDerivative
public import KM.Graphical.RealSemigroup

/-! Actual real graphical row probabilities and uniform local generator
bounds. The outside row is identified with the genuine endpoint event by
a checked countable singleton decomposition of its probability measure. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical.JumpKernelBounds
open RealSemigroup LocalJumpLaw IsolatedJumpLaw LocalJumpDerivative InfiniteFlow

/-- The actual real graphical density is the actual clock-law endpoint probability. -/
theorem kernel_eq_flow_probability (R : Rates) (t : ℝ) (x y : ℤ) :
    kernel R t x y = (law R).real {ω | flow R 0 t x ω = y} := by
  unfold kernel Measure.real
  rw [SiegmundFlow.transition_apply R 0 t x (measurableSet_singleton y)]
  rfl

/-- A finite measure on a countable discrete space is the actual summable
sum of its selected singleton masses. -/
theorem measure_indicator_hasSum (μ : Measure ℤ) [IsFiniteMeasure μ] (A : Set ℤ) :
    HasSum (fun y : ℤ => if y ∈ A then μ.real {y} else 0) (μ.real A) := by
  have he := Measure.tsum_indicator_apply_singleton μ A (Set.to_countable A).measurableSet
  simp only [Set.indicator_apply] at he
  have hfin : (∑' y : ℤ, if y ∈ A then μ {y} else 0) ≠ ∞ := by
    rw [he]
    exact measure_ne_top μ A
  have hs := ENNReal.hasSum_toReal hfin
  have hreal : (∑' y : ℤ, (if y ∈ A then μ {y} else 0).toReal) = μ.real A := by
    rw [← ENNReal.tsum_toReal_eq (fun y => by split_ifs <;> finiteness), he]
    rfl
  rw [hreal] at hs
  simpa only [Measure.real, apply_ite ENNReal.toReal, ENNReal.toReal_zero] using hs

/-- Outside the three local sites, the actual row sum is exactly the
probability of the corresponding actual endpoint event. -/
theorem kernel_outside_hasSum (R : Rates) (t : ℝ) (x : ℤ) :
    HasSum (fun y : ℤ => if y≠x ∧ y≠x+1 ∧ y≠x-1 then kernel R t x y else 0)
      ((law R).real {ω | flow R 0 t x ω ≠ x ∧ flow R 0 t x ω ≠ x+1 ∧
        flow R 0 t x ω ≠ x-1}) := by
  have h := measure_indicator_hasSum (SiegmundFlow.transition R 0 t x)
    {y : ℤ | y≠x ∧ y≠x+1 ∧ y≠x-1}
  have he : (SiegmundFlow.transition R 0 t x).real {y : ℤ | y≠x ∧ y≠x+1 ∧ y≠x-1} =
      (law R).real {ω | flow R 0 t x ω ≠ x ∧ flow R 0 t x ω ≠ x+1 ∧ flow R 0 t x ω ≠ x-1} := by
    unfold Measure.real
    rw [SiegmundFlow.transition_apply R 0 t x (Set.to_countable _).measurableSet]
    rfl
  rw [he] at h
  convert h using 1
  funext y
  by_cases hc : y≠x ∧ y≠x+1 ∧ y≠x-1 <;>
    simp [RealSemigroup.kernel, hc]

/-- Uniform actual adjacent real-kernel error. -/
theorem kernel_jump_error_uniform (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    |kernel E.rates t x (destination x dir) - channelRate E.rates x dir*t| ≤ 4*E.clock^2*t^2 := by
  rw [kernel_eq_flow_probability]
  exact flow_jump_error_uniform E t ht x dir

/-- Uniform actual outside-row mass bound, with genuine summability. -/
theorem kernel_outside_error_uniform (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    (∑' y : ℤ, if y≠x ∧ y≠x+1 ∧ y≠x-1 then kernel E.rates t x y else 0) ≤ 8*E.clock^2*t^2 := by
  rw [(kernel_outside_hasSum E.rates t x).tsum_eq]
  exact flow_outside_error_uniform E t ht x

end KM.Graphical.JumpKernelBounds
