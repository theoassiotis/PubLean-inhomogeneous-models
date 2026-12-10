module
public import DetStructures.Convolutions

/-! Literal one-step and finite spatial support checks for convolution powers.
These make explicit the endpoint convention in source (32)--(34). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CV

theorem spatialConvolution_one (E : Environment) (y x : ℕ) :
    spatialConvolution E 1 y x = phi E y x := by
  change (∑ z ∈ Finset.range x, delta y z * -(E.rate z)⁻¹) = _
  by_cases h : y < x
  · rw [phi, ite_eq_left h, Finset.sum_eq_single y]
    · simp only [delta, ite_true, one_mul]
    · intro z _ hzy
      simp only [delta, ite_eq_right (Ne.symm hzy), zero_mul]
    · exact fun hy => False.elim (hy (Finset.mem_range.mpr h))
  · rw [phi, ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z hz
    have hzy : y ≠ z := by intro he; subst z; exact h (Finset.mem_range.mp hz)
    simp only [delta, ite_eq_right hzy, zero_mul]

theorem spatialConvolution_eq_zero_of_lt (E : Environment) (k y x : ℕ) (h : x < y + k) :
    spatialConvolution E k y x = 0 := by
  induction k generalizing x with
  | zero =>
    have hn : y ≠ x := by omega
    simp only [spatialConvolution, delta, ite_eq_right hn]
  | succ k ih =>
    change (∑ z ∈ Finset.range x, spatialConvolution E k y z * -(E.rate z)⁻¹) = 0
    apply Finset.sum_eq_zero
    intro z hz
    rw [ih z (by have := Finset.mem_range.mp hz; omega), zero_mul]

theorem virtualConvolution_eq_zero_of_lt (E : Environment) (k x : ℕ) (h : x < k) :
    virtualConvolution E k x = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    change (∑ z ∈ Finset.range x, virtualConvolution E k z * -(E.rate z)⁻¹) = 0
    apply Finset.sum_eq_zero
    intro z hz
    rw [ih z (by have := Finset.mem_range.mp hz; omega), zero_mul]

end DetStructures.CV
