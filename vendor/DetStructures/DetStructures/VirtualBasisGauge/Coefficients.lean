module
public import DetStructures.BiorthogonalSpan
public import DetStructures.Convolutions.Propagation

/-! Finite exponential coefficient algebra for the actual virtual basis gauge.
The descending degree convention produces an upper triangular matrix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures.VBG

def expCoeff (t : ℂ) (n : ℕ) : ℂ := t ^ n / (n.factorial : ℂ)

@[simp] theorem expCoeff_zero (t : ℂ) : expCoeff t 0 = 1 := by simp [expCoeff]
@[simp] theorem expCoeff_zero_parameter (n : ℕ) : expCoeff 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [expCoeff]

theorem expCoeff_add (t u : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), expCoeff t k * expCoeff u (n - k)) = expCoeff (t + u) n := by
  unfold expCoeff
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hf : ((n.choose k : ℕ) : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  apply (eq_div_iff hn0).mpr
  rw [← hf]
  field_simp

end DetStructures.VBG
