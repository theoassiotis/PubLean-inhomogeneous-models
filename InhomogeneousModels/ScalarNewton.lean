module

public import InhomogeneousModels.ScalarToeplitz

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

private theorem toeplitz_symbol_add {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f g : ℂ → ℂ} (hf : ContinuousOn f C.trace)
    (hg : ContinuousOn g C.trace) (x y : ℕ) :
    toeplitz a C (fun z => f z + g z) x y = toeplitz a C f x y + toeplitz a C g x y := by
  have hratio : ContinuousOn (fun z => p a x z / p a (y + 1) z) C.trace :=
    (differentiable_p a x).continuous.continuousOn.div
      (differentiable_p a (y + 1)).continuous.continuousOn
      (fun z hz => p_ne_zero_on_trace hC (y + 1) hz)
  simp only [toeplitz, mul_add]
  rw [C.integral_add (f := fun z => p a x z / p a (y + 1) z * f z)
    (g := fun z => p a x z / p a (y + 1) z * g z) (hratio.mul hf) (hratio.mul hg), mul_add]

private theorem toeplitz_symbol_mul_const (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (c : ℂ) (x y : ℕ) :
    toeplitz a C (fun z => c * f z) x y = c * toeplitz a C f x y := by
  have heq : (fun z => p a x z / p a (y + 1) z * (c * f z)) =
      (fun z => c * (p a x z / p a (y + 1) z * f z)) := by
    funext z
    ring
  rw [toeplitz, heq, C.integral_const_mul, toeplitz]
  ring

theorem toeplitz_mul_p_left (a : Rates) (C : Contour) (f : ℂ → ℂ) (x y : ℕ) :
    toeplitz a C (fun z => p a x z * f z) 0 y = toeplitz a C f x y := by
  unfold toeplitz
  congr 1
  congr 1
  funext z
  simp [div_eq_mul_inv, mul_left_comm, mul_assoc]

theorem toeplitz_symbol_p_sum {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (c : ℕ → ℂ) {g : ℂ → ℂ} (hg : ContinuousOn g C.trace)
    (n y : ℕ) :
    toeplitz a C (fun z => (∑ m ∈ Finset.range n, p a m z * c m) * g z) 0 y =
      ∑ m ∈ Finset.range n, c m * toeplitz a C g m y := by
  induction n with
  | zero => simp [toeplitz]
  | succ n ih =>
    simp only [Finset.sum_range_succ, add_mul]
    rw [toeplitz_symbol_add hC, ih]
    · congr 1
      have heq : (fun z => p a n z * c n * g z) = (fun z => c n * (p a n z * g z)) := by
        funext z
        ring
      rw [heq, toeplitz_symbol_mul_const, toeplitz_mul_p_left]
    · exact (continuousOn_finsetSum _ (fun m _ =>
        (differentiable_p a m).continuous.continuousOn.mul continuousOn_const)).mul hg
    · exact ((differentiable_p a n).continuous.continuousOn.mul continuousOn_const).mul hg

end InhomogeneousModels
