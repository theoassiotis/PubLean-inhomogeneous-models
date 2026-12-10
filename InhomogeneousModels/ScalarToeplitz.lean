module

public import InhomogeneousModels.ScalarContour
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

theorem Rates.lower_le (a : Rates) (k : ℕ) : a.lower ≤ a.atSite k :=
  csInf_le a.boundedBelow (mem_range_self k)

theorem Rates.le_upper (a : Rates) (k : ℕ) : a.atSite k ≤ a.upper :=
  le_csSup a.boundedAbove (mem_range_self k)

theorem Rates.atSite_pos (a : Rates) (k : ℕ) : 0 < a.atSite k :=
  a.lowerPositive.trans_le (a.lower_le k)

theorem Rates.atSite_ne_zero (a : Rates) (k : ℕ) : (a.atSite k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (a.atSite_pos k).ne'

theorem Rates.spread_nonneg (a : Rates) : 0 ≤ a.spread :=
  sub_nonneg.mpr ((a.lower_le 0).trans (a.le_upper 0))

@[simp] theorem p_zero (a : Rates) (z : ℂ) : p a 0 z = 1 := by
  simp [p]

theorem p_succ (a : Rates) (n : ℕ) (z : ℂ) :
    p a (n + 1) z = p a n z * (1 - z / (a.atSite n : ℂ)) := by
  simp only [p, Finset.prod_range_succ]

theorem differentiable_p (a : Rates) (n : ℕ) : Differentiable ℂ (p a n) := by
  induction n with
  | zero =>
    rw [show p a 0 = fun _ => 1 from funext (p_zero a)]
    exact differentiable_const 1
  | succ n ih =>
    rw [show p a (n + 1) = fun z => p a n z * (1 - z / (a.atSite n : ℂ)) from funext (p_succ a n)]
    exact ih.mul (Differentiable.sub (differentiable_const 1) (differentiable_id.div_const _))

theorem p_ne_zero_of_ne_rates (a : Rates) (n : ℕ) {z : ℂ}
    (h : ∀ k < n, z ≠ (a.atSite k : ℂ)) : p a n z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun hz => h k (Finset.mem_range.mp hk)
    ((div_eq_iff (a.atSite_ne_zero k)).mp hz.symm |>.trans (one_mul _)))

theorem p_ne_zero_on_trace {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    (n : ℕ) {z : ℂ} (hz : z ∈ C.trace) : p a n z ≠ 0 :=
  p_ne_zero_of_ne_rates a n (fun k _ he => (hC.2 k).1 (he ▸ hz))

/-- A zero of a rate polynomial cancels the corresponding simple factor. -/
theorem p_div_eq_prod_Ico {a : Rates} {x y : ℕ} (hxy : y ≤ x) {z : ℂ} (hz : p a y z ≠ 0) :
    p a x z / p a y z = ∏ k ∈ Finset.Ico y x, (1 - z / (a.atSite k : ℂ)) := by
  apply (div_eq_iff hz).2
  rw [mul_comm]
  exact (Finset.prod_range_mul_prod_Ico _ hxy).symm

/-- The zero below the diagonal in (30), by cancellation and the closed-contour theorem. -/
theorem toeplitz_eq_zero_of_lt {a : Rates} {R : ℝ} {C : Contour} {f : ℂ → ℂ}
    (hC : RateContour a R C) (hf : DifferentiableOn ℂ f (halfPlane R))
    {x y : ℕ} (hxy : y < x) : toeplitz a C f x y = 0 := by
  unfold toeplitz
  have heq : Set.EqOn (fun z => p a x z / p a (y + 1) z * f z)
      (fun z => (∏ k ∈ Finset.Ico (y + 1) x, (1 - z / (a.atSite k : ℂ))) * f z) C.trace :=
    fun z hz => congrArg (· * f z) (p_div_eq_prod_Ico hxy (p_ne_zero_on_trace hC (y + 1) hz))
  rw [C.integral_congr heq, C.integral_eq_zero_of_differentiableOn (convex_halfPlane R)
    (isOpen_halfPlane R) (fun _ hz => hC.1 (Or.inl hz)), mul_zero]
  have hprod : Differentiable ℂ (fun z : ℂ =>
      ∏ k ∈ Finset.Ico (y + 1) x, (1 - z / (a.atSite k : ℂ))) := by
    apply Differentiable.fun_finsetProd
    intro k _
    exact Differentiable.sub (differentiable_const 1) (differentiable_id.div_const _)
  exact hprod.differentiableOn.mul hf

namespace Contour

                                                                               
theorem integral_mul_inv_sub (C : Contour) {s : Set ℂ} {f : ℂ → ℂ} {u : ℂ}
    (hs : Convex ℝ s) (ho : IsOpen s) (hC : C.trace ⊆ s) (hu : u ∈ C.inside)
    (hus : u ∈ s) (hf : DifferentiableOn ℂ f s) :
    C.integral (fun w => f w * (w - u)⁻¹) = f u := by
  have hds := (Complex.differentiableOn_dslope (f := f) (ho.mem_nhds hus)).2 hf
  have hinv : ContinuousOn (fun w => (w - u)⁻¹) C.trace := by
    have hsub : ContinuousOn (fun w => w - u) C.trace := continuousOn_id.sub continuousOn_const
    exact hsub.inv₀ (fun w hw => sub_ne_zero.mpr (fun he => hu.1 (he ▸ hw)))
  have hcont : ContinuousOn (fun w => f u * (w - u)⁻¹) C.trace :=
    continuousOn_const.mul hinv
  have heq : Set.EqOn (fun w => f w * (w - u)⁻¹)
      (fun w => dslope f u w + f u * (w - u)⁻¹) C.trace := by
    intro w hw
    have hwu : w ≠ u := fun he => hu.1 (he ▸ hw)
    simp only [dslope_of_ne f hwu, slope, smul_eq_mul, vsub_eq_sub]
    ring
  rw [C.integral_congr heq, C.integral_add (hds.continuousOn.mono hC) hcont,
    C.integral_eq_zero_of_differentiableOn hs ho hC hds, C.integral_const_mul,
    C.integral_inv_sub_of_inside hu, zero_add, mul_one]

end Contour

end InhomogeneousModels
