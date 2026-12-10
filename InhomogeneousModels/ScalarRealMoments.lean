module

public import InhomogeneousModels.ScalarComposition
public import InhomogeneousModels.ScalarBirthContour
public import InhomogeneousModels.ScalarEstimates

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

/-- Reality of all Newton kernel entries of a scalar symbol. -/
def RealScalarKernel (a : Rates) (C : Contour) (f : ℂ → ℂ) : Prop :=
  ∀ x y, toeplitz a C f x y = (toeplitz a C f x y).re

theorem RealScalarKernel.mul {a : Rates} {R : ℝ} {C : Contour} {f g : ℂ → ℂ}
    (hf : RealScalarKernel a C f) (hg : RealScalarKernel a C g)
    (hR : a.spread < R) (hC : RateContour a R C)
    (hf' : DifferentiableOn ℂ f (halfPlane R)) (hg' : DifferentiableOn ℂ g (halfPlane R)) :
    RealScalarKernel a C (fun z => f z * g z) := by
  intro x y
  rw [← lemma34 a R C hR hC f g hf' hg', compose]
  have he : (∑' k, toeplitz a C f x k * toeplitz a C g k y) =
      Complex.ofReal (∑' k, (toeplitz a C f x k).re * (toeplitz a C g k y).re) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    rw [Complex.ofReal_mul, ← hf x k, ← hg k y]
  rw [he, Complex.ofReal_re]

theorem realScalarKernel_bernoulli {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (α : ℝ) : RealScalarKernel a C (bernoulliSymbol α) := by
  intro x y
  rw [lemma312 a R C hR hC α x y, Complex.ofReal_re]

theorem realScalarKernel_geometric {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {β : ℝ} (hβ : 0 ≤ β) (hβR : β * R ≤ 1) :
    RealScalarKernel a C (geometricSymbol β) := by
  intro x y
  rw [lemma313 a R C hR hC β hβ hβR x y, Complex.ofReal_re]

theorem realScalarKernel_birth {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) : RealScalarKernel a C (birthSymbol t) := by
  intro x y
  rw [lemma314 a R C hR hC t x y, Complex.ofReal_re]

/-- Multiplication by the spectral coordinate is the forward difference
in the starting site, with the rate at that site. -/
theorem toeplitz_zmul {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : ContinuousOn f C.trace) (x y : ℕ) :
    toeplitz a C (fun w => w * f w) x y =
      (a.atSite x : ℂ) * (toeplitz a C f x y - toeplitz a C f (x + 1) y) := by
  let J (k : ℕ) (w : ℂ) := p a k w / p a (y + 1) w * f w
  have hJ (k : ℕ) : ContinuousOn (J k) C.trace := by
    apply ContinuousOn.mul _ hf
    exact (differentiable_p a k).continuous.continuousOn.div
      (differentiable_p a (y + 1)).continuous.continuousOn
      (fun _ hw => p_ne_zero_on_trace hC (y + 1) hw)
  have hE : (fun w => p a x w / p a (y + 1) w * (w * f w)) =
      fun w => (a.atSite x : ℂ) * (J x w - J (x + 1) w) := by
    funext w
    dsimp only [J]
    rw [show p a (x + 1) w = p a x w * (1 - w / (a.atSite x : ℂ)) by
      simp only [p, Finset.prod_range_succ]]
    field_simp [a.atSite_ne_zero x]
    ring
  unfold toeplitz
  rw [hE, C.integral_const_mul, C.integral_sub (hJ x) (hJ (x + 1))]
  ring

theorem RealScalarKernel.pow_mul {a : Rates} {R : ℝ} {C : Contour} {f : ℂ → ℂ}
    (hf : RealScalarKernel a C f) (hC : RateContour a R C) (hcont : ContinuousOn f C.trace)
    (j : ℕ) : RealScalarKernel a C (fun z => z ^ j * f z) := by
  induction j with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ j ih =>
    have he : (fun z => z ^ (j + 1) * f z) = fun z => z * (z ^ j * f z) := by
      funext z
      rw [pow_succ']; ring
    intro x y
    have hpow : ContinuousOn (fun z => z ^ j * f z) C.trace :=
      (continuousOn_id.pow j).mul hcont
    rw [he, toeplitz_zmul hC hpow,
      ih x y, ih (x + 1) y, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Proposition 3.8 implies all scalar polynomial moments on a fixed row. -/
theorem toeplitz_re_moment_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x d : ℕ) :
    Summable (fun y : ℕ => |(toeplitz a C f x y).re| * (y + 1 : ℝ) ^ d) := by
  obtain ⟨r, hr, hr', hA⟩ := proposition38_row_decay hR hC hf
  obtain ⟨A, _, hbound⟩ := hA x
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := r) d
    (by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr')).comp_injective Nat.succ_injective
  have hshift : Summable (fun y : ℕ => (y + 1 : ℝ) ^ d * r ^ y) := by
    apply (hs.div_const r).congr
    intro y
    simp only [Function.comp_apply, Nat.cast_succ, pow_succ]
    field_simp [hr.ne']
  apply ((hshift.mul_right A).congr fun y => by ring :
    Summable (fun y : ℕ => A * r ^ y * (y + 1 : ℝ) ^ d)).of_nonneg_of_le
  · intro y
    positivity
  · intro y
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hbound y)) (by positivity)

end InhomogeneousModels
