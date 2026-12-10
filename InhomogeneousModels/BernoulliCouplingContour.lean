module

public import InhomogeneousModels.BernoulliCouplingNormalized

/-! Identify the recursively constructed scalar entries with the paper's
contour entries. Consequently the finite-schedule block determinant in
Proposition 5.10 is literally the one built from `T` of its Bernoulli symbol,
not an abstract surrogate kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- The finite Bernoulli symbol, in chronological/backward-recursion order. -/
def scheduleSymbol : List ℝ → ℂ → ℂ
  | [], _ => 1
  | α :: steps, z => bernoulliSymbol α z * scheduleSymbol steps z

theorem scheduleSymbol_eq_packedSymbol (steps : List ℝ) :
    scheduleSymbol steps = packedSymbol steps [] 0 := by
  funext z
  induction steps with
  | nil => simp [scheduleSymbol, packedSymbol, birthSymbol]
  | cons α steps ih => simp [scheduleSymbol, packedSymbol, bernoulliSymbol, ih, mul_assoc]

theorem differentiable_scheduleSymbol (steps : List ℝ) :
    Differentiable ℂ (scheduleSymbol steps) := by
  induction steps with
  | nil => exact differentiable_const _
  | cons α steps ih => exact (differentiable_bernoulliSymbol α).mul ih

private theorem ofReal_delta (x y : ℕ) : ((delta x y : ℝ) : ℂ) = delta x y := by
  by_cases h : x = y <;> simp [delta, h]

private theorem compose_bernoulli_complex (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℂ) (x y : ℕ) :
    compose (fun x z => (bernoulliMass a α x z : ℂ)) K x y =
      ((1 - α * a.atSite x : ℝ) : ℂ) * K x y + ((α * a.atSite x : ℝ) : ℂ) * K (x + 1) y := by
  have hm (z : ℕ) : (bernoulliMass a α x z : ℂ) =
      ((1 - α * a.atSite x : ℝ) : ℂ) * delta x z +
        ((α * a.atSite x : ℝ) : ℂ) * delta (x + 1) z := by
    rw [bernoulliMass_eq_atoms]
    push_cast
    simp only [ofReal_delta]
  have hs (z : ℕ) (b : ℂ) : Summable (fun k => b * delta z k * K k y) := by
    apply (hasSum_single z (fun k hk => ?_)).summable
    simp [delta, Ne.symm hk]
  unfold compose
  simp_rw [hm, add_mul]
  rw [(hs x _).tsum_add (hs (x + 1) _)]
  simp [delta]

/-- Every scalar entry in the scheduled Q determinant equals the exact
Toeplitz contour entry for the finite product symbol. -/
theorem scalarKernel_eq_toeplitz {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : List ℝ) (x y : ℕ) :
    (scalarKernel a steps x y : ℂ) = toeplitz a C (scheduleSymbol steps) x y := by
  have hR0 : 0 < R := a.spread_nonneg.trans_lt hR
  induction steps generalizing x with
  | nil =>
    have h := lemma312 a R C hR0 hC 0 x y
    have hd : bernoulliMass a 0 x y = (delta x y : ℝ) := by
      rw [bernoulliMass_eq_atoms]
      simp
    have hz : bernoulliSymbol 0 = (fun _ : ℂ => 1) := by
      funext z; simp [bernoulliSymbol]
    rw [hz, hd] at h
    exact h.symm
  | cons α steps ih =>
    have hf := (differentiable_bernoulliSymbol α).differentiableOn (s := halfPlane R)
    have hg := (differentiable_scheduleSymbol steps).differentiableOn (s := halfPlane R)
    have h := lemma34 a R C hR hC _ _ hf hg x y
    have he : toeplitz a C (bernoulliSymbol α) = fun u v => (bernoulliMass a α u v : ℂ) := by
      funext u v
      exact lemma312 a R C hR0 hC α u v
    rw [he, compose_bernoulli_complex] at h
    rw [← ih x, ← ih (x + 1)] at h
    simpa only [scalarKernel, prepend, Complex.ofReal_add, Complex.ofReal_mul, scheduleSymbol] using h

/-- The literal contour scalar kernel used in Definition 5.3, with its real
values supplied by the independent Bernoulli transition law. -/
def contourScalarKernel (a : Rates) (C : Contour) (steps : List ℝ) (x y : ℕ) : ℝ :=
  (toeplitz a C (scheduleSymbol steps) x y).re

theorem contourScalarKernel_eq {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : List ℝ) :
    contourScalarKernel a C steps = scalarKernel a steps := by
  funext x y
  unfold contourScalarKernel
  rw [← scalarKernel_eq_toeplitz hR hC]
  rfl

/-- Proposition 5.10 for the exact contour entries in its Q determinant. -/
theorem contour_blockKernel_eq_killedProcessMass {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {n : ℕ}
    (steps : List ℝ) (q r : State n) :
    blockKernel a (contourScalarKernel a C steps) q.val.1.val r.val.1.val
      q.val.2.val r.val.2.val = killedProcessMass a steps q r := by
  rw [contourScalarKernel_eq hR hC]
  exact Q_eq_killedProcessMass a steps q r

end BernoulliCoupling
end InhomogeneousModels
