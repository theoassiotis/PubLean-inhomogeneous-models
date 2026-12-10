module

public import KM.DoobTransform
public import KM.KilledSemigroup

/-! Actual stochastic semigroups of both recursively normalized killed
KM kernels. Chapman--Kolmogorov is supplied by `KilledSemigroup`, and all
row normalizations are supplied by proved recursive harmonicity. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal
namespace KM.DoobTransform

theorem scale_zero {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hh : ∀ x, h x ≠ 0) (hzero : ∀ x y, P 0 x y = DetStructures.delta x y)
    (x y : α) : scale (P 0) h h x y = DetStructures.delta x y := by
  classical
  rw [scale, hzero]
  by_cases hxy : x = y
  · subst y
    simp [DetStructures.delta, hh x]
  · simp [DetStructures.delta, hxy]

/-- Scaling an actually convergent convolution preserves its `HasSum`.
The middle harmonic value is canceled pointwise using its proved positivity. -/
theorem scale_add_hasSum {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hh : ∀ x, h x ≠ 0) (s t : ℝ) (x y : α)
    (hadd : HasSum (fun z => P s x z * P t z y) (P (s + t) x y)) :
    HasSum (fun z => scale (P s) h h x z * scale (P t) h h z y)
      (scale (P (s + t)) h h x y) := by
  convert hadd.mul_right (h y / h x) using 1
  · funext z
    exact scale_product _ _ _ _ _ hh hh x z y
  · simp only [scale, div_eq_mul_inv, mul_assoc]

theorem original_zero (E : BoundedPaths.Environment) (n : ℕ)
    (x y : Chamber E.rates.lattice (n + 1)) :
    original E.rates E.halfLine n 0 x y = DetStructures.delta x y :=
  scale_zero _ _ (fun x => ((RecursiveHarmonic.positive E.positive E.halfLine n).1 x).ne')
    (KilledSemigroup.bounded_kmDet_zero E false (n + 1)) x y

theorem lower_zero (E : BoundedPaths.Environment) (n : ℕ)
    (x y : Chamber E.rates.lattice n) :
    lower E.rates E.halfLine n 0 x y = DetStructures.delta x y :=
  scale_zero _ _ (fun x => (NormalizedLinks.lower_pos E.positive E.halfLine n x).ne')
    (KilledSemigroup.bounded_kmDet_zero E true n) x y

theorem original_add_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice (n + 1)) :
    HasSum (fun z => original E.rates E.halfLine n s x z * original E.rates E.halfLine n t z y)
      (original E.rates E.halfLine n (s + t) x y) :=
  scale_add_hasSum _ _
    (fun x => ((RecursiveHarmonic.positive E.positive E.halfLine n).1 x).ne') s t x y
    (KilledSemigroup.bounded_kmDet_hasSum E false (n + 1) s t hs ht x y)

theorem lower_add_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice n) :
    HasSum (fun z => lower E.rates E.halfLine n s x z * lower E.rates E.halfLine n t z y)
      (lower E.rates E.halfLine n (s + t) x y) :=
  scale_add_hasSum _ _
    (fun x => (NormalizedLinks.lower_pos E.positive E.halfLine n x).ne') s t x y
    (KilledSemigroup.bounded_kmDet_hasSum E true n s t hs ht x y)

theorem original_stochasticSemigroup (E : BoundedPaths.Environment) (n : ℕ) :
    DetStructures.StochasticSemigroup (original E.rates E.halfLine n) := by
  refine ⟨original_nonneg E n, ?_, original_zero E n, ?_⟩
  · intro t ht x
    exact ⟨(original_hasSum E n t ht x).summable, (original_hasSum E n t ht x).tsum_eq⟩
  · intro s t hs ht x y
    exact ⟨(original_add_hasSum E n s t hs ht x y).summable,
      (original_add_hasSum E n s t hs ht x y).tsum_eq.symm⟩

theorem lower_stochasticSemigroup (E : BoundedPaths.Environment) (n : ℕ) :
    DetStructures.StochasticSemigroup (lower E.rates E.halfLine n) := by
  refine ⟨lower_nonneg E n, ?_, lower_zero E n, ?_⟩
  · intro t ht x
    exact ⟨(lower_hasSum E n t ht x).summable, (lower_hasSum E n t ht x).tsum_eq⟩
  · intro s t hs ht x y
    exact ⟨(lower_add_hasSum E n s t hs ht x y).summable,
      (lower_add_hasSum E n s t hs ht x y).tsum_eq.symm⟩

theorem dual_stochasticSemigroup (E : BoundedPaths.Environment) (n : ℕ) :
    DetStructures.StochasticSemigroup (dual E.rates E.halfLine n) :=
  lower_stochasticSemigroup E (n + 1)

end KM.DoobTransform
