module

public import DetStructures.Statements
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Elementary Doob transform algebra with genuine summability assumptions.
Weighted harmonicity proves normalization; endpoint cancellation transfers
Chapman–Kolmogorov together with its summability. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DoobTransform

/-- The literal positive-function transform of a real transition density. -/
def transform {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (t : ℝ) (x y : α) : ℝ := h y / h x * P t x y

/-- Harmonicity normalizes an individual transformed row. -/
theorem countingProbability {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hpos : ∀ x, 0 < h x) (t : ℝ) (x : α)
    (hP : ∀ y, 0 ≤ P t x y)
    (hh : HasSum (fun y => P t x y * h y) (h x)) :
    CountingProbability (transform P h t x) := by
  have hs : HasSum (transform P h t x) 1 := by
    convert hh.mul_right (h x)⁻¹ using 1
    · funext y
      simp only [transform, div_eq_mul_inv]
      ring
    · exact (mul_inv_cancel₀ (hpos x).ne').symm
  exact ⟨fun y => mul_nonneg (div_nonneg (hpos y).le (hpos x).le) (hP y),
    hs.summable, hs.tsum_eq⟩

/-- Cancellation of the positive intermediate weight preserves the actual
Chapman–Kolmogorov sum, including convergence of its series. -/
theorem chapmanKolmogorov_hasSum {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hpos : ∀ x, 0 < h x) (s t : ℝ) (x y : α)
    (hCK : HasSum (fun z => P s x z * P t z y) (P (s + t) x y)) :
    HasSum (fun z => transform P h s x z * transform P h t z y)
      (transform P h (s + t) x y) := by
  convert hCK.mul_left (h y / h x) using 1
  · funext z
    simp only [transform]
    have hz := (hpos z).ne'
    field_simp
  · rfl

/-- A positive harmonic function transforms a nonnegative transition
semigroup into a stochastic semigroup. Every analytic input is explicit;
normalization and transformed summability are conclusions. -/
theorem stochasticSemigroup {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hpos : ∀ x, 0 < h x)
    (hP : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ P t x y)
    (hzero : ∀ x y, P 0 x y = delta x y)
    (hCK : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x y,
      HasSum (fun z => P s x z * P t z y) (P (s + t) x y))
    (hh : ∀ t, 0 ≤ t → ∀ x, HasSum (fun y => P t x y * h y) (h x)) :
    StochasticSemigroup (transform P h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x y
    exact mul_nonneg (div_nonneg (hpos y).le (hpos x).le) (hP t ht x y)
  · intro t ht x
    exact (countingProbability P h hpos t x (hP t ht x) (hh t ht x)).2
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp [transform, hzero, delta, (hpos x).ne']
    · simp [transform, hzero, delta, hxy]
  · intro s t hs ht x y
    have hsum := chapmanKolmogorov_hasSum P h hpos s t x y (hCK s t hs ht x y)
    exact ⟨hsum.summable, hsum.tsum_eq.symm⟩

end DetStructures.DoobTransform
