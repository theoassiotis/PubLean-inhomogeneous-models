module

public import InhomogeneousModels.ContinuousTopProcess
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
namespace InhomogeneousModels

/-- The ordered observation-time determinant statement. Test points may select
any observation layer, and distinct spatial tests at the same time are permitted. -/
def ContinuousOrderedTestDeterminant : Prop :=
  ∀ (a : Rates) (N : ℕ) (C I : Contour), CorrelationContours a C I ∅ ∅ →
    ∀ (m k : ℕ) (times : Fin (m + 1) → ℝ≥0), Monotone times →
      ∀ sites : Fin k → Fin (m + 1) × ℕ,
        Function.Injective (fun i => (times (sites i).1, (sites i).2)) →
          (((packedContinuousPathMeasure a) {ω |
            ∀ i, ∃ j : Fin (N + 1), (ω (times (sites i).1)).data N j = (sites i).2}).toReal : ℂ) =
            Matrix.det (fun i j => rowKernel a C I continuousSymbol (N + 1)
              (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2))

/-- Sorting the time coordinates preserves the inclusion event and simultaneously
permutes the rows and columns of its kernel determinant. -/
theorem continuous_test_of_orderedTest (hordered : ContinuousOrderedTestDeterminant)
    (a : Rates) (N : ℕ) (C I : Contour) (hCI : CorrelationContours a C I ∅ ∅)
    (m : ℕ) (sites : Fin (m + 1) → ℝ≥0 × ℕ) (hsites : Function.Injective sites) :
    (((packedContinuousPathMeasure a) {ω |
      ∀ i, ∃ j : Fin (N + 1), (ω (sites i).1).data N j = (sites i).2}).toReal : ℂ) =
        Matrix.det (fun i j => rowKernel a C I continuousSymbol (N + 1) (sites i) (sites j)) := by
  let e := Tuple.sort (fun i => (sites i).1)
  let times : Fin (m + 1) → ℝ≥0 := fun i => (sites (e i)).1
  let tests : Fin (m + 1) → Fin (m + 1) × ℕ := fun i => (i, (sites (e i)).2)
  have htimes : Monotone times := Tuple.monotone_sort (fun i => (sites i).1)
  have hinj : Function.Injective (fun i => (times (tests i).1, (tests i).2)) := by
    change Function.Injective (fun i => sites (e i))
    exact hsites.comp e.injective
  have h := hordered a N C I hCI m (m + 1) times htimes tests hinj
  change (((packedContinuousPathMeasure a) {ω |
      ∀ i, ∃ j : Fin (N + 1), (ω (sites (e i)).1).data N j = (sites (e i)).2}).toReal : ℂ) =
        Matrix.det (fun i j => rowKernel a C I continuousSymbol (N + 1) (sites (e i)) (sites (e j))) at h
  have hset : {ω : ℝ≥0 → InfiniteArray |
      ∀ i, ∃ j : Fin (N + 1), (ω (sites (e i)).1).data N j = (sites (e i)).2} =
      {ω : ℝ≥0 → InfiniteArray |
        ∀ i, ∃ j : Fin (N + 1), (ω (sites i).1).data N j = (sites i).2} := by
    ext ω
    exact e.forall_congr_right (q := fun i =>
      ∃ j : Fin (N + 1), (ω (sites i).1).data N j = (sites i).2)
  rw [hset] at h
  exact h.trans (Matrix.det_submatrix_equiv_self e
    (fun i j => rowKernel a C I continuousSymbol (N + 1) (sites i) (sites j)))

/-- The ordered-time test determinant is the sole additional input needed
to finish the exact continuous part of Theorem 2.14. -/
theorem theorem214Continuous_of_orderedTest
    (hordered : ContinuousOrderedTestDeterminant) : Theorem214Continuous := by
  intro a
  obtain ⟨hpath, hcontours, hmarkov⟩ := theorem214Continuous_markov a
  refine ⟨packedContinuousPathMeasure a, hpath, hcontours, ?_⟩
  intro horizon C I hCI N
  obtain ⟨hdet, hstochastic, hfdd⟩ := hmarkov horizon C I hCI N
  refine ⟨hdet, hstochastic, hfdd, ?_⟩
  intro m sites hsites htimes
  exact continuous_test_of_orderedTest hordered a N C I hCI m sites hsites

end InhomogeneousModels
