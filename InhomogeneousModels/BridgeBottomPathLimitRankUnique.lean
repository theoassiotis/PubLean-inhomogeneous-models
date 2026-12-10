module

public import InhomogeneousModels.BridgeBottomPathLimitUnique

/-! Uniqueness from the nonempty ranked correlation tests in Theorem 2.50. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set

namespace InhomogeneousModels.BridgeScalar

open FiniteConfiguration

/-- Almost-sure recovery of occupied sites makes the indexed ranked tests
sufficient to determine the entire occupation law. -/
theorem occupationLaw_eq_of_rank_tests {m M : ℕ} (μ ν : ProbabilityMeasure (Occupation m))
    (hμ : ∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1), ∀ x,
      η (r,x) = true ↔ ∃ i, readRank M r i η = x)
    (hν : ∀ᵐ η ∂(ν : Measure (Occupation m)), ∀ r : Fin (m+1), ∀ x,
      η (r,x) = true ↔ ∃ i, readRank M r i η = x)
    (h : ∀ (k : ℕ) (sites : Fin (k+1) → Sites m), Function.Injective sites →
      ((μ : Measure (Occupation m))
        {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}).toReal =
      ((ν : Measure (Occupation m))
        {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}).toReal) : μ = ν := by
  apply measure_eq_of_inclusion
  intro S
  by_cases hS : S.Nonempty
  · have hc : Fintype.card S ≠ 0 := by
      simpa only [Fintype.card_coe] using Finset.card_ne_zero.mpr hS
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
    let e : Fin (k+1) ≃ S := (Fintype.equivFinOfCardEq hk).symm
    let sites : Fin (k+1) → Sites m := fun i => (e i).val
    let E : Set (Occupation m) := {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}
    have he (ξ : ProbabilityMeasure (Occupation m)) (hξ : ∀ᵐ η ∂(ξ : Measure (Occupation m)),
        ∀ r : Fin (m+1), ∀ x, η (r,x) = true ↔ ∃ i, readRank M r i η = x) :
        inclusion S =ᵐ[(ξ : Measure (Occupation m))] E := by
      filter_upwards [hξ] with η hη
      apply propext
      change (∀ x ∈ S, η x = true) ↔ ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2
      constructor
      · intro ho i
        exact (hη (sites i).1 (sites i).2).mp (ho (sites i) (e i).property)
      · intro hr x hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        have hsite : sites i = x := congrArg Subtype.val hi
        rw [← hsite]
        exact (hη (sites i).1 (sites i).2).mpr (hr i)
    rw [measure_congr (he μ hμ), measure_congr (he ν hν)]
    exact h k sites (Subtype.val_injective.comp e.injective)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    have he : inclusion (∅ : Finset (Sites m)) = Set.univ := by simp [FiniteConfiguration.inclusion]
    rw [he, measure_univ, measure_univ]

/-- The limiting occupation law in Theorem 2.50 is determined by the
nonempty injectively indexed determinants of its ranked correlation events. -/
theorem occupationLaw_eq_of_rank_correlations {m M : ℕ} (μ ν : ProbabilityMeasure (Occupation m))
    (K : Sites m → Sites m → ℂ)
    (hμ : ∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1), ∀ x,
      η (r,x) = true ↔ ∃ i, readRank M r i η = x)
    (hν : ∀ᵐ η ∂(ν : Measure (Occupation m)), ∀ r : Fin (m+1), ∀ x,
      η (r,x) = true ↔ ∃ i, readRank M r i η = x)
    (hcμ : ∀ (k : ℕ) (sites : Fin (k+1) → Sites m), Function.Injective sites →
      (((μ : Measure (Occupation m))
        {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}).toReal : ℂ) =
          Matrix.det (fun i j => K (sites i) (sites j)))
    (hcν : ∀ (k : ℕ) (sites : Fin (k+1) → Sites m), Function.Injective sites →
      (((ν : Measure (Occupation m))
        {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}).toReal : ℂ) =
          Matrix.det (fun i j => K (sites i) (sites j))) : μ = ν :=
  occupationLaw_eq_of_rank_tests μ ν hμ hν fun k sites hinj =>
    Complex.ofReal_injective ((hcμ k sites hinj).trans (hcν k sites hinj).symm)

end InhomogeneousModels.BridgeScalar
