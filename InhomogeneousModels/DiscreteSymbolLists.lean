module

public import InhomogeneousModels.Dynamics

@[expose] public section

open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

private def bernoulliParameter : DiscreteStep → Option ℝ
  | .bernoulli α => some α
  | .geometric _ => none

private def geometricParameter : DiscreteStep → Option ℝ
  | .bernoulli _ => none
  | .geometric β => some β

private theorem listSymbol_eq_packedSymbol (l : List DiscreteStep) (z : ℂ) :
    (l.map (fun s => s.symbol z)).prod =
      packedSymbol (l.filterMap bernoulliParameter) (l.filterMap geometricParameter) 0 z := by
  induction l with
  | nil => simp [packedSymbol, birthSymbol]
  | cons step l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases step <;> simp only [packedSymbol, DiscreteStep.symbol, List.filterMap_cons,
      bernoulliParameter, geometricParameter, List.map_cons, List.prod_cons] <;> ring

/-- Split a finite time window into lists of Bernoulli and geometric factors,
retaining every occurrence even when parameter values repeat. -/
theorem exists_discreteSymbol_packedSymbol (steps : ℕ → DiscreteStep) (s t : ℕ) :
    ∃ α β : List ℝ, discreteSymbol steps s t = packedSymbol α β 0 ∧
      {r | r ∈ α} = bernoulliParameters steps s t ∧
      {r | r ∈ β} = geometricParameters steps s t := by
  classical
  let l := (Finset.Ico s t).toList.map steps
  refine ⟨l.filterMap bernoulliParameter, l.filterMap geometricParameter, ?_, ?_, ?_⟩
  · funext z
    rw [← listSymbol_eq_packedSymbol, discreteSymbol]
    simp only [l, List.map_map, Finset.prod_map_toList, Function.comp_apply]
  · ext r
    simp only [Set.mem_ofPred_eq, bernoulliParameters, List.mem_filterMap, l, List.mem_map,
      Finset.mem_toList, Finset.mem_Ico]
    constructor
    · rintro ⟨v, ⟨i, ⟨hi, hit⟩, rfl⟩, h⟩
      refine ⟨i, hi, hit, ?_⟩
      cases hv : steps i <;> simp_all [bernoulliParameter]
    · rintro ⟨i, hi, hit, h⟩
      exact ⟨.bernoulli r, ⟨i, ⟨hi, hit⟩, h⟩, rfl⟩
  · ext r
    simp only [Set.mem_ofPred_eq, geometricParameters, List.mem_filterMap, l, List.mem_map,
      Finset.mem_toList, Finset.mem_Ico]
    constructor
    · rintro ⟨v, ⟨i, ⟨hi, hit⟩, rfl⟩, h⟩
      refine ⟨i, hi, hit, ?_⟩
      cases hv : steps i <;> simp_all [geometricParameter]
    · rintro ⟨i, hi, hit, h⟩
      exact ⟨.geometric r, ⟨i, ⟨hi, hit⟩, h⟩, rfl⟩

/-- The finite time windows compose in chronological order. -/
theorem discreteSymbol_mul (steps : ℕ → DiscreteStep) {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) (z : ℂ) :
    discreteSymbol steps r s z * discreteSymbol steps s t z = discreteSymbol steps r t z :=
  Finset.prod_Ico_consecutive (fun k => (steps k).symbol z) hrs hst

end InhomogeneousModels
