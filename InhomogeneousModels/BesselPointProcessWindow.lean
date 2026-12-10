module

public import InhomogeneousModels.BesselPointProcessInclusion
public import Mathlib.Topology.Clopen

/-! Finite Boolean cylinder probabilities from inclusion probabilities.
Successive subtraction below is finite inclusion--exclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselPointProcess

/-- Occupied sites S and vacant sites F in a finite Boolean cylinder. -/
def pattern (S F : Finset ℤ) : Set Config :=
  {η | (∀ x ∈ S, η x = true) ∧ ∀ x ∈ F, η x = false}

theorem occupied_isClopen (x : ℤ) : IsClopen {η : Config | η x = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply x)

theorem vacant_isClopen (x : ℤ) : IsClopen {η : Config | η x = false} :=
  (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply x)

theorem inclusion_isClopen (S : Finset ℤ) : IsClopen (inclusion S) := by
  have he : inclusion S = ⋂ x ∈ S, {η : Config | η x = true} := by ext η; simp [inclusion]
  rw [he]
  exact isClopen_biInter_finset (fun x hx => occupied_isClopen x)

theorem pattern_isClopen (S F : Finset ℤ) : IsClopen (pattern S F) := by
  have he : pattern S F = inclusion S ∩ ⋂ x ∈ F, {η : Config | η x = false} := by
    ext η; simp [pattern, inclusion]
  rw [he]
  exact (inclusion_isClopen S).inter (isClopen_biInter_finset (fun x hx => vacant_isClopen x))

theorem pattern_measurable (S F : Finset ℤ) : MeasurableSet (pattern S F) :=
  (pattern_isClopen S F).isClosed.measurableSet

theorem pattern_empty (S : Finset ℤ) : pattern S ∅ = inclusion S := by ext η; simp [pattern, inclusion]

theorem pattern_inter_occupied (S F : Finset ℤ) (x : ℤ) :
    pattern S F ∩ {η : Config | η x = true} = pattern (insert x S) F := by
  ext η
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, pattern, Finset.mem_insert, forall_eq_or_imp]
  tauto

theorem pattern_sdiff_occupied (S F : Finset ℤ) (x : ℤ) :
    pattern S F \ {η : Config | η x = true} = pattern S (insert x F) := by
  ext η
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, pattern, Finset.mem_insert, forall_eq_or_imp]
  cases η x <;> simp

/-- The elementary finite inclusion--exclusion step, with ordinary real
subtraction justified by finite probability mass. -/
theorem pattern_mass_insert (μ : Measure Config) [IsFiniteMeasure μ]
    (S F : Finset ℤ) (x : ℤ) :
    (μ (pattern S (insert x F))).toReal =
      (μ (pattern S F)).toReal - (μ (pattern (insert x S) F)).toReal := by
  have h := measureReal_inter_add_sdiff (μ := μ) (s := pattern S F)
    (t := {η : Config | η x = true}) ((occupied_isClopen x).isClosed.measurableSet)
  rw [pattern_inter_occupied, pattern_sdiff_occupied] at h
  change (μ (pattern (insert x S) F)).toReal +
    (μ (pattern S (insert x F))).toReal = (μ (pattern S F)).toReal at h
  linarith

/-- Convergence of all inclusion probabilities implies convergence of every
finite Boolean cylinder, by finite inclusion--exclusion. -/
theorem pattern_limit_exists (μ : ℕ → Measure Config) [∀ n, IsProbabilityMeasure (μ n)]
    (hinc : ∀ S : Finset ℤ, ∃ r : ℝ, Tendsto (fun n => (μ n (inclusion S)).toReal) atTop (𝓝 r))
    (S F : Finset ℤ) : ∃ r : ℝ, Tendsto (fun n => (μ n (pattern S F)).toReal) atTop (𝓝 r) := by
  induction F using Finset.induction_on generalizing S with
  | empty => simpa only [pattern_empty] using hinc S
  | @insert x F hx ih =>
    obtain ⟨p, hp⟩ := ih S
    obtain ⟨q, hq⟩ := ih (insert x S)
    refine ⟨p - q, ?_⟩
    simpa only [pattern_mass_insert] using hp.sub hq

end BesselPointProcess
end InhomogeneousModels
