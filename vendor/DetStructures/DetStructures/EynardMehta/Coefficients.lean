module
public import DetStructures.EynardMehta.PrincipalMinors

/-! Uniqueness of the finite multiaffine generating coefficients, by subset
sums and finite induction. No correlation formula is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

/-- Actual finite multiaffine generating polynomial, viewed by evaluation. -/
def multiaffine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ s : Finset ι, c s * ∏ i ∈ s, f i

theorem prod_indicator {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    (∏ i ∈ t, (if i ∈ s then (1 : ℝ) else 0)) = if t ⊆ s then 1 else 0 := by
  by_cases h : t ⊆ s
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    exact ite_eq_left (h hi)
  · rw [ite_eq_right h]
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (ite_eq_right his)

theorem multiaffine_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (s : Finset ι) :
    multiaffine c (fun i => if i ∈ s then 1 else 0) = ∑ t ∈ s.powerset, c t := by
  unfold multiaffine
  simp_rw [prod_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun t : Finset ι => t ⊆ s) = s.powerset := by
    ext t
    simp
  rw [he]

/-- Values of a multiaffine polynomial determine every finite subset coefficient. -/
theorem multiaffine_coefficients_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : Finset ι → ℝ) (h : ∀ f : ι → ℝ, multiaffine c f = multiaffine d f) : c = d := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := h (fun i => if i ∈ s then 1 else 0)
    rw [multiaffine_indicator, multiaffine_indicator] at he
    have hr : (∑ t ∈ s.powerset.erase s, c t) = ∑ t ∈ s.powerset.erase s, d t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hmem := Finset.mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmem.2, hmem.1⟩)
    have hc := Finset.sum_erase_add s.powerset c (Finset.mem_powerset.mpr (Finset.Subset.refl s))
    have hd := Finset.sum_erase_add s.powerset d (Finset.mem_powerset.mpr (Finset.Subset.refl s))
    linarith

end DetStructures.EynardMehta
