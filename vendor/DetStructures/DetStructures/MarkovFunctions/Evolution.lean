module
public import DetStructures.MarkovFunctions.Projection

/-! Linked initial distributions and their one-time evolution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.MarkovFunctions
variable {α β : Type*}

/-- Support of a link turns its mixture into the pointwise fibre density. -/
theorem linked_density (π : α → β) (L : β → α → ℝ)
    (hsupport : ∀ b a, π a ≠ b → L b a = 0) (μ : β → ℝ) (a : α) :
    (∑' b, μ b * L b a) = μ (π a) * L (π a) a := by
  rw [tsum_eq_single (π a)]
  intro b hb
  rw [hsupport b a (Ne.symm hb), mul_zero]

theorem linked_countingProbability (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    {μ : β → ℝ} (hμ : CountingProbability μ) :
    CountingProbability (fun a => μ (π a) * L (π a) a) := by
  have hm := countingProbability_mixture hμ hL
  simpa only [linked_density π L hsupport] using hm

/-- Genuine one-step intertwining propagates the conditional link density. -/
theorem linked_evolution (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    (P : α → α → ℝ) (Q : β → β → ℝ)
    (hP : ∀ a, CountingProbability (P a))
    (hinter : ∀ b a', HasSum (fun a => L b a * P a a')
      (Q b (π a') * L (π a') a'))
    {μ : β → ℝ} (hμ : CountingProbability μ) (a' : α) :
    (∑' a, (μ (π a) * L (π a) a) * P a a') =
      (∑' b, μ b * Q b (π a')) * L (π a') a' := by
  simp_rw [← linked_density π L hsupport μ]
  rw [counting_matrix_assoc (fun _ : Unit => hμ) hL hP () a']
  simp_rw [(hinter _ _).tsum_eq, ← mul_assoc]
  rw [tsum_mul_right]

/-- The full evolved density remains an honest counting probability. -/
theorem linked_evolved_countingProbability (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    (P : α → α → ℝ) (hP : ∀ a, CountingProbability (P a))
    {μ : β → ℝ} (hμ : CountingProbability μ) :
    CountingProbability (fun a' => ∑' a, (μ (π a) * L (π a) a) * P a a') :=
  countingProbability_mixture (linked_countingProbability π L hL hsupport hμ) hP

end DetStructures.MarkovFunctions
