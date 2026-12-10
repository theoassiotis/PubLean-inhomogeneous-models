module
public import DetStructures.MarkovFunctions.Evolution

/-! Markov functions for all finite-dimensional distributions.
This is a generic theorem from stochastic rows, an honest fibre-supported
link, and a genuine one-step `HasSum` intertwining identity. Application to
the source's two-level determinant requires separately proved model inputs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.MarkovFunctions
variable {α β : Type*}

/-- All finite-dimensional projected laws, including an arbitrary first
observation time after the linked initial law at time zero. -/
theorem fdd_projection (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hinter : ∀ t, 0 ≤ t → ∀ b a', HasSum (fun a => L b a * P t a a')
      (Q t b (π a') * L (π a') a'))
    {μ : β → ℝ} (hμ : CountingProbability μ)
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times)
    (x : Fin (m+1) → β) :
    (∑' a : Fin (m+1) → α,
      if (fun j => π (a j)) = x then
        fdd P (fun a => μ (π a) * L (π a) a) times a else 0) =
      fdd Q μ times x := by
  let dt : Fin m → ℝ := fun j => times j.succ - times j.castSucc
  have hdt (j : Fin m) : 0 ≤ dt j :=
    sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))
  exact path_projection π L hL hsupport (fun j => P (dt j)) (fun j => Q (dt j))
    (fun j a => hP _ (hdt j) a)
    (fun j b a => hinter _ (hdt j) b a)
    (fun a' => ∑' a, (μ (π a) * L (π a) a) * P (times 0) a a')
    (fun b' => ∑' b, μ b * Q (times 0) b b')
    (linked_evolution π L hL hsupport (P (times 0)) (Q (times 0))
      (hP _ (htimes 0)) (hinter _ (htimes 0)) hμ) x

/-- Summability of the full-state path density whose projection occurs in
`fdd_projection`; divergent totalised sums cannot discharge its conclusion. -/
theorem fdd_countingProbability (P : ℝ → α → α → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) :
    CountingProbability (fdd P ν times) := by
  apply pathWeight_countingProbability
    (countingProbability_mixture hν (hP _ (htimes 0)))
  intro j a
  exact hP _ (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))) a

/-- The all-finite-dimensional projected identity holds as an actual `HasSum`. -/
theorem fdd_projection_hasSum (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hinter : ∀ t, 0 ≤ t → ∀ b a', HasSum (fun a => L b a * P t a a')
      (Q t b (π a') * L (π a') a'))
    {μ : β → ℝ} (hμ : CountingProbability μ)
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times)
    (x : Fin (m+1) → β) :
    HasSum (fun a : Fin (m+1) → α =>
      if (fun j => π (a j)) = x then
        fdd P (fun a => μ (π a) * L (π a) a) times a else 0)
      (fdd Q μ times x) := by
  rw [← fdd_projection π L hL hsupport P Q hP hinter hμ m times htimes hmono x]
  have hw := fdd_countingProbability P hP
    (linked_countingProbability π L hL hsupport hμ) m times htimes hmono
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ hw.2.1
  · intro a
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a

end DetStructures.MarkovFunctions
