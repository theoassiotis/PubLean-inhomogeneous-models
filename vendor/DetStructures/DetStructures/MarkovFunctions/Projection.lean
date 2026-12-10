module
public import DetStructures.MarkovFunctions.Path

/-! All finite-path projection from a genuine one-step link identity. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.MarkovFunctions

variable {α β : Type*}

theorem project_cons_iff {n : ℕ} (π : α → β) (a : α) (p : Fin (n+1) → α)
    (x : Fin (n+2) → β) :
    (fun j => π ((Fin.cons a p : Fin (n+2) → α) j)) = x ↔
      π a = x 0 ∧ (fun j => π (p j)) = (fun j => x j.succ) := by
  constructor
  · intro h
    exact ⟨congrFun h 0, funext (fun j => congrFun h j.succ)⟩
  · rintro ⟨h0, ht⟩
    funext j
    induction j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht j

theorem filtered_path_summable {n : ℕ} {ν : α → ℝ}
    (hν : CountingProbability ν) (K : Fin n → α → α → ℝ)
    (hK : ∀ j a, CountingProbability (K j a)) (π : α → β) (x : Fin (n+1) → β) :
    Summable (fun a => if (fun j => π (a j)) = x then pathWeight ν K a else 0) := by
  have hw := pathWeight_countingProbability hν K hK
  apply Summable.of_nonneg_of_le _ _ hw.2.1
  · intro a
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a

/-- A path starting from the conditional link has the projected Markov path law.
The link hypothesis is a summable one-step matrix identity, independent of this conclusion. -/
theorem path_projection_link (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    {n : ℕ} (P : Fin n → α → α → ℝ) (Q : Fin n → β → β → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hinter : ∀ j b a', HasSum (fun a => L b a * P j a a')
      (Q j b (π a') * L (π a') a'))
    (x : Fin (n+1) → β) :
    (∑' a : Fin (n+1) → α,
      if (fun j => π (a j)) = x then pathWeight (L (x 0)) P a else 0) =
      ∏ j : Fin n, Q j (x j.castSucc) (x j.succ) := by
  induction n with
  | zero =>
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique _ _
    have hx (a : Fin 1 → α) : (fun j => π (a j)) = x ↔ π (a 0) = x 0 := by
      constructor
      · exact fun h => congrFun h 0
      · intro h; funext j; simpa only [Fin.fin_one_eq_zero j] using h
    simp only [pathWeight_zero, hx, Fin.prod_univ_zero]
    have hf : (fun a : Fin 1 → α => if π (a 0) = x 0 then L (x 0) (a 0) else 0) =
        (fun a => L (x 0) (e a)) := by
      funext a
      by_cases h : π (a 0) = x 0
      · simp [h, e, Equiv.funUnique, Equiv.piUnique]
      · simp [h, hsupport _ _ h, e, Equiv.funUnique, Equiv.piUnique]
    rw [hf, e.tsum_eq]
    exact (hL _).2.2
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+2) => α)
    let F : α × (Fin (n+1) → α) → ℝ := fun ap =>
      if (fun j => π (e ap j)) = x then pathWeight (L (x 0)) P (e ap) else 0
    have hs : Summable F := by
      change Summable ((fun a : Fin (n+2) → α =>
        if (fun j => π (a j)) = x then pathWeight (L (x 0)) P a else 0) ∘ e)
      exact e.summable_iff.mpr (filtered_path_summable (hL _) P hP π x)
    rw [← e.tsum_eq (fun a => if (fun j => π (a j)) = x then
      pathWeight (L (x 0)) P a else 0)]
    change (∑' ap, F ap) = _
    trans ∑' p, ∑' a, F (a,p)
    · exact hs.tsum_prod.trans
        (Summable.tsum_comm (f := fun (a : α) (p : Fin (n+1) → α) => F (a,p)) hs).symm
    · have hinner (p : Fin (n+1) → α) :
          (∑' a, F (a,p)) = Q 0 (x 0) (x 1) *
            (if (fun j => π (p j)) = (fun j => x j.succ) then
              pathWeight (L (x 1)) (fun j : Fin n => P j.succ) p else 0) := by
        by_cases hp : (fun j => π (p j)) = (fun j => x j.succ)
        · have hp0 : π (p 0) = x 1 := congrFun hp 0
          have hf : (fun a => F (a,p)) = fun a =>
              (L (x 0) a * P 0 a (p 0)) *
                ∏ j : Fin n, P j.succ (p j.castSucc) (p j.succ) := by
            funext a
            change (if (fun j => π ((Fin.cons a p : Fin (n+2) → α) j)) = x then
              pathWeight (L (x 0)) P (Fin.cons a p) else 0) = _
            by_cases ha : π a = x 0
            · simp only [project_cons_iff, ha, hp, true_and, ↓reduceIte]
              rw [pathWeight_cons]
              simp only [pathWeight, mul_assoc]
            · simp [project_cons_iff, ha, hp, hsupport _ _ ha]
          rw [hf, tsum_mul_right, (hinter 0 (x 0) (p 0)).tsum_eq]
          simp only [hp, ↓reduceIte, hp0, pathWeight]
          ring
        · have hf : (fun a => F (a,p)) = 0 := by
            funext a
            change (if (fun j => π ((Fin.cons a p : Fin (n+2) → α) j)) = x then _ else 0) = 0
            simp [project_cons_iff, hp]
          rw [hf]
          simp only [hp, ↓reduceIte, mul_zero]
          exact tsum_zero
      simp_rw [hinner]
      rw [tsum_mul_left]
      have hi := ih (fun j : Fin n => P j.succ) (fun j => Q j.succ)
        (fun j a => hP j.succ a) (fun j b a => hinter j.succ b a)
        (fun j => x j.succ)
      simp only [Fin.succ_zero_eq_one] at hi
      rw [hi]
      simp [Fin.prod_univ_succ, Fin.castSucc_succ]
/-- Any initial density with conditional link factorisation has the same full
projected path density, multiplied by its projected initial mass. -/
theorem path_projection (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    {n : ℕ} (P : Fin n → α → α → ℝ) (Q : Fin n → β → β → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hinter : ∀ j b a', HasSum (fun a => L b a * P j a a')
      (Q j b (π a') * L (π a') a'))
    (ν : α → ℝ) (μ : β → ℝ) (hν : ∀ a, ν a = μ (π a) * L (π a) a)
    (x : Fin (n+1) → β) :
    (∑' a : Fin (n+1) → α,
      if (fun j => π (a j)) = x then pathWeight ν P a else 0) =
      μ (x 0) * ∏ j : Fin n, Q j (x j.castSucc) (x j.succ) := by
  have hf : (fun a : Fin (n+1) → α =>
      if (fun j => π (a j)) = x then pathWeight ν P a else 0) =
      (fun a => μ (x 0) * (if (fun j => π (a j)) = x then
        pathWeight (L (x 0)) P a else 0)) := by
    funext a
    by_cases h : (fun j => π (a j)) = x
    · have h0 : π (a 0) = x 0 := congrFun h 0
      simp only [h, ↓reduceIte, pathWeight, hν, h0, mul_assoc]
    · simp [h]
  rw [hf, tsum_mul_left, path_projection_link π L hL hsupport P Q hP hinter x]

/-- The projected density is genuinely summable, so the all-path sum has its
asserted value in the sense of `HasSum` as well as `tsum`. -/
theorem path_projection_hasSum (π : α → β) (L : β → α → ℝ)
    (hL : ∀ b, CountingProbability (L b))
    (hsupport : ∀ b a, π a ≠ b → L b a = 0)
    {n : ℕ} (P : Fin n → α → α → ℝ) (Q : Fin n → β → β → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hinter : ∀ j b a', HasSum (fun a => L b a * P j a a')
      (Q j b (π a') * L (π a') a'))
    (ν : α → ℝ) (μ : β → ℝ) (hνprob : CountingProbability ν)
    (hν : ∀ a, ν a = μ (π a) * L (π a) a) (x : Fin (n+1) → β) :
    HasSum (fun a : Fin (n+1) → α =>
      if (fun j => π (a j)) = x then pathWeight ν P a else 0)
      (μ (x 0) * ∏ j : Fin n, Q j (x j.castSucc) (x j.succ)) := by
  rw [← path_projection π L hL hsupport P Q hP hinter ν μ hν x]
  exact (filtered_path_summable hνprob P hP π x).hasSum

end DetStructures.MarkovFunctions
