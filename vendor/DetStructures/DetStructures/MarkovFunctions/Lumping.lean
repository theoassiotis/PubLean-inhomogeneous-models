module
public import DetStructures.MarkovFunctions

/-! Forward strong lumping for all finite-dimensional distributions.
This direction uses transition-row pushforwards, independently of the
reverse-link Markov-functions theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.MarkovFunctions
variable {α β : Type*}

theorem pathWeight_snoc {n : ℕ} (ν : α → ℝ)
    (P : Fin (n+1) → α → α → ℝ) (p : Fin (n+1) → α) (a : α) :
    pathWeight ν P (Fin.snoc p a) =
      pathWeight ν (fun j : Fin n => P j.castSucc) p * P (Fin.last n) (p (Fin.last n)) a := by
  simp only [pathWeight, Fin.prod_univ_castSucc, Fin.snoc_apply_zero,
    Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
  rw [← mul_assoc]

theorem project_snoc_iff {n : ℕ} (π : α → β) (p : Fin (n+1) → α) (a : α)
    (x : Fin (n+2) → β) :
    (fun j => π ((Fin.snoc p a : Fin (n+2) → α) j)) = x ↔
      (fun j => π (p j)) = (fun j => x j.castSucc) ∧ π a = x (Fin.last (n+1)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext j; simpa only [Fin.snoc_castSucc] using congrFun h j.castSucc
    · simpa only [Fin.snoc_last] using congrFun h (Fin.last (n+1))
  · rintro ⟨hp, ha⟩
    funext j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ha
    | cast j => simpa only [Fin.snoc_castSucc] using congrFun hp j

/-- Project every observed state of a finite Markov path under a genuine
one-step strong lumping identity. -/
theorem path_projection_lumping (π : α → β) {n : ℕ}
    (P : Fin n → α → α → ℝ) (Q : Fin n → β → β → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hlump : ∀ j a b, HasSum (fun a' => if π a' = b then P j a a' else 0)
      (Q j (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν) (x : Fin (n+1) → β) :
    (∑' a : Fin (n+1) → α,
      if (fun j => π (a j)) = x then pathWeight ν P a else 0) =
      pathWeight (countingPushforward π ν) Q x := by
  induction n with
  | zero =>
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique _ _
    have hx (a : Fin 1 → α) : (fun j => π (a j)) = x ↔ π (a 0) = x 0 := by
      constructor
      · exact fun h => congrFun h 0
      · intro h; funext j; simpa only [Fin.fin_one_eq_zero j] using h
    simp only [pathWeight_zero, hx]
    exact e.tsum_eq (fun a => if π a = x 0 then ν a else 0)
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n+2) => α)
    let F : α × (Fin (n+1) → α) → ℝ := fun ap =>
      if (fun j => π (e ap j)) = x then pathWeight ν P (e ap) else 0
    have hs : Summable F := by
      change Summable ((fun a : Fin (n+2) → α =>
        if (fun j => π (a j)) = x then pathWeight ν P a else 0) ∘ e)
      exact e.summable_iff.mpr (filtered_path_summable hν P hP π x)
    rw [← e.tsum_eq (fun a => if (fun j => π (a j)) = x then pathWeight ν P a else 0)]
    change (∑' ap, F ap) = _
    trans ∑' p, ∑' a, F (a,p)
    · exact hs.tsum_prod.trans
        (Summable.tsum_comm (f := fun (a : α) (p : Fin (n+1) → α) => F (a,p)) hs).symm
    · have hi (p : Fin (n+1) → α) :
          (∑' a, F (a,p)) =
            (if (fun j => π (p j)) = (fun j => x j.castSucc) then
              pathWeight ν (fun j : Fin n => P j.castSucc) p else 0) *
                Q (Fin.last n) (x (Fin.last n).castSucc) (x (Fin.last (n+1))) := by
        by_cases hp : (fun j => π (p j)) = (fun j => x j.castSucc)
        · have hpLast : π (p (Fin.last n)) = x (Fin.last n).castSucc := congrFun hp (Fin.last n)
          have hf : (fun a => F (a,p)) = fun a =>
              pathWeight ν (fun j : Fin n => P j.castSucc) p *
                (if π a = x (Fin.last (n+1)) then P (Fin.last n) (p (Fin.last n)) a else 0) := by
            funext a
            change (if (fun j => π ((Fin.snoc p a : Fin (n+2) → α) j)) = x then
              pathWeight ν P (Fin.snoc p a) else 0) = _
            simp only [project_snoc_iff, hp, true_and]
            by_cases ha : π a = x (Fin.last (n+1))
            · simp only [ha, ↓reduceIte, pathWeight_snoc]
            · simp [ha]
          rw [hf, tsum_mul_left, (hlump (Fin.last n) (p (Fin.last n)) _).tsum_eq]
          simp only [hp, ↓reduceIte, hpLast]
        · have hf : (fun a => F (a,p)) = 0 := by
            funext a
            change (if (fun j => π ((Fin.snoc p a : Fin (n+2) → α) j)) = x then _ else 0) = 0
            simp [project_snoc_iff, hp]
          rw [hf]
          simp only [hp, ↓reduceIte, zero_mul]
          exact tsum_zero
      simp_rw [hi]
      rw [tsum_mul_right, ih (fun j : Fin n => P j.castSucc) (fun j => Q j.castSucc)
        (fun j a => hP j.castSucc a) (fun j a b => hlump j.castSucc a b)
        (fun j => x j.castSucc)]
      exact (pathWeight_snoc (countingPushforward π ν) Q (fun j => x j.castSucc)
        (x (Fin.last (n+1)))).symm.trans (by
          congr 1
          funext j
          induction j using Fin.lastCases <;> simp)

/-- Pushforward commutes with a composition, with all sums justified by the
normalised source density. -/
theorem countingPushforward_comp {γ : Type*} (π : α → β) (σ : β → γ)
    {ν : α → ℝ} (hν : CountingProbability ν) (c : γ) :
    countingPushforward σ (countingPushforward π ν) c =
      countingPushforward (σ ∘ π) ν c := by
  have h := counting_matrix_assoc (fun _ : Unit => hν)
    (fun a => delta_countingProbability (π a))
    (fun b => delta_countingProbability (σ b)) () c
  have hi (a : α) : (∑' b, delta (π a) b * delta (σ b) c) = delta (σ (π a)) c := by
    rw [tsum_eq_single (π a)]
    · simp [delta]
    · intro b hb
      simp [delta, Ne.symm hb]
  simp only [hi, ← countingPushforward_eq_delta] at h
  exact h

/-- Evolve first and then project, or project the initial law and evolve
with the lumped transition matrix. -/
theorem pushforward_evolution (π : α → β) (P : α → α → ℝ) (Q : β → β → ℝ)
    (hP : ∀ a, CountingProbability (P a)) (hQ : ∀ b, CountingProbability (Q b))
    (hlump : ∀ a b, HasSum (fun a' => if π a' = b then P a a' else 0) (Q (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν) (b : β) :
    countingPushforward π (fun a' => ∑' a, ν a * P a a') b =
      ∑' b₀, countingPushforward π ν b₀ * Q b₀ b := by
  have h1 := counting_matrix_assoc (fun _ : Unit => hν) hP
    (fun a => delta_countingProbability (π a)) () b
  have h2 := counting_matrix_assoc (fun _ : Unit => hν)
    (fun a => delta_countingProbability (π a)) hQ () b
  have hp (a : α) : (∑' a', P a a' * delta (π a') b) = Q (π a) b := by
    rw [← countingPushforward_eq_delta]
    exact (hlump a b).tsum_eq
  have hq (a : α) : (∑' b₀, delta (π a) b₀ * Q b₀ b) = Q (π a) b := by
    simp [delta]
  simp only [hp, ← countingPushforward_eq_delta] at h1
  simp only [hq, ← countingPushforward_eq_delta] at h2
  exact h1.trans h2.symm

                                                                             
                                                     
theorem fdd_projection_lumping (π : α → β)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hQ : ∀ t, 0 ≤ t → ∀ b, CountingProbability (Q t b))
    (hlump : ∀ t, 0 ≤ t → ∀ a b,
      HasSum (fun a' => if π a' = b then P t a a' else 0) (Q t (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) (x : Fin (m+1) → β) :
    (∑' a : Fin (m+1) → α,
      if (fun j => π (a j)) = x then fdd P ν times a else 0) =
      fdd Q (countingPushforward π ν) times x := by
  have h := path_projection_lumping π
    (fun j : Fin m => P (times j.succ - times j.castSucc))
    (fun j => Q (times j.succ - times j.castSucc))
    (fun j a => hP _ (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))) a)
    (fun j a b => hlump _ (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))) a b)
    (countingProbability_mixture hν (hP _ (htimes 0))) x
  have he : countingPushforward π (fun a' => ∑' a, ν a * P (times 0) a a') =
      (fun b => ∑' b₀, countingPushforward π ν b₀ * Q (times 0) b₀ b) := by
    funext b
    exact pushforward_evolution π (P (times 0)) (Q (times 0))
      (hP _ (htimes 0)) (hQ _ (htimes 0)) (hlump _ (htimes 0)) hν b
  rw [he] at h
  exact h

/-- The projected all-path density in forward lumping has a genuine sum. -/
theorem fdd_projection_lumping_hasSum (π : α → β)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hQ : ∀ t, 0 ≤ t → ∀ b, CountingProbability (Q t b))
    (hlump : ∀ t, 0 ≤ t → ∀ a b,
      HasSum (fun a' => if π a' = b then P t a a' else 0) (Q t (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) (x : Fin (m+1) → β) :
    HasSum (fun a : Fin (m+1) → α =>
      if (fun j => π (a j)) = x then fdd P ν times a else 0)
      (fdd Q (countingPushforward π ν) times x) := by
  rw [← fdd_projection_lumping π P Q hP hQ hlump hν m times htimes hmono x]
  have hw := fdd_countingProbability P hP hν m times htimes hmono
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ hw.2.1
  · intro a
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a

end DetStructures.MarkovFunctions
