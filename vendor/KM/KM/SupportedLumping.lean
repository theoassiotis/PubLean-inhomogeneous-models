module

public import DetStructures.MarkovFunctions.Lumping

                                                                          
                                                                                         
                                                                             
                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.SupportedLumping

open DetStructures DetStructures.MarkovFunctions

variable {α β : Type*}

private theorem pathWeight_supported {n : ℕ} (A : α → Prop)
    (ν : α → ℝ) (P : Fin n → α → α → ℝ)
    (hνA : ∀ a, ¬ A a → ν a = 0)
    (hPA : ∀ j a b, A a → ¬ A b → P j a b = 0)
    (p : Fin (n + 1) → α) (hp : pathWeight ν P p ≠ 0) :
    ∀ j, A (p j) := by
  induction n with
  | zero =>
    intro j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst j
    have h0 : ν (p 0) ≠ 0 := by simpa [pathWeight] using hp
    by_contra hbad
    exact h0 (hνA (p 0) hbad)
  | succ n ih =>
    let q : Fin (n + 1) → α := fun j => p j.castSucc
    let z : α := p (Fin.last (n + 1))
    have he : Fin.snoc q z = p := by
      funext j
      induction j using Fin.lastCases <;> simp [q, z]
    have hprod : pathWeight ν (fun j : Fin n => P j.castSucc) q ≠ 0 ∧
        P (Fin.last n) (q (Fin.last n)) z ≠ 0 := by
      rw [← he, pathWeight_snoc] at hp
      exact mul_ne_zero_iff.mp hp
    have hq := ih (fun j : Fin n => P j.castSucc)
      (fun j a b => hPA j.castSucc a b) q hprod.1
    have hz : A z := by
      by_contra hbad
      exact hprod.2 (hPA (Fin.last n) _ _ (hq (Fin.last n)) hbad)
    intro j
    induction j using Fin.lastCases with
    | last => simpa [z] using hz
    | cast j => simpa [q] using hq j

                                                                         
                                                              
theorem path_projection_lumping_on (π : α → β) (A : α → Prop) {n : ℕ}
    (P : Fin n → α → α → ℝ) (Q : Fin n → β → β → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hPA : ∀ j a b, A a → ¬ A b → P j a b = 0)
    (hlump : ∀ j a, A a → ∀ b,
      HasSum (fun a' => if π a' = b then P j a a' else 0)
        (Q j (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (hνA : ∀ a, ¬ A a → ν a = 0) (x : Fin (n + 1) → β) :
    (∑' a : Fin (n + 1) → α,
      if (fun j => π (a j)) = x then pathWeight ν P a else 0) =
        pathWeight (countingPushforward π ν) Q x := by
  induction n with
  | zero =>
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique _ _
    have hx (a : Fin 1 → α) : (fun j => π (a j)) = x ↔ π (a 0) = x 0 := by
      constructor
      · exact fun h => congrFun h 0
      · intro h
        funext j
        simpa only [Fin.fin_one_eq_zero j] using h
    simp only [pathWeight_zero, hx]
    exact e.tsum_eq (fun a => if π a = x 0 then ν a else 0)
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n + 2) => α)
    let F : α × (Fin (n + 1) → α) → ℝ := fun ap =>
      if (fun j => π (e ap j)) = x then pathWeight ν P (e ap) else 0
    have hs : Summable F := by
      change Summable ((fun a : Fin (n + 2) → α =>
        if (fun j => π (a j)) = x then pathWeight ν P a else 0) ∘ e)
      exact e.summable_iff.mpr (filtered_path_summable hν P hP π x)
    rw [← e.tsum_eq (fun a => if (fun j => π (a j)) = x then pathWeight ν P a else 0)]
    change (∑' ap, F ap) = _
    trans ∑' p, ∑' a, F (a,p)
    · exact hs.tsum_prod.trans
        (Summable.tsum_comm (f := fun (a : α) (p : Fin (n + 1) → α) => F (a,p)) hs).symm
    · have hi (p : Fin (n + 1) → α) :
          (∑' a, F (a,p)) =
            (if (fun j => π (p j)) = (fun j => x j.castSucc) then
              pathWeight ν (fun j : Fin n => P j.castSucc) p else 0) *
                Q (Fin.last n) (x (Fin.last n).castSucc) (x (Fin.last (n+1))) := by
        by_cases hp : (fun j => π (p j)) = (fun j => x j.castSucc)
        · have hpLast : π (p (Fin.last n)) = x (Fin.last n).castSucc :=
            congrFun hp (Fin.last n)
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
          by_cases hw : pathWeight ν (fun j : Fin n => P j.castSucc) p = 0
          · rw [hf]
            simp [hp, hw]
          · have hsafe : A (p (Fin.last n)) :=
              pathWeight_supported A ν (fun j : Fin n => P j.castSucc)
                hνA (fun j a b => hPA j.castSucc a b) p hw (Fin.last n)
            rw [hf, tsum_mul_left,
              (hlump (Fin.last n) (p (Fin.last n)) hsafe _).tsum_eq]
            simp only [hp, ↓reduceIte, hpLast]
        · have hf : (fun a => F (a,p)) = 0 := by
            funext a
            change (if (fun j => π ((Fin.snoc p a : Fin (n+2) → α) j)) = x then _ else 0) = 0
            simp [project_snoc_iff, hp]
          rw [hf]
          simp only [hp, ↓reduceIte, zero_mul]
          exact tsum_zero
      simp_rw [hi]
      rw [tsum_mul_right, ih (fun j : Fin n => P j.castSucc)
        (fun j => Q j.castSucc)
        (fun j a => hP j.castSucc a)
        (fun j a b => hPA j.castSucc a b)
        (fun j a ha b => hlump j.castSucc a ha b)
        (fun j => x j.castSucc)]
      exact (pathWeight_snoc (countingPushforward π ν) Q
        (fun j => x j.castSucc) (x (Fin.last (n+1)))).symm.trans (by
          congr 1
          funext j
          induction j using Fin.lastCases <;> simp)

private theorem pushforward_evolution_on (π : α → β) (A : α → Prop)
    (P : α → α → ℝ) (Q : β → β → ℝ)
    (hP : ∀ a, CountingProbability (P a))
    (hQ : ∀ b, CountingProbability (Q b))
    (hlump : ∀ a, A a → ∀ b,
      HasSum (fun a' => if π a' = b then P a a' else 0) (Q (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (hνA : ∀ a, ¬ A a → ν a = 0) (b : β) :
    countingPushforward π (fun a' => ∑' a, ν a * P a a') b =
      ∑' b₀, countingPushforward π ν b₀ * Q b₀ b := by
  have h1 := counting_matrix_assoc (fun _ : Unit => hν) hP
    (fun a => delta_countingProbability (π a)) () b
  have h2 := counting_matrix_assoc (fun _ : Unit => hν)
    (fun a => delta_countingProbability (π a)) hQ () b
  simp only [← countingPushforward_eq_delta] at h1 h2
  calc
    countingPushforward π (fun a' => ∑' a, ν a * P a a') b =
        ∑' a, ν a * countingPushforward π (P a) b := h1
    _ = ∑' a, ν a * Q (π a) b := by
      apply tsum_congr
      intro a
      by_cases ha : A a
      · have he : countingPushforward π (P a) b = Q (π a) b := by
          unfold countingPushforward
          rw [← (hlump a ha b).tsum_eq]
        rw [he]
      · rw [hνA a ha]
        simp
    _ = ∑' a, ν a * (∑' b₀, delta (π a) b₀ * Q b₀ b) := by
      apply tsum_congr
      intro a
      simp [delta]
    _ = ∑' b₀, countingPushforward π ν b₀ * Q b₀ b := h2.symm

/-- Local strong lumping for every finite-dimensional distribution, including
the initial evolution to a positive first observation time. -/
theorem fdd_projection_lumping_on (π : α → β) (A : α → Prop)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hQ : ∀ t, 0 ≤ t → ∀ b, CountingProbability (Q t b))
    (hA : ∀ t, 0 ≤ t → ∀ a b, A a → ¬ A b → P t a b = 0)
    (hlump : ∀ t, 0 ≤ t → ∀ a, A a → ∀ b,
      HasSum (fun a' => if π a' = b then P t a a' else 0)
        (Q t (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (hνA : ∀ a, ¬ A a → ν a = 0)
    (m : ℕ) (times : Fin (m + 1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times)
    (x : Fin (m + 1) → β) :
    (∑' a : Fin (m + 1) → α,
      if (fun j => π (a j)) = x then fdd P ν times a else 0) =
      fdd Q (countingPushforward π ν) times x := by
  let dt : Fin m → ℝ := fun j => times j.succ - times j.castSucc
  have hdt (j : Fin m) : 0 ≤ dt j :=
    sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))
  let ν₀ : α → ℝ := fun a' => ∑' a, ν a * P (times 0) a a'
  have hν₀ : CountingProbability ν₀ :=
    countingProbability_mixture hν (hP _ (htimes 0))
  have hν₀A (b : α) (hb : ¬ A b) : ν₀ b = 0 := by
    change (∑' a, ν a * P (times 0) a b) = 0
    have hf : (fun a => ν a * P (times 0) a b) = 0 := by
      funext a
      by_cases ha : A a
      · rw [hA _ (htimes 0) a b ha hb]
        simp
      · rw [hνA a ha]
        simp
    rw [hf]
    exact tsum_zero
  have he : countingPushforward π ν₀ =
      (fun b' => ∑' b, countingPushforward π ν b * Q (times 0) b b') := by
    funext b'
    exact pushforward_evolution_on π A (P (times 0)) (Q (times 0))
      (hP _ (htimes 0)) (hQ _ (htimes 0))
      (hlump _ (htimes 0)) hν hνA b'
  have h := path_projection_lumping_on π A
    (fun j : Fin m => P (dt j)) (fun j => Q (dt j))
    (fun j a => hP _ (hdt j) a)
    (fun j a b => hA _ (hdt j) a b)
    (fun j a ha b => hlump _ (hdt j) a ha b)
    hν₀ hν₀A x
  rw [he] at h
  exact h

/-- `HasSum` strengthens the local-support identity with proved summability
from the actual stochastic full-state FDD. -/
theorem fdd_projection_lumping_hasSum_on (π : α → β) (A : α → Prop)
    (P : ℝ → α → α → ℝ) (Q : ℝ → β → β → ℝ)
    (hP : ∀ t, 0 ≤ t → ∀ a, CountingProbability (P t a))
    (hQ : ∀ t, 0 ≤ t → ∀ b, CountingProbability (Q t b))
    (hA : ∀ t, 0 ≤ t → ∀ a b, A a → ¬ A b → P t a b = 0)
    (hlump : ∀ t, 0 ≤ t → ∀ a, A a → ∀ b,
      HasSum (fun a' => if π a' = b then P t a a' else 0)
        (Q t (π a) b))
    {ν : α → ℝ} (hν : CountingProbability ν)
    (hνA : ∀ a, ¬ A a → ν a = 0)
    (m : ℕ) (times : Fin (m + 1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times)
    (x : Fin (m + 1) → β) :
    HasSum (fun a : Fin (m + 1) → α =>
      if (fun j => π (a j)) = x then fdd P ν times a else 0)
      (fdd Q (countingPushforward π ν) times x) := by
  rw [← fdd_projection_lumping_on π A P Q hP hQ hA hlump hν hνA
    m times htimes hmono x]
  have hw := DetStructures.MarkovFunctions.fdd_countingProbability P hP hν
    m times htimes hmono
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ hw.2.1
  · intro a
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a

end KM.SupportedLumping
