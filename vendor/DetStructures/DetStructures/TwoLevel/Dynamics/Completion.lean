module
public import DetStructures.TwoLevel.Dynamics.Model
public import DetStructures.Uniformization.Semigroup

/-! A concrete absorbing-cemetery completion justifies the semigroup and
summability of the independently killed two-level clock construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TwoDynamics

/-- The left summand is an absorbing cemetery; missing mass enters it. -/
def completeStep {α : Type*} (p : α → α → ℝ) : Unit ⊕ α → Unit ⊕ α → ℝ
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 0
  | .inr a, .inl _ => 1 - ∑' b, p a b
  | .inr a, .inr b => p a b

theorem completeStep_countingProbability {α : Type*} (p : α → α → ℝ)
    (hp : ∀ a, (∀ b, 0 ≤ p a b) ∧ Summable (p a) ∧ (∑' b, p a b) ≤ 1)
    (a : Unit ⊕ α) : CountingProbability (completeStep p a) := by
  cases a with
  | inl u =>
    have he : completeStep p (.inl u) = delta (.inl u) := by
      funext b
      cases b with
      | inl v => cases u; cases v; simp [completeStep, delta]
      | inr b => simp [completeStep, delta]
    rw [he]
    exact delta_countingProbability _
  | inr a =>
    have h₁ : HasSum (completeStep p (.inr a) ∘ Sum.inl) (1 - ∑' b, p a b) := by
      change HasSum (fun _ : Unit => 1 - ∑' b, p a b) (1 - ∑' b, p a b)
      exact hasSum_unique (fun _ : Unit => 1 - ∑' b, p a b)
    have h₂ : HasSum (completeStep p (.inr a) ∘ Sum.inr) (∑' b, p a b) := (hp a).2.1.hasSum
    have hs : HasSum (completeStep p (.inr a)) 1 := by
      simpa only [sub_add_cancel] using h₁.sum h₂
    refine ⟨?_, hs.summable, hs.tsum_eq⟩
    intro b
    cases b with
    | inl _ => exact sub_nonneg.mpr (hp a).2.2
    | inr b => exact (hp a).1 b

theorem complete_matrixPower_cemetery {α : Type*} (p : α → α → ℝ)
    (m : ℕ) (b : α) : matrixPower (completeStep p) m (.inl ()) (.inr b) = 0 := by
  induction m with
  | zero => simp [matrixPower, delta]
  | succ m ih =>
    change (∑' z, completeStep p (.inl ()) z * matrixPower (completeStep p) m z (.inr b)) = 0
    rw [tsum_eq_single (Sum.inl ())]
    · simp only [completeStep, one_mul, ih]
    · intro z hz
      cases z with
      | inl u => cases u; exact (hz rfl).elim
      | inr a => simp only [completeStep, zero_mul]

/-- Surviving powers of the cemetery chain are exactly the killed recursive powers. -/
theorem complete_matrixPower_some {α : Type*} (p : α → α → ℝ)
    (hp : ∀ a, (∀ b, 0 ≤ p a b) ∧ Summable (p a) ∧ (∑' b, p a b) ≤ 1)
    (m : ℕ) (a b : α) :
    matrixPower (completeStep p) m (.inr a) (.inr b) = matrixPower p m a b := by
  induction m generalizing a with
  | zero => simp [matrixPower, delta]
  | succ m ih =>
    let g (z : Unit ⊕ α) := completeStep p (.inr a) z * matrixPower (completeStep p) m z (.inr b)
    have hcp := completeStep_countingProbability p hp
    have hg : Summable g := Summable.of_nonneg_of_le
      (fun z => mul_nonneg ((hcp _).1 _) ((matrixPower_countingProbability hcp m z).1 _))
      (fun z => mul_le_of_le_one_right ((hcp _).1 _)
        (countingProbability_le_one (matrixPower_countingProbability hcp m z) _)) (hcp _).2.1
    have hz (z : Unit ⊕ α) (hn : z ∉ Set.range (Sum.inr : α → Unit ⊕ α)) : g z = 0 := by
      cases z with
      | inl u => cases u; simp only [g, complete_matrixPower_cemetery, mul_zero]
      | inr z => exact (hn ⟨z, rfl⟩).elim
    have hs := (Sum.inr_injective.hasSum_iff hz).mpr hg.hasSum
    change (∑' z, g z) = _
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro z
    change p a z * matrixPower (completeStep p) m (.inr z) (.inr b) =
      p a z * matrixPower p m z b
    rw [ih]

theorem complete_poisson_cemetery {α : Type*} (p : α → α → ℝ) (c t : ℝ) (b : α) :
    poissonEvolution c (completeStep p) t (.inl ()) (.inr b) = 0 := by
  unfold poissonEvolution
  simp only [complete_matrixPower_cemetery, mul_zero, tsum_zero]

theorem complete_poisson_some {α : Type*} (p : α → α → ℝ)
    (hp : ∀ a, (∀ b, 0 ≤ p a b) ∧ Summable (p a) ∧ (∑' b, p a b) ≤ 1)
    (c t : ℝ) (a b : α) :
    poissonEvolution c (completeStep p) t (.inr a) (.inr b) = poissonEvolution c p t a b := by
  unfold poissonEvolution
  simp only [complete_matrixPower_some p hp]

/-- Actual Chapman–Kolmogorov identity for the killed clock kernel, proved by
restricting a genuine absorbing-cemetery stochastic semigroup. -/
theorem kernel_semigroup (E : Environment) {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q r : TwoLevel n) :
    Summable (fun z : TwoLevel n => kernel E n s q z * kernel E n t z r) ∧
    kernel E n (s + t) q r = ∑' z : TwoLevel n, kernel E n s q z * kernel E n t z r := by
  let p := step E (n := n)
  have hp := step_submarkov E (n := n)
  have hcp := completeStep_countingProbability p hp
  have hsem := poissonEvolution_stochasticSemigroup hcp (bound E n) (bound_pos E n).le
  have hh := hsem.2.2.2 s t hs ht (Sum.inr q) (Sum.inr r)
  let g (z : Unit ⊕ TwoLevel n) := poissonEvolution (bound E n) (completeStep p) s (.inr q) z *
    poissonEvolution (bound E n) (completeStep p) t z (.inr r)
  have hz (z : Unit ⊕ TwoLevel n) (hn : z ∉ Set.range (Sum.inr : TwoLevel n → Unit ⊕ TwoLevel n)) :
      g z = 0 := by
    cases z with
    | inl u => cases u; simp only [g, complete_poisson_cemetery, mul_zero]
    | inr z => exact (hn ⟨z, rfl⟩).elim
  have hsum := (Sum.inr_injective.hasSum_iff hz).mpr hh.1.hasSum
  have he : g ∘ Sum.inr = (fun z : TwoLevel n => kernel E n s q z * kernel E n t z r) := by
    funext z
    simp only [Function.comp_apply, g, complete_poisson_some p hp, p, kernel]
  rw [he] at hsum
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  simpa only [complete_poisson_some p hp, p, kernel] using hh.2

/-- The actual killed-clock series has the independently specified clock generator. -/
theorem kernel_hasDerivAt_zero (E : Environment) (n : ℕ) (q r : TwoLevel n) :
    HasDerivAt (fun t => kernel E n t q r)
      (∑ c : Clock n, rate E (rawState q) c *
        (delta (move (rawState q) c) (rawState r) - delta (rawState q) (rawState r))) 0 := by
  let p := step E (n := n)
  have hp := step_submarkov E (n := n)
  have hcp := completeStep_countingProbability p hp
  have hh := poissonEvolution_hasDerivAt_zero hcp (bound E n) (Sum.inr q) (Sum.inr r)
  have he : (fun t => poissonEvolution (bound E n) (completeStep p) t (.inr q) (.inr r)) =
      (fun t => kernel E n t q r) := by
    funext t
    exact complete_poisson_some p hp (bound E n) t q r
  rw [he] at hh
  have hd : delta (rawState q) (rawState r) = delta q r := by
    by_cases hqr : q = r <;> simp [delta, (rawState_injective n).eq_iff, hqr]
  have hc : bound E n * (completeStep p (.inr q) (.inr r) - delta (Sum.inr q : Unit ⊕ TwoLevel n) (Sum.inr r)) =
      ∑ c : Clock n, rate E (rawState q) c *
        (delta (move (rawState q) c) (rawState r) - delta (rawState q) (rawState r)) := by
    have hdd : delta (Sum.inr q : Unit ⊕ TwoLevel n) (Sum.inr r) = delta q r := by
      by_cases hqr : q = r <;> simp [delta, hqr]
    rw [hdd, ← hd]
    exact raw_generator E (rawState q) (rawState r)
  rw [hc] at hh
  exact hh

end DetStructures.TwoDynamics
