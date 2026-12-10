module

public import DetStructures.Uniformization.Semigroup

/-! Projection of stochastic countable matrices and their Poisson series. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

def countingPushforward {α β : Type*} (π : α → β) (w : α → ℝ) (b : β) : ℝ :=
  ∑' a, if π a = b then w a else 0

theorem countingPushforward_eq_delta {α β : Type*} (π : α → β) (w : α → ℝ) (b : β) :
    countingPushforward π w b = ∑' a, w a * delta (π a) b := by
  unfold countingPushforward
  apply tsum_congr
  intro a
  by_cases h : π a = b <;> simp [delta, h]

theorem countingPushforward_countingProbability {α β : Type*} (π : α → β) {w : α → ℝ}
    (hw : CountingProbability w) : CountingProbability (countingPushforward π w) := by
  have h := countingProbability_mixture hw (fun a => delta_countingProbability (π a))
  simpa only [← countingPushforward_eq_delta] using h

theorem countingPushforward_delta {α β : Type*} (π : α → β) (a : α) (b : β) :
    countingPushforward π (delta a) b = delta (π a) b := by
  rw [countingPushforward_eq_delta]
  rw [tsum_eq_single a]
  · simp [delta]
  · intro c hc
    simp [delta, Ne.symm hc]

theorem matrixPower_lumping {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (hq : ∀ b, CountingProbability (q b))
    (π : α → β) (hπ : ∀ a b, countingPushforward π (p a) b = q (π a) b)
    (n : ℕ) (a : α) (b : β) :
    countingPushforward π (matrixPower p n a) b = matrixPower q n (π a) b := by
  induction n generalizing a b with
  | zero => exact countingPushforward_delta π a b
  | succ n ih =>
    rw [countingPushforward_eq_delta]
    change (∑' c, (∑' d, p a d * matrixPower p n d c) * delta (π c) b) = _
    rw [counting_matrix_assoc hp (matrixPower_countingProbability hp n)
      (fun c => delta_countingProbability (π c)) a b]
    simp_rw [← countingPushforward_eq_delta, ih]
    have h := counting_matrix_assoc hp (fun c => delta_countingProbability (π c))
      (matrixPower_countingProbability hq n) a b
    simp only [← countingPushforward_eq_delta, hπ] at h
    have hsimp (d : α) : (∑' c, delta (π d) c * matrixPower q n c b) =
        matrixPower q n (π d) b := by simp [delta]
    simp only [hsimp] at h
    exact h.symm

theorem poissonEvolution_lumping {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (hq : ∀ b, CountingProbability (q b))
    (π : α → β) (hπ : ∀ a b, countingPushforward π (p a) b = q (π a) b)
    (c t : ℝ) (hct : 0 ≤ c * t) (a : α) (b : β) :
    countingPushforward π (poissonEvolution c p t a) b =
      poissonEvolution c q t (π a) b := by
  rw [countingPushforward_eq_delta]
  simp_rw [poissonEvolution_eq_tsum_weights]
  have h := counting_matrix_assoc
    (p := fun _ : Unit => fun n : ℕ => Real.exp (-(c * t)) *
      ((c * t) ^ n / (n.factorial : ℝ)))
    (q := fun n => matrixPower p n a)
    (r := fun z => delta (π z))
    (fun _ => poissonWeights_countingProbability (c * t) hct)
    (fun n => matrixPower_countingProbability hp n a)
    (fun z => delta_countingProbability (π z)) () b
  rw [h]
  simp_rw [← countingPushforward_eq_delta, matrixPower_lumping hp hq π hπ]

end DetStructures
