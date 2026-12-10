module

public import DetStructures.Uniformization.Generator

                                                                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem matrixPower_eq_zero_of_not_le {α : Type*} [Preorder α] {p : α → α → ℝ}
    (hp : ∀ a b, ¬ a ≤ b → p a b = 0) (n : ℕ) (a b : α) (hab : ¬ a ≤ b) :
    matrixPower p n a b = 0 := by
  induction n generalizing a with
  | zero =>
    have hne : a ≠ b := by rintro rfl; exact hab le_rfl
    simp [matrixPower, delta, hne]
  | succ n ih =>
    rw [matrixPower]
    trans ∑' _ : α, (0 : ℝ)
    · apply tsum_congr
      intro c
      by_cases hac : a ≤ c
      · rw [ih c (fun hcb => hab (hac.trans hcb)), mul_zero]
      · rw [hp a c hac, zero_mul]
    · exact tsum_zero

theorem le_jump {N : ℕ} (a : State N) (n i : Fin N) : a ≤ jump a n i := by
  intro m j
  unfold jump
  split_ifs
  · change a m j ≤ if Pushes a n i m j then a m j + 1 else a m j
    split_ifs <;> omega
  · exact le_rfl

theorem discreteStep_eq_zero_of_not_le (E : Environment) (N : ℕ) (a b : State N)
    (hab : ¬ a ≤ b) : discreteStep E N a b = 0 := by
  have hne : a ≠ b := by rintro rfl; exact hab le_rfl
  have hj (c : Fin N × Fin N) : jump a c.1 c.2 ≠ b := by
    intro h
    exact hab (h ▸ le_jump a c.1 c.2)
  simp [discreteStep, delta, hne, hj]

theorem pushBlock_eq_zero_of_not_le (E : Environment) (N : ℕ) (a b : State N)
    (hab : ¬ a ≤ b) (t : ℝ) : pushBlock E N t a b = 0 := by
  unfold pushBlock poissonEvolution
  simp only [matrixPower_eq_zero_of_not_le (discreteStep_eq_zero_of_not_le E N)
    _ a b hab, mul_zero, tsum_zero]

abbrev FiniteBox (N B : ℕ) := Fin N → Fin N → Fin B

def unbox {N B : ℕ} (a : FiniteBox N B) : State N := fun n i => (a n i).val

theorem unbox_injective (N B : ℕ) : Function.Injective (@unbox N B) := by
  intro a b hab
  funext n i
  apply Fin.ext
  exact congrFun (congrFun hab n) i

theorem mem_range_unbox {N B : ℕ} (a : State N) :
    a ∈ Set.range (@unbox N B) ↔ ∀ n i, a n i < B := by
  constructor
  · rintro ⟨b, rfl⟩ n i
    exact (b n i).isLt
  · intro h
    exact ⟨fun n i => ⟨a n i, h n i⟩, rfl⟩

theorem not_le_unbox_of_not_mem_range {N B : ℕ} (a : State N) (b : FiniteBox N B)
    (ha : a ∉ Set.range (@unbox N B)) : ¬ a ≤ unbox b := by
  intro hab
  apply ha
  apply (mem_range_unbox a).2
  intro n i
  exact (hab n i).trans_lt (b n i).isLt

def pushBlockStepMatrix (E : Environment) (N B : ℕ) :
    Matrix (FiniteBox N B) (FiniteBox N B) ℝ :=
  fun a b => discreteStep E N (unbox a) (unbox b)

/-- Truncation to any box containing both endpoints is exact at every step count. -/
theorem pushBlock_matrixPower_eq_finite (E : Environment) (N B n : ℕ)
    (a b : FiniteBox N B) :
    matrixPower (discreteStep E N) n (unbox a) (unbox b) =
      (pushBlockStepMatrix E N B ^ n) a b := by
  induction n generalizing a with
  | zero =>
    simp only [matrixPower, delta, pow_zero, Matrix.one_apply,
      (unbox_injective N B).eq_iff]
  | succ n ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (c : State N) (hc : c ∉ Set.range (@unbox N B)) :
        discreteStep E N (unbox a) c * matrixPower (discreteStep E N) n c (unbox b) = 0 := by
      rw [matrixPower_eq_zero_of_not_le (discreteStep_eq_zero_of_not_le E N)
        n c (unbox b) (not_le_unbox_of_not_mem_range c b hc), mul_zero]
    have hs := ((unbox_injective N B).hasSum_iff hz).mp (hasSum_fintype
      (fun c : FiniteBox N B => discreteStep E N (unbox a) (unbox c) *
        matrixPower (discreteStep E N) n (unbox c) (unbox b)))
    change (∑' c : State N, discreteStep E N (unbox a) c *
      matrixPower (discreteStep E N) n c (unbox b)) =
      ∑ c : FiniteBox N B, discreteStep E N (unbox a) (unbox c) *
        (pushBlockStepMatrix E N B ^ n) c b
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih]

end DetStructures
