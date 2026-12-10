module

public import DetStructures.Uniformization
public import DetStructures.SpectralAlgebra

/-! Lemma 2.2 from the exact embedded-chain recursion and convergent
Poisson series. This proof route uses neither a postulated transition law
nor an assumed uniqueness theorem for the backward equation. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace DetStructures

/-- Cumulative mass for a fixed number of uniformisation steps. -/
def birthCumulative (E : Environment) (n x y : ℕ) : ℝ :=
  ∑ z ∈ Finset.range (y + 1), matrixPower (birthStep E) n x z

theorem birthCumulative_zero (E : Environment) (x y : ℕ) :
    birthCumulative E 0 x y = if x ≤ y then 1 else 0 := by
  classical
  simp only [birthCumulative, matrixPower, delta]
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy, Finset.sum_eq_single x]
    · simp
    · intro z hz hzx
      simp [Ne.symm hzx]
    · intro hx
      exact (hx (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro z hz
    have hz' := Finset.mem_range.mp hz
    have hne : x ≠ z := by omega
    simp [hne]

theorem birthCumulative_succ (E : Environment) (n x y : ℕ) :
    birthCumulative E (n + 1) x y =
      (1 - E.rate x / (E.upper + 1)) * birthCumulative E n x y +
      E.rate x / (E.upper + 1) * birthCumulative E n (x + 1) y := by
  simp only [birthCumulative, birthStep_matrixPower_succ, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- The key spatial duality already holds at each embedded discrete time. -/
theorem birth_discrete_duality (E : Environment) (n x y : ℕ) :
    matrixPower (birthStep E) n x y =
      -(E.rate x / E.rate y) *
        (birthCumulative E n (x + 1) y - birthCumulative E n x y) := by
  induction n generalizing x with
  | zero =>
    rw [birthCumulative_zero, birthCumulative_zero]
    by_cases hxy : x = y
    · subst y
      simp [matrixPower, delta, E.rate_ne_zero]
    · by_cases h : x < y
      · have h₁ : x + 1 ≤ y := by omega
        have h₂ : x ≤ y := by omega
        simp [matrixPower, delta, hxy, h₁, h₂]
      · have h₁ : ¬ x + 1 ≤ y := by omega
        have h₂ : ¬ x ≤ y := by omega
        simp [matrixPower, delta, hxy, h₁, h₂]
  | succ n ih =>
    rw [birthStep_matrixPower_succ, birthCumulative_succ, birthCumulative_succ, ih x, ih (x + 1)]
    ring

/-- Termwise finite cumulative sums are justified by the checked entry series. -/
theorem birth_cumulative_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    HasSum (fun n : ℕ => ((E.upper + 1) * t) ^ n / (n.factorial : ℝ) *
      birthCumulative E n x y)
      (∑ z ∈ Finset.range (y + 1),
        ∑' n : ℕ, ((E.upper + 1) * t) ^ n / (n.factorial : ℝ) *
          matrixPower (birthStep E) n x z) := by
  simpa only [birthCumulative, Finset.mul_sum] using
    (hasSum_sum (s := Finset.range (y + 1))
      (fun z _ => (birth_entry_summable E t ht x z).hasSum))

/-- Lemma 2.2, with the actual uniformised birth law and all t≥0. -/
theorem birth_duality (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    birth E t x y = -(E.rate x / E.rate y) *
      ((∑ z ∈ Finset.range (y + 1), birth E t (x + 1) z) -
       (∑ z ∈ Finset.range (y + 1), birth E t x z)) := by
  let c := E.upper + 1
  let v (n : ℕ) : ℝ := (c * t) ^ n / (n.factorial : ℝ)
  have hx := birth_cumulative_hasSum E t ht x y
  have hx₁ := birth_cumulative_hasSum E t ht (x + 1) y
  have h := (hx₁.sub hx).mul_left (-(E.rate x / E.rate y))
  have hs := (birth_entry_summable E t ht x y).hasSum
  have heq (n : ℕ) :
      v n * matrixPower (birthStep E) n x y =
        -(E.rate x / E.rate y) *
          (v n * birthCumulative E n (x + 1) y - v n * birthCumulative E n x y) := by
    rw [birth_discrete_duality]
    ring
  have hsum := (hs.congr_fun (fun n => (heq n).symm)).unique h
  simp only [birth, poissonEvolution, ← Finset.mul_sum]
  rw [hsum]
  ring

end DetStructures
