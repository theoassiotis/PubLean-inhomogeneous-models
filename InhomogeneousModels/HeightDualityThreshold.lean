module

public import InhomogeneousModels.Dynamics
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! Finite antitone column thresholds, the elementary partition conjugation
used in Proposition 2.40 and §11 of arXiv:2310.18055v2. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- A column after removing its packed offset. -/
structure FiniteColumn where
  value : ℕ → ℕ
  antitone : Antitone value
  stable : ∃ N, ∀ n, N ≤ n → value n = 0

namespace FiniteColumn

@[ext] theorem ext {f g : FiniteColumn} (h : ∀ n, f.value n = g.value n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The first row at or below the threshold. -/
def cutoff (f : FiniteColumn) (j : ℕ) : ℕ := Nat.find (show ∃ n, f.value n ≤ j from by
  obtain ⟨N,hN⟩ := f.stable
  exact ⟨N, by rw [hN N le_rfl]; omega⟩)

theorem cutoff_spec (f : FiniteColumn) (j : ℕ) : f.value (f.cutoff j) ≤ j := by
  unfold cutoff
  exact Nat.find_spec (p := fun n => f.value n ≤ j) _

/-- The exact particle/height threshold inversion, including zero and equality boundaries. -/
theorem lt_cutoff_iff (f : FiniteColumn) (j k : ℕ) : k < f.cutoff j ↔ j < f.value k := by
  constructor
  · intro hk
    unfold cutoff at hk
    exact Nat.lt_of_not_ge (Nat.find_min (p := fun n => f.value n ≤ j) _ hk)
  · intro hk
    by_contra hn
    have he := (f.antitone (Nat.le_of_not_gt hn)).trans (f.cutoff_spec j)
    omega

theorem cutoff_antitone (f : FiniteColumn) : Antitone f.cutoff := by
  intro i j hij
  by_contra hn
  have he := (f.lt_cutoff_iff j (f.cutoff i)).1 (Nat.lt_of_not_ge hn)
  have hs := f.cutoff_spec i
  omega

theorem cutoff_eq_zero_of_le (f : FiniteColumn) {j : ℕ} (hj : f.value 0 ≤ j) : f.cutoff j = 0 := by
  have he := f.lt_cutoff_iff j 0
  omega

/-- Literal finite cardinality in Definition 2.39. -/
theorem ncard_exceeding (f : FiniteColumn) (j : ℕ) :
    Set.ncard {n : ℕ | j < f.value n} = f.cutoff j := by
  have he : {n : ℕ | j < f.value n} = Set.Iio (f.cutoff j) := by
    ext n
    exact (f.lt_cutoff_iff j n).symm
  rw [he, show Set.Iio (f.cutoff j) = (↑(Finset.range (f.cutoff j)) : Set ℕ) from by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

/-- Transposing a finite column is conjugating its associated partition. -/
def transpose (f : FiniteColumn) : FiniteColumn where
  value := f.cutoff
  antitone := f.cutoff_antitone
  stable := ⟨f.value 0, fun _ hj => f.cutoff_eq_zero_of_le hj⟩

@[simp] theorem value_transpose (f : FiniteColumn) (j : ℕ) : f.transpose.value j = f.cutoff j := rfl

@[simp] theorem transpose_transpose (f : FiniteColumn) : f.transpose.transpose = f := by
  ext j
  have h₁ (k : ℕ) : k < f.transpose.transpose.value j ↔ k < f.value j := by
    change k < f.transpose.cutoff j ↔ k < f.value j
    rw [f.transpose.lt_cutoff_iff, value_transpose, f.lt_cutoff_iff]
  have ha := h₁ (f.value j)
  have hb := h₁ (f.transpose.transpose.value j)
  omega

/-- Pointwise ordered columns remain ordered after transposition. -/
theorem cutoff_mono {f g : FiniteColumn} (hfg : ∀ n, f.value n ≤ g.value n) (j : ℕ) :
    f.cutoff j ≤ g.cutoff j := by
  by_contra hn
  have he := (f.lt_cutoff_iff j (g.cutoff j)).1 (Nat.lt_of_not_ge hn)
  have hg := g.cutoff_spec j
  have hm := hfg (g.cutoff j)
  omega

end FiniteColumn
end InhomogeneousModels.HeightDuality
