module

public import DetStructures.Uniformization.Generator

/-! Exact finite restrictions of the literal birth series. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem birth_matrixPower_eq_zero_of_lt (E : Environment) (n x y : ℕ) (h : y < x) :
    matrixPower (birthStep E) n x y = 0 := by
  induction n generalizing x with
  | zero => simp [matrixPower, delta, Nat.ne_of_gt h]
  | succ n ih =>
    rw [birthStep_matrixPower_succ, ih x h, ih (x + 1) (by omega)]
    ring

theorem birth_eq_zero_of_lt (E : Environment) (t : ℝ) (x y : ℕ) (h : y < x) :
    birth E t x y = 0 := by
  unfold birth poissonEvolution
  simp only [birth_matrixPower_eq_zero_of_lt E _ x y h, mul_zero, tsum_zero]

def birthStepMatrix (E : Environment) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun i j => birthStep E i.val j.val

/-- Every endpoint-containing finite restriction is exact at every step count. -/
theorem birth_matrixPower_eq_finite (E : Environment) (B n : ℕ) (i j : Fin B) :
    matrixPower (birthStep E) n i.val j.val = (birthStepMatrix E B ^ n) i j := by
  induction n generalizing i with
  | zero => simp [matrixPower, delta, Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (c : ℕ) (hn : c ∉ Set.range (Fin.val : Fin B → ℕ)) :
        birthStep E i.val c * matrixPower (birthStep E) n c j.val = 0 := by
      have hc : B ≤ c := by
        by_contra hcontra
        exact hn ⟨⟨c, by omega⟩, rfl⟩
      rw [birth_matrixPower_eq_zero_of_lt E n c j.val (by omega), mul_zero]
    have hs := (Fin.val_injective.hasSum_iff hz).mp (hasSum_fintype
      (fun c : Fin B => birthStep E i.val c.val * matrixPower (birthStep E) n c.val j.val))
    change (∑' c : ℕ, birthStep E i.val c * matrixPower (birthStep E) n c j.val) =
      ∑ c : Fin B, birthStep E i.val c.val * (birthStepMatrix E B ^ n) c j
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih]

end DetStructures
