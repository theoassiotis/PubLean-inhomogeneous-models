module
public import DetStructures.VirtualBasisGauge.Coefficients

/-! The finite upper unitriangular time gauge, including the empty matrix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.VBG

def T (N : ℕ) (t : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i ≤ j then expCoeff t (j.val - i.val) else 0

/-- Change from finite indices in an interval to its displacement from the left. -/
theorem sum_fin_interval {N : ℕ} (i j : Fin N) (hij : i ≤ j) (f : ℕ → ℂ) :
    (∑ k : Fin N, if i ≤ k ∧ k ≤ j then f (k.val - i.val) else 0) =
      ∑ k ∈ Finset.range (j.val - i.val + 1), f k := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun k _ => k.val - i.val)
  · intro k hk
    have hh := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_range]
    change i.val ≤ k.val ∧ k.val ≤ j.val at hh
    omega
  · intro k hk l hl hkl
    have hh := (Finset.mem_filter.mp hk).2
    have hh' := (Finset.mem_filter.mp hl).2
    apply Fin.ext
    change i.val ≤ k.val ∧ k.val ≤ j.val at hh
    change i.val ≤ l.val ∧ l.val ≤ j.val at hh'
    omega
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    have hi : i.val ≤ j.val := hij
    have hb : i.val + k < N := by omega
    refine ⟨⟨i.val + k, hb⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change i.val ≤ i.val + k ∧ i.val + k ≤ j.val
      omega
    · change i.val + k - i.val = k
      omega
  · intro k hk
    rfl

theorem T_mul (N : ℕ) (t u : ℂ) : T N t * T N u = T N (t + u) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i ≤ j
  · have hs : (∑ k : Fin N, T N t i k * T N u k j) =
        ∑ k : Fin N, if i ≤ k ∧ k ≤ j then
          expCoeff t (k.val - i.val) * expCoeff u ((j.val - i.val) - (k.val - i.val)) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hik : i ≤ k <;> by_cases hkj : k ≤ j
      · have he : (j.val - i.val) - (k.val - i.val) = j.val - k.val := by
          change i.val ≤ k.val at hik
          change k.val ≤ j.val at hkj
          omega
        simp [T, hik, hkj, he]
      · simp [T, hik, hkj]
      · simp [T, hik]
      · simp [T, hik]
    rw [hs, sum_fin_interval i j hij (fun k => expCoeff t k * expCoeff u ((j.val - i.val) - k)), expCoeff_add]
    exact (ite_eq_left hij).symm
  · rw [show T N (t + u) i j = 0 from ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i ≤ k
    · have hkj : ¬k ≤ j := fun h => hij (hik.trans h)
      simp only [T, ite_eq_right hkj, mul_zero]
    · simp only [T, ite_eq_right hik, zero_mul]

@[simp] theorem T_zero (N : ℕ) : T N 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [T]
  · have hd : i.val ≠ j.val := fun he => h (Fin.ext he)
    by_cases hij : i ≤ j
    · have hdiff : j.val - i.val ≠ 0 := by
        change i.val ≤ j.val at hij
        omega
      simp [T, hij, hdiff, h]
    · simp [T, hij, h]

theorem det_T (N : ℕ) (t : ℂ) : (T N t).det = 1 := by
  have ht : (T N t).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le_of_gt hij)
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [T]

theorem inv_T (N : ℕ) (t : ℂ) : (T N t)⁻¹ = T N (-t) := by
  apply Matrix.inv_eq_right_inv
  rw [T_mul, add_neg_cancel, T_zero]

end DetStructures.VBG
