module
public import DetStructures.VirtualBasisGauge.Matrix

/-! The actual finite virtual-to-Phi conversion at every physical level. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
namespace DetStructures.VBG

/-- The exact gauge conversion needed for the virtual entrance rows of the
finite chain. The ambient N may exceed the physical level n. -/
theorem T_virtual_eq_Phi (E : Environment) (t r : ℝ) (hr : 0 < r)
    {N n : ℕ} (hn : n ≤ N) (j : Fin N) (x : ℕ) :
    (∑ i : Fin N, T N (t : ℂ) j i *
      (if i.val < n then (CV.virtualConvolution E (n - 1 - i.val) x : ℂ) else 0)) =
      if j.val < n then BO.Phi E t r (n - 1 - j.val) x else 0 := by
  by_cases hj : j.val < n
  · rw [ite_eq_left hj]
    let q : Fin N := ⟨n - 1, by omega⟩
    have hjq : j ≤ q := by change j.val ≤ n - 1; omega
    have hs : (∑ i : Fin N, T N (t : ℂ) j i *
        (if i.val < n then (CV.virtualConvolution E (n - 1 - i.val) x : ℂ) else 0)) =
        ∑ i : Fin N, if j ≤ i ∧ i ≤ q then
          expCoeff (t : ℂ) (i.val - j.val) *
            (CV.virtualConvolution E ((n - 1 - j.val) - (i.val - j.val)) x : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hji : j ≤ i <;> by_cases hin : i.val < n
      · have hiq : i ≤ q := by change i.val ≤ n - 1; omega
        have he : (n - 1 - j.val) - (i.val - j.val) = n - 1 - i.val := by
          change j.val ≤ i.val at hji
          omega
        simp [T, hji, hin, hiq, he]
      · have hiq : ¬i ≤ q := by change ¬i.val ≤ n - 1; omega
        simp [T, hji, hin, hiq]
      · simp [T, hji]
      · simp [T, hji]
    rw [hs, sum_fin_interval j q hjq (fun m => expCoeff (t : ℂ) m *
      (CV.virtualConvolution E ((n - 1 - j.val) - m) x : ℂ))]
    exact (CV.Phi_eq_finite_sum E t r hr _ x).symm
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hin : i.val < n
    · have hji : ¬j ≤ i := by change ¬j.val ≤ i.val; omega
      simp only [T, ite_eq_right hji, zero_mul]
    · simp only [ite_eq_right hin, mul_zero]

def virtualVector (E : Environment) (N x : ℕ) : Fin N → ℂ :=
  fun i => (CV.virtualConvolution E (N - 1 - i.val) x : ℂ)

def PhiVector (E : Environment) (t r : ℝ) (N x : ℕ) : Fin N → ℂ :=
  fun i => BO.Phi E t r (N - 1 - i.val) x

theorem T_mulVec_virtual (E : Environment) (t r : ℝ) (hr : 0 < r) (N x : ℕ) :
    T N (t : ℂ) *ᵥ virtualVector E N x = PhiVector E t r N x := by
  funext j
  have hh := T_virtual_eq_Phi E t r hr (Nat.le_refl N) j x
  simpa only [Fin.isLt, ite_true, Matrix.mulVec, dotProduct, virtualVector, PhiVector] using hh

theorem T_neg_mulVec_Phi (E : Environment) (t r : ℝ) (hr : 0 < r) (N x : ℕ) :
    T N (-(t : ℂ)) *ᵥ PhiVector E t r N x = virtualVector E N x := by
  rw [← T_mulVec_virtual E t r hr, Matrix.mulVec_mulVec, T_mul, neg_add_cancel, T_zero, Matrix.one_mulVec]

/-- The inverse triangular relation is proved from the actual Phi contours. -/
theorem virtual_eq_Phi_sum (E : Environment) (t r : ℝ) (hr : 0 < r) (j x : ℕ) :
    (CV.virtualConvolution E j x : ℂ) =
      ∑ m ∈ Finset.range (j + 1), expCoeff (-(t : ℂ)) m * BO.Phi E t r (j - m) x := by
  have hh := congrFun (T_neg_mulVec_Phi E t r hr (j + 1) x) (0 : Fin (j + 1))
  change (∑ i : Fin (j + 1), T (j + 1) (-(t : ℂ)) 0 i * BO.Phi E t r (j + 1 - 1 - i.val) x) =
    (CV.virtualConvolution E (j + 1 - 1 - 0) x : ℂ) at hh
  simp only [T, Fin.zero_le, ite_true, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel] at hh
  rw [Fin.sum_univ_eq_sum_range (fun m => expCoeff (-(t : ℂ)) m * BO.Phi E t r (j - m) x) (j + 1)] at hh
  exact hh.symm

end DetStructures.VBG
