module
public import DetStructures.VirtualBasisGauge.Conversion

/-! The actual virtual Gram pairing, derived from the inverse finite gauge and
the checked, absolutely convergent biorthogonality theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.VBG

theorem virtual_pairing_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (i j : ℕ) :
    HasSum (fun x => BO.Psi E t R i x * (CV.virtualConvolution E j x : ℂ))
      (if i ≤ j then expCoeff (-(t : ℂ)) (j - i) else 0) := by
  have hh : HasSum (fun x => ∑ m ∈ Finset.range (j + 1), expCoeff (-(t : ℂ)) m *
      (BO.Psi E t R i x * BO.Phi E t r (j - m) x))
      (∑ m ∈ Finset.range (j + 1), expCoeff (-(t : ℂ)) m * (if i = j - m then 1 else 0)) := by
    apply hasSum_sum
    intro m _
    exact (biorthogonal_hasSum E t ht R r hC i (j - m)).mul_left _
  have hf (x : ℕ) : BO.Psi E t R i x * (CV.virtualConvolution E j x : ℂ) =
      ∑ m ∈ Finset.range (j + 1), expCoeff (-(t : ℂ)) m *
        (BO.Psi E t R i x * BO.Phi E t r (j - m) x) := by
    rw [virtual_eq_Phi_sum E t r hC.2.1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hv : (∑ m ∈ Finset.range (j + 1), expCoeff (-(t : ℂ)) m * (if i = j - m then 1 else 0)) =
      if i ≤ j then expCoeff (-(t : ℂ)) (j - i) else 0 := by
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, Finset.sum_eq_single (j - i)]
      · rw [ite_eq_left (by omega), mul_one]
      · intro m hm hmi
        have hmj := Finset.mem_range.mp hm
        have he : i ≠ j - m := by omega
        rw [ite_eq_right he, mul_zero]
      · intro hm
        exact False.elim (hm (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro m hm
      have he : i ≠ j - m := by omega
      rw [ite_eq_right he, mul_zero]
  rw [hv] at hh
  exact hh.congr_fun (fun x => hf x)

theorem virtual_pairing_summable_norm (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (i j : ℕ) :
    Summable (fun x => ‖BO.Psi E t R i x * (CV.virtualConvolution E j x : ℂ)‖) :=
  (virtual_pairing_hasSum E t ht R r hC i j).summable.norm

/-- The descending top-degree Gram matrix is T(-t), including N=0. -/
theorem virtualGram_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) (i j : Fin N) :
    HasSum (fun x => (CV.virtualConvolution E (N - 1 - i.val) x : ℂ) *
      BO.Psi E t R (N - 1 - j.val) x) (T N (-(t : ℂ)) i j) := by
  have hh := virtual_pairing_hasSum E t ht R r hC (N - 1 - j.val) (N - 1 - i.val)
  have he : (if N - 1 - j.val ≤ N - 1 - i.val then
      expCoeff (-(t : ℂ)) ((N - 1 - i.val) - (N - 1 - j.val)) else 0) = T N (-(t : ℂ)) i j := by
    by_cases hij : i ≤ j
    · have hle : N - 1 - j.val ≤ N - 1 - i.val := by
        have := i.isLt; have := j.isLt; change i.val ≤ j.val at hij; omega
      have hd : (N - 1 - i.val) - (N - 1 - j.val) = j.val - i.val := by
        have := i.isLt; have := j.isLt; change i.val ≤ j.val at hij; omega
      simp only [T, ite_eq_left hij, ite_eq_left hle, hd]
    · have hle : ¬N - 1 - j.val ≤ N - 1 - i.val := by
        have := i.isLt; have := j.isLt; change ¬i.val ≤ j.val at hij; omega
      simp only [T, ite_eq_right hij, ite_eq_right hle]
  rw [he] at hh
  simpa only [mul_comm] using hh

end DetStructures.VBG
