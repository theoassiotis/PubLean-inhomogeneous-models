module
public import DetStructures.VirtualBasisGauge
public import DetStructures.Convolutions.Endpoints

/-! Linear independence of the actual virtual and Phi families. Virtual
independence uses their finite support staircase; Phi uses genuine pairings. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.VBG

theorem virtual_diagonal_ne_zero (E : Environment) (j : ℕ) : CV.virtualConvolution E j j ≠ 0 := by
  induction j with
  | zero => simp [CV.virtualConvolution]
  | succ j ih =>
    change (∑ z ∈ Finset.range (j + 1), CV.virtualConvolution E j z * -(E.rate z)⁻¹) ≠ 0
    rw [Finset.sum_range_succ]
    have hz : (∑ z ∈ Finset.range j, CV.virtualConvolution E j z * -(E.rate z)⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [CV.virtualConvolution_eq_zero_of_lt E j z (Finset.mem_range.mp hz), zero_mul]
    rw [hz, zero_add]
    exact mul_ne_zero ih (neg_ne_zero.mpr (inv_ne_zero (E.rate_ne_zero j)))

theorem virtual_linearlyIndependent (E : Environment) : LinearIndependent ℂ (CV.virtualFunction E) := by
  apply linearIndependent_iff'.mpr
  intro s c hh i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := congrFun hh i
    change (∑ j ∈ s, c j • CV.virtualFunction E j) i = 0 at he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, CV.virtualFunction] at he
    have hsum : (∑ j ∈ s, c j * (CV.virtualConvolution E j i : ℂ)) =
        c i * (CV.virtualConvolution E i i : ℂ) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        by_cases hlt : j < i
        · rw [ih j hlt hj, zero_mul]
        · have hij : i < j := by omega
          rw [CV.virtualConvolution_eq_zero_of_lt E j i hij, Complex.ofReal_zero, mul_zero]
      · exact fun hn => False.elim (hn hi)
    rw [hsum] at he
    exact (mul_eq_zero.mp he).resolve_right (Complex.ofReal_ne_zero.mpr (virtual_diagonal_ne_zero E i))

theorem Phi_linearlyIndependent (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) : LinearIndependent ℂ (BO.Phi E t r) := by
  apply linearIndependent_iff'.mpr
  intro s c hh i hi
  have hs : HasSum (fun x => ∑ j ∈ s, c j * (BO.Psi E t R i x * BO.Phi E t r j x))
      (∑ j ∈ s, c j * (if i = j then 1 else 0)) := by
    apply hasSum_sum
    intro j _
    exact (biorthogonal_hasSum E t ht R r hC i j).mul_left _
  have hzero (x : ℕ) : (∑ j ∈ s, c j * (BO.Psi E t R i x * BO.Phi E t r j x)) = 0 := by
    have he := congrFun hh x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    calc
      _ = BO.Psi E t R i x * (∑ j ∈ s, c j * BO.Phi E t r j x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [he, mul_zero]
  have hv : (∑ j ∈ s, c j * (if i = j then 1 else 0)) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [ite_eq_right (Ne.symm hji), mul_zero]
    · exact fun hn => False.elim (hn hi)
  simp only [hzero, hv] at hs
  exact hs.unique hasSum_zero

end DetStructures.VBG
