module
public import DetStructures.CountableEnsemble.KernelLimit.ModelEntries

/-! The canonical actual finite cutoff kernel expanded in its literal
propagation sums, real Gram inverse, and virtual entrance history. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble
open EynardMehta DeterminantalDensity

def propagatedSum (E : Environment) (t R : ℝ) (N B : ℕ) (u : Point) (i : Fin N) : ℂ :=
  ∑ x ∈ Finset.range B, (CV.spatialConvolution E (N - u.1.val) u.2 x : ℂ) *
    BO.Psi E t R i.rev.val x

theorem modelCutoffKernel_eq (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hR : E.upper < R) (N B : ℕ) (u v : Point)
    (hu : FiniteModel.Inside N B u) (hv : FiniteModel.Inside N B v) :
    FiniteModel.modelCutoffKernel E t R N B u v =
      -(if u.1.val < v.1.val then
        (CV.spatialConvolution E (v.1.val - u.1.val) u.2 v.2 : ℂ) else 0) +
      ∑ i : Fin N, ∑ j : Fin N,
        propagatedSum E t R N B u i * ((FiniteModel.gram E t R N B)⁻¹ i j : ℂ) *
          (if j.val < v.1.val then (CV.virtualConvolution E (v.1.val - 1 - j.val) v.2 : ℂ) else 0) := by
  have hu0 : 0 < u.1.val := u.1.property
  have hv0 : 0 < v.1.val := v.1.property
  cases N with
  | zero => have hle : u.1.val ≤ 0 := hu.1; omega
  | succ N =>
    let p := FiniteModel.siteOfPoint u hu
    let q := FiniteModel.siteOfPoint v hv
    rw [FiniteModel.modelCutoffKernel_of_inside E t R (N + 1) B u v hu hv,
      model_kernel_expand]
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    · congr 1
      rw [model_resolvent_transfer]
      have hp : p.1.val = u.1.val - 1 := rfl
      have hq : q.1.val = v.1.val - 1 := rfl
      change ((if u.1.val - 1 < v.1.val - 1 then
        CV.spatialConvolution E ((v.1.val - 1) - (u.1.val - 1)) u.2 v.2 else 0 : ℝ) : ℂ) = _
      have hdiff : (v.1.val - 1) - (u.1.val - 1) = v.1.val - u.1.val := by
        omega
      have hlt : u.1.val - 1 < v.1.val - 1 ↔ u.1.val < v.1.val := by
        omega
      rw [hdiff]
      by_cases h : u.1.val < v.1.val <;> simp [hlt, h]
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      · congr 1
        rw [model_terminal_map E t ht R hR]
        have hk : N - (u.1.val - 1) = N + 1 - u.1.val := by omega
        change (∑ x : Fin B, (CV.spatialConvolution E (N - (u.1.val - 1)) u.2 x.val : ℂ) *
          BO.Psi E t R i.rev.val x.val) = _
        rw [hk]
        exact Fin.sum_univ_eq_sum_range
          (fun x => (CV.spatialConvolution E (N + 1 - u.1.val) u.2 x : ℂ) * BO.Psi E t R i.rev.val x) B
      · rw [model_history_apply]
        change ((if j.val ≤ v.1.val - 1 then
          CV.virtualConvolution E ((v.1.val - 1) - j.val) v.2 else 0 : ℝ) : ℂ) = _
        have hle : j.val ≤ v.1.val - 1 ↔ j.val < v.1.val := by omega
        by_cases h : j.val < v.1.val <;> simp [hle, h]

end DetStructures.CountableEnsemble
