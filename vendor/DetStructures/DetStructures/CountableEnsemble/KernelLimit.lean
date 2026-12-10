module
public import DetStructures.CountableEnsemble.KernelLimit.Convergence

                                                                         
                                                                          
                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CountableEnsemble
open DeterminantalDensity

theorem modelCutoffKernel_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hC : GoodContours E R r) (N : ℕ) (u v : Point)
    (hu : u.1.val ≤ N) (hv : v.1.val ≤ N) :
    Tendsto (fun B => FiniteModel.modelCutoffKernel E t R N B u v) atTop
      (𝓝 (kernel E t R r u v)) := by
  let d : ℂ := -(if u.1.val < v.1.val then
    (CV.spatialConvolution E (v.1.val - u.1.val) u.2 v.2 : ℂ) else 0)
  have hsum : Tendsto (fun B => ∑ i : Fin N, ∑ j : Fin N,
      propagatedSum E t R N B u i * ((FiniteModel.gram E t R N B)⁻¹ i j : ℂ) *
        (if j.val < v.1.val then (CV.virtualConvolution E (v.1.val - 1 - j.val) v.2 : ℂ) else 0)) atTop
      (𝓝 (∑ i : Fin N, ∑ j : Fin N,
        KA.PsiZ E t R ((u.1.val : ℤ) - 1 - (i.val : ℤ)) u.2 * VBG.T N (t : ℂ) i j *
          (if j.val < v.1.val then (CV.virtualConvolution E (v.1.val - 1 - j.val) v.2 : ℂ) else 0))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact ((propagatedSum_tendsto E t ht R hC.1 N u hu i).mul
      (modelGram_inv_entry_tendsto E t ht R r hC N i j)).mul_const _
  have hlim := hsum.const_add d
  have he : d + (∑ i : Fin N, ∑ j : Fin N,
        KA.PsiZ E t R ((u.1.val : ℤ) - 1 - (i.val : ℤ)) u.2 * VBG.T N (t : ℂ) i j *
          (if j.val < v.1.val then (CV.virtualConvolution E (v.1.val - 1 - j.val) v.2 : ℂ) else 0)) =
      kernel E t R r u v := by
    rw [virtualGauge_dual_sum E t R r hC.2.1 N u.1.val v.1.val u.2 v.2 hv]
    rw [← KA.assembledKernel_eq_kernel E t R r hC u v]
    by_cases h : u.1 < v.1
    · have h' : u.1.val < v.1.val := h
      simp only [KA.assembledKernel, d, h, h', ite_true]
    · have h' : ¬ u.1.val < v.1.val := h
      simp only [KA.assembledKernel, d, h, h', ite_false]
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (max u.2 v.2 + 1)] with B hB
  have huB : FiniteModel.Inside N B u := ⟨hu, by have := le_max_left u.2 v.2; omega⟩
  have hvB : FiniteModel.Inside N B v := ⟨hv, by have := le_max_right u.2 v.2; omega⟩
  exact (modelCutoffKernel_eq E t ht R hC.1 N B u v huB hvB).symm

end DetStructures.CountableEnsemble
