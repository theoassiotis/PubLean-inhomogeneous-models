module

public import InhomogeneousModels.GraphDualityAnalytic
public import Mathlib.Analysis.SpecificLimits.Basic

                                                                   
                                                                
                                                             
@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace InhomogeneousModels.GraphDuality

private def circleArc (t : ℝ) : ℂ :=
  1 - star (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)

private theorem circleArc_den_ne_zero (t : ℝ) : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

private theorem circleArc_norm (t : ℝ) : ‖1 - circleArc t‖ = 1 := by
  simp only [circleArc, sub_sub_cancel, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (circleArc_den_ne_zero t))

private theorem circleArc_ne_zero {t : ℝ} (ht : t ≠ 0) : circleArc t ≠ 0 := by
  intro h
  have he : star (1 + (t : ℂ) * Complex.I) = 1 + (t : ℂ) * Complex.I := by
    apply (div_eq_one_iff_eq (circleArc_den_ne_zero t)).mp
    exact (sub_eq_zero.mp h).symm
  have hi := congrArg Complex.im he
  simp only [Complex.add_im, Complex.one_im, Complex.star_def, Complex.conj_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, zero_mul, add_zero, zero_add] at hi
  exact ht (by linarith)

private theorem circleArc_tendsto : Tendsto circleArc (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hc : ContinuousAt circleArc 0 := by
    unfold circleArc
    fun_prop (disch := exact circleArc_den_ne_zero 0)
  simpa [circleArc] using hc.tendsto

                                                               
                                            
theorem shifted_unitCircle_mem_closure {S : Set ℂ} (hS : IsOpen S) (hzero : (0 : ℂ) ∈ S) :
    (0 : ℂ) ∈ closure ({w : ℂ | w ∈ S ∧ ‖1-w‖=1} \ {0}) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto (fun n => circleArc (t n)) atTop (𝓝 (0 : ℂ)) := circleArc_tendsto.comp ht
  apply mem_closure_of_tendsto hw
  have hmem : ∀ᶠ n in atTop, circleArc (t n) ∈ S := hw (hS.mem_nhds hzero)
  filter_upwards [hmem] with n hn
  refine ⟨⟨hn,circleArc_norm _⟩,?_⟩
  simp only [mem_singleton_iff]
  exact circleArc_ne_zero (one_div_ne_zero (by positivity))

                                                                 
                                   
theorem eqOn_pi_of_shifted_unitCircle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℂ) → ℂ} {S : Set ℂ}
    (hF : SeparatelyAnalyticOn F S) (hG : SeparatelyAnalyticOn G S)
    (hS : IsPreconnected S) (hSo : IsOpen S) (hzero : (0 : ℂ) ∈ S)
    (hFG : ∀ x : ι → ℂ, (∀ i, x i ∈ S ∧ ‖1-x i‖=1) → F x = G x) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ S) → F x = G x :=
  eqOn_pi_of_mem_closure hF hG hS hzero (fun _ h => h.1)
    (shifted_unitCircle_mem_closure hSo hzero) hFG

end InhomogeneousModels.GraphDuality
