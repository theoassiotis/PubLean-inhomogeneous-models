module

public import DetStructures.Contour.Kernel
public import Mathlib.Analysis.Normed.Group.FunctionSeries

                                                                                         
                                                                                                     
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology

namespace DetStructures.Contour

theorem hasSum_circleIntegral {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {u : ℕ → ℝ}
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ n, ContinuousOn (f n) (sphere c R)) (hu : Summable u)
    (hbound : ∀ n w, w ∈ sphere c R → ‖f n w‖ ≤ u n)
    (hsum : ∀ w ∈ sphere c R, HasSum (fun n => f n w) (g w)) :
    HasSum (fun n => ∮ w in C(c, R), f n w) (∮ w in C(c, R), g w) := by
  have ht := (tendstoUniformlyOn_tsum hu hbound).congr_right
    (fun w hw => (hsum w hw).tsum_eq)
  have hI := ht.tendsto_circleIntegral_of_continuousOn hR
    (Eventually.of_forall fun s => continuousOn_finsetSum s (fun n _ => hf n))
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, ∮ w in C(c, R), f n w)
    atTop (𝓝 (∮ w in C(c, R), g w))
  convert hI using 1
  funext s
  exact (circleIntegral.integral_fun_sum fun n _ => (hf n).circleIntegrable hR).symm

end DetStructures.Contour
