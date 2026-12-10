module
public import DetStructures.CountableEnsemble.KernelLimit.Expansion
public import DetStructures.CountableEnsemble.KernelLimit.Gauge
public import DetStructures.Convolutions.IteratedPropagation

/-! Actual terminal propagation and the real model inverse converge with
all degree/level shifts checked explicitly. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CountableEnsemble
open DeterminantalDensity

theorem propagatedSum_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hR : E.upper < R) (N : ℕ) (u : Point) (hu : u.1.val ≤ N) (i : Fin N) :
    Tendsto (fun B => propagatedSum E t R N B u i) atTop
      (𝓝 (KA.PsiZ E t R ((u.1.val : ℤ) - 1 - (i.val : ℤ)) u.2)) := by
  have hdeg : (i.rev.val : ℤ) - ((N - u.1.val : ℕ) : ℤ) =
      (u.1.val : ℤ) - 1 - (i.val : ℤ) := by
    have hp : 0 < u.1.val := u.1.property
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  have h := (CV.spatialConvolution_Psi_hasSum E t ht R hR (N - u.1.val) i.rev.val u.2).tendsto_sum_nat
  rw [hdeg] at h
  exact h

theorem modelGram_inv_entry_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) (i j : Fin N) :
    Tendsto (fun B => ((FiniteModel.gram E t R N B)⁻¹ i j : ℂ)) atTop (𝓝 (VBG.T N (t : ℂ) i j)) := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (modelGram_inv_map_tendsto E t ht R r hC N) i) j
  exact h

end DetStructures.CountableEnsemble
