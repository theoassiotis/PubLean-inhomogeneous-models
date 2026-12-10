module
public import DetStructures.Biorthogonal
public import Mathlib.Topology.Instances.Matrix

/-! Actual finite Gram matrices converge to the identity by Lemma 3.7. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CountableEnsemble

def truncatedGram (E : Environment) (t R r : ℝ) (N B : ℕ) :
    Matrix (Fin N) (Fin N) ℂ := fun i j =>
  ∑ x ∈ Finset.range B, BO.Psi E t R i.val x * BO.Phi E t r j.val x

theorem truncatedGram_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (truncatedGram E t R r N) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (biorthogonal_hasSum E t ht R r hC i.val j.val).tendsto_sum_nat
  simpa only [truncatedGram, Matrix.one_apply, Fin.val_injective.eq_iff] using h

theorem truncatedGram_det_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (fun B => (truncatedGram E t R r N B).det) atTop (𝓝 1) := by
  have h := continuous_id.matrix_det.continuousAt.tendsto.comp
    (truncatedGram_tendsto E t ht R r hC N)
  simpa only [Function.comp_def, id_eq, Matrix.det_one] using h

theorem truncatedGram_eventually_det_ne_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hC : GoodContours E R r) (N : ℕ) :
    ∀ᶠ B in atTop, (truncatedGram E t R r N B).det ≠ 0 :=
  (truncatedGram_det_tendsto E t ht R r hC N).eventually_ne one_ne_zero

theorem truncatedGram_inv_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (fun B => (truncatedGram E t R r N B)⁻¹) atTop (𝓝 1) := by
  have hi : ContinuousAt (Ring.inverse : ℂ → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ).det := by
    have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [he, Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  have h := (continuousAt_matrix_inv (1 : Matrix (Fin N) (Fin N) ℂ) hi).tendsto.comp
    (truncatedGram_tendsto E t ht R r hC N)
  simpa only [Function.comp_def, inv_one] using h

end DetStructures.CountableEnsemble
