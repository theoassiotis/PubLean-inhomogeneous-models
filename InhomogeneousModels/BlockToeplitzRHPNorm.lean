module

public import InhomogeneousModels.BlockToeplitzRHPProblem
public import Mathlib.Analysis.Matrix.Normed

/-! The entrywise formulation of the RHP normalization is the literal
matrix big-O at infinity for a standard finite-dimensional matrix norm. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Filter Bornology
open scoped BigOperators Matrix.Norms.Elementwise
namespace InhomogeneousModels.BlockToeplitzRHP

theorem normalizedAtInfinity_iff_matrix_isBigO {d N : ℕ} {Y : ℂ → BlockMatrix d} :
    NormalizedAtInfinity N Y ↔
      (fun z => Y z*inverseNormalization d N z-1) =O[cobounded ℂ] (fun z : ℂ => z⁻¹) := by
  constructor
  · intro h
    choose K hK using fun i j => Asymptotics.isBigO_iff.mp (h i j)
    let A := fun z => Y z*inverseNormalization d N z-1
    let B : ℝ := ∑ i : BlockIndices d, ∑ j : BlockIndices d, max (K i j) 0
    have hB : 0≤B := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _))
    have hKB (i j : BlockIndices d) : K i j≤B := by
      apply (le_max_left _ _).trans
      exact (Finset.single_le_sum (fun k _ => le_max_right (K i k) 0) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun u _ => Finset.sum_nonneg (fun v _ => le_max_right (K u v) 0))
          (Finset.mem_univ i))
    have hAll : ∀ᶠ z in cobounded ℂ,∀ i j,‖A z i j‖≤K i j*‖z⁻¹‖ :=
      eventually_all.mpr (fun i => eventually_all.mpr (hK i))
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨B,?_⟩
    filter_upwards [hAll] with z hz
    change ‖A z‖≤B*‖z⁻¹‖
    exact (Matrix.norm_le_iff (mul_nonneg hB (norm_nonneg _))).mpr (fun i j =>
      (hz i j).trans (mul_le_mul_of_nonneg_right (hKB i j) (norm_nonneg _)))
  · intro h i j
    obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp h
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨K,?_⟩
    filter_upwards [hK] with z hz
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans hz

/-- The source normalized product line, with an actual matrix error
of order (z^{-1}). -/
theorem NormalizedAtInfinity.exists_matrixError {d N : ℕ} {Y : ℂ → BlockMatrix d}
    (hY : NormalizedAtInfinity N Y) :
    ∃ E : ℂ → BlockMatrix d, E =O[cobounded ℂ] (fun z : ℂ => z⁻¹) ∧
      ∀ᶠ z in cobounded ℂ,Y z=(1+E z)*normalization d N z := by
  refine ⟨fun z => Y z*inverseNormalization d N z-1,
    normalizedAtInfinity_iff_matrix_isBigO.mp hY,?_⟩
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  rw [add_comm (1 : BlockMatrix d),sub_add_cancel,Matrix.mul_assoc,
    inverseNormalization_mul_normalization d N hz,Matrix.mul_one]

end InhomogeneousModels.BlockToeplitzRHP
