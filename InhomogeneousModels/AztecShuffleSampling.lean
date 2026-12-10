module

public import InhomogeneousModels.AztecShufflePropp

/-! Source-facing recreation probabilities and the initial single-square
step of the actual finite shuffle. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

theorem localKernel_empty_westEast {N : ℕ} (W : Weighting N) (q : Square N) :
    localKernel (targetCells W q) .empty (.pair .westEast) = squareProbability W q := by
  simp only [localKernel,pairWeight,cellFactor,targetCells,squareProbability]
  ring

theorem localKernel_empty_northSouth {N : ℕ} {W : Weighting N} (hW : Positive W) (q : Square N) :
    localKernel (targetCells W q) .empty (.pair .northSouth) = 1 - squareProbability W q := by
  rw [← localKernel_empty_westEast]
  simp only [localKernel,cellFactor]
  have h := (cellFactor_pos (targetCells W q) (targetCells_pos hW q)).ne'
  unfold cellFactor at h
  field_simp
  ring

theorem oldEncoding_zero (d : DimerCover 0) (q : Square 1) : oldEncoding d q = .empty := by
  simp [oldEncoding,EmbeddedOccupied,stateOf]

/-- The recursive empty-graph convention is exactly the source's initial
single-square pair-creation law, not an additional sampling premise. -/
theorem shuffleDistribution_one (W : Weighting 1) (e : DimerCover 1) :
    shuffleDistribution W e =
      localKernel (targetCells W (0,0)) .empty (newEncoding e (0,0)) := by
  simp [shuffleDistribution,shuffleKernel,oldEncoding_zero]
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_one]

theorem shuffleKernel_support {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (d : DimerCover N) (e : DimerCover (N+1)) :
    0 < shuffleKernel W d e ↔ ∀ q, Related (oldEncoding d q) (newEncoding e q) := by
  rw [lt_iff_le_and_ne]
  simp only [shuffleKernel_nonneg hW,true_and]
  exact (ne_comm : (0 ≠ shuffleKernel W d e) ↔ shuffleKernel W d e ≠ 0).trans
    (shuffleKernel_ne_zero_iff hW d e)

end InhomogeneousModels.AztecShuffle
