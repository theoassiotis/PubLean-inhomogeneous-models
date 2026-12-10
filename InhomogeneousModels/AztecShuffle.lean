module

public import InhomogeneousModels.AztecShuffleWeights

/-! Exact finite weighted shuffling on the actual dimer cover carrier.
The geometric support-closure obligation is exposed separately from every
weighted and probability calculation, so it cannot hide Propp's formula. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

/-- Unweighted graph closure, with the literal physical embedding and
local deletion/opposite-edge/recreation relation. -/
def GeometryComplete (N : ℕ) : Prop :=
  (∀ d : DimerCover N, ∀ v : Square (N+1) → LocalState,
    (∀ q, Related (oldEncoding d q) (v q)) → ∃ e : DimerCover (N+1), newEncoding e = v) ∧
  (∀ e : DimerCover (N+1), ∀ u : Square (N+1) → LocalState,
    (∀ q, Related (u q) (newEncoding e q)) → ∃ d : DimerCover N, oldEncoding d = u)

def actualGeometry (N : ℕ) (hG : GeometryComplete N) :
    ShuffleGeometry (DimerCover N) (DimerCover (N+1)) (Square (N+1)) where
  old := oldEncoding
  new := newEncoding
  old_injective := oldEncoding_injective N
  new_injective := newEncoding_injective (N+1)
  forward_closed := hG.1
  backward_closed := hG.2

/-- Product of the independent target-square recreation probabilities,
after literal bad-pair deletion and opposite-edge movement. -/
def shuffleKernel {N : ℕ} (W : Weighting (N+1)) (d : DimerCover N) (e : DimerCover (N+1)) : ℝ :=
  ∏ q, localKernel (targetCells W q) (oldEncoding d q) (newEncoding e q)

theorem shuffleKernel_nonneg {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (d : DimerCover N) (e : DimerCover (N+1)) : 0 ≤ shuffleKernel W d e :=
  Finset.prod_nonneg (fun q _ => localKernel_nonneg _ (targetCells_pos hW q) _ _)

theorem shuffleKernel_row_sum_of_geometry (N : ℕ) (hG : GeometryComplete N)
    {W : Weighting (N+1)} (hW : Positive W) (d : DimerCover N) :
    (∑ e, shuffleKernel W d e) = 1 :=
  transport_row_sum (actualGeometry N hG) (targetCells W) (targetCells_pos hW) d

/-- The weighted Propp one-step identity, with only the separately stated
unweighted graph-closure obligation left to instantiate. -/
theorem theorem125_of_geometry (N : ℕ) (hG : GeometryComplete N)
    {W : Weighting (N+1)} (hW : Positive W) (e : DimerCover (N+1)) :
    (∑ d, normalizedMass (correctedRenewal W) d * shuffleKernel W d e) = normalizedMass W e := by
  have h := normalized_transport (actualGeometry N hG) (targetCells W) (targetCells_pos hW) e
  simpa only [oldWeight,newWeight,actualGeometry,transport,oldEncoding_weight,newEncoding_weight,
    normalizedMass,partition,shuffleKernel] using h

end InhomogeneousModels.AztecShuffle
