module

public import InhomogeneousModels.AztecShuffle
public import InhomogeneousModels.AztecShuffleBackward

/-! Weighted Propp transport on the literal Aztec dimer carrier.
All geometric closure, positivity, and stochasticity obligations have
been proved; the partition transport is not an imported axiom. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

theorem geometryComplete (N : ℕ) : GeometryComplete N :=
  ⟨forward_closure N,backward_closure N⟩

theorem shuffleKernel_row_sum {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (d : DimerCover N) : (∑ e, shuffleKernel W d e) = 1 :=
  shuffleKernel_row_sum_of_geometry N (geometryComplete N) hW d

theorem shuffleKernel_ne_zero_iff {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (d : DimerCover N) (e : DimerCover (N+1)) :
    shuffleKernel W d e ≠ 0 ↔ ∀ q, Related (oldEncoding d q) (newEncoding e q) := by
  unfold shuffleKernel
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,
    localKernel_ne_zero_iff _ (targetCells_pos hW _)]

                                                                     
                                                                        
                                
theorem propp_one_step {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (e : DimerCover (N+1)) :
    (∑ d, normalizedMass (correctedRenewal W) d * shuffleKernel W d e) = normalizedMass W e :=
  theorem125_of_geometry N (geometryComplete N) hW e

instance : Unique (DimerCover 0) where
  default := canonicalCover 0
  uniq d := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨_,j⟩
    exact Fin.elim0 j

theorem normalizedMass_zero (W : Weighting 0) (d : DimerCover 0) : normalizedMass W d = 1 := by
  simp [normalizedMass,partition,coverWeight]

/-- The literal finite shuffling algorithm: first recursively sample the
preceding graph with the renewed target weights, then independently apply
the square deletion/opposite-edge/recreation kernel. The empty graph has
its unique cover, so the first step is precisely one-square pair creation. -/
def shuffleDistribution : {N : ℕ} → Weighting N → DimerCover N → ℝ
  | 0, _, _ => 1
  | N+1, W, e => ∑ d : DimerCover N,
      shuffleDistribution (correctedRenewal W) d * shuffleKernel W d e

                                                                       
                                                                           
theorem theorem125 {N : ℕ} {W : Weighting N} (hW : Positive W) (d : DimerCover N) :
    shuffleDistribution W d = normalizedMass W d := by
  induction N with
  | zero => exact (normalizedMass_zero W d).symm
  | succ N ih =>
    change (∑ e : DimerCover N,
      shuffleDistribution (correctedRenewal W) e * shuffleKernel W e d) = _
    simp_rw [ih (correctedRenewal_positive hW)]
    exact propp_one_step hW d

theorem shuffleDistribution_pos {N : ℕ} {W : Weighting N} (hW : Positive W) (d : DimerCover N) :
    0 < shuffleDistribution W d := by rw [theorem125 hW]; exact normalizedMass_pos hW d

theorem shuffleDistribution_sum {N : ℕ} {W : Weighting N} (hW : Positive W) :
    (∑ d, shuffleDistribution W d) = 1 := by
  simp_rw [theorem125 hW]
  exact normalizedMass_sum hW

end InhomogeneousModels.AztecShuffle
