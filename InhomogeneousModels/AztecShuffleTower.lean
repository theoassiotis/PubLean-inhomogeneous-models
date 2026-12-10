module

public import InhomogeneousModels.AztecShuffleSampling

/-! The intermediate-stage and coherent-weight-tower forms of Theorem12.5. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

                                                                       
                                                         
def renewMany (k : ℕ) : (m : ℕ) → Weighting (k+m) → Weighting k
  | 0, W => W
  | m+1, W => renewMany k m (correctedRenewal W)

theorem renewMany_positive (k m : ℕ) {W : Weighting (k+m)} (hW : Positive W) :
    Positive (renewMany k m W) := by
  induction m with
  | zero => exact hW
  | succ m ih => exact ih (correctedRenewal_positive hW)

/-- The source's stage-k law for a target graph of size k+m: all future
weights are first renewed down, and the same actual finite shuffle is run
for k steps. This is the full intermediate-stage assertion in Theorem12.5. -/
theorem theorem125_at_stage (k m : ℕ) {W : Weighting (k+m)} (hW : Positive W)
    (d : DimerCover k) :
    shuffleDistribution (renewMany k m W) d = normalizedMass (renewMany k m W) d :=
  theorem125 (renewMany_positive k m hW) d

/-- Forward law for an explicitly specified tower of target edge weights.
This definition samples using the actual next-size shuffle kernel. -/
def shuffleTowerLaw (W : (k : ℕ) → Weighting k) : (k : ℕ) → DimerCover k → ℝ
  | 0, _ => 1
  | k+1, e => ∑ d : DimerCover k, shuffleTowerLaw W k d * shuffleKernel (W (k+1)) d e

theorem theorem125_tower (W : (k : ℕ) → Weighting k)
    (hW : ∀ k, Positive (W k)) (hUR : ∀ k, correctedRenewal (W (k+1)) = W k)
    (k : ℕ) (d : DimerCover k) : shuffleTowerLaw W k d = normalizedMass (W k) d := by
  induction k with
  | zero => exact (normalizedMass_zero (W 0) d).symm
  | succ k ih =>
    change (∑ e : DimerCover k, shuffleTowerLaw W k e * shuffleKernel (W (k+1)) e d) = _
    simp_rw [ih]
    rw [← hUR k]
    exact propp_one_step (hW (k+1)) d

end InhomogeneousModels.AztecShuffle
