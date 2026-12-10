module

public import InhomogeneousModels.AztecParticleTrajectory
public import InhomogeneousModels.AztecShuffle

/-! The deterministic particle adapter on the actual weighted shuffle
kernel's support, with no separately supplied occupation registration. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

theorem related_of_shuffleKernel_ne_zero {N : ℕ} {W : Weighting (N+1)}
    (hW : Positive W) (d : DimerCover N) (e : DimerCover (N+1))
    (hK : AztecShuffle.shuffleKernel W d e ≠ 0) :
    ∀ q, AztecShuffle.Related (AztecShuffle.oldEncoding d q) (AztecShuffle.newEncoding e q) := by
  intro q
  apply (AztecShuffle.localKernel_ne_zero_iff _ (AztecShuffle.targetCells_pos hW q) _ _).mp
  exact (Finset.prod_ne_zero_iff.mp hK) q (Finset.mem_univ q)

                                                                        
                                     
theorem particleRow_eq_bernoulli_update_of_shuffleKernel {N : ℕ} {W : Weighting (N+1)}
    (hW : Positive W) (d : DimerCover N) (e : DimerCover (N+1))
    (hK : AztecShuffle.shuffleKernel W d e ≠ 0) (q : Slot N) :
    (particleRow e q.1.castSucc).val q.2 =
      capAt (lowerRight (particleRaw d) q)
        (max (particleRaw d q.1 q.2 + pairBit d q.1 q.2)
          (lowerLeftFloor (particleRaw d) q)) :=
  particleRow_eq_bernoulli_update_of_related d e (related_of_shuffleKernel_ne_zero hW d e hK) q

theorem trajectoryRelated_of_shuffleKernel_ne_zero
    (W : (k : ℕ) → Weighting k) (hW : ∀ k, Positive (W k))
    (d : CoverTrajectory)
    (hK : ∀ k, AztecShuffle.shuffleKernel (W (k+1)) (d k) (d (k+1)) ≠ 0) :
    TrajectoryRelated d :=
  fun k => related_of_shuffleKernel_ne_zero (hW (k+1)) (d k) (d (k+1)) (hK k)

theorem shearedRaw_update_of_shuffleKernel
    (W : (k : ℕ) → Weighting k) (hW : ∀ k, Positive (W k))
    (d : CoverTrajectory)
    (hK : ∀ k, AztecShuffle.shuffleKernel (W (k+1)) (d k) (d (k+1)) ≠ 0)
    (t N : ℕ) (q : Slot N) :
    shearedRaw d (t+1) N q.1 q.2 =
      capAt (lowerRight (shearedRaw d (t+1) N) q)
        (max (shearedRaw d t N q.1 q.2 + shearedBit d t q)
          (lowerLeftFloor (shearedRaw d (t+1) N) q)) :=
  shearedRaw_update d (trajectoryRelated_of_shuffleKernel_ne_zero W hW d hK) t N q

end InhomogeneousModels.AztecParticle
