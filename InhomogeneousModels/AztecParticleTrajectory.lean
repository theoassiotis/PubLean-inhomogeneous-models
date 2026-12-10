module

public import InhomogeneousModels.AztecParticleShuffle

                                                                        
                                                                          
                               
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecParticle
open AztecGeometry
attribute [local irreducible] particleRow rowEmbedding

abbrev CoverTrajectory := (k : ℕ) → DimerCover k

def TrajectoryRelated (d : CoverTrajectory) : Prop :=
  ∀ (k : ℕ) (q : Square (k+1)),
    AztecShuffle.Related (AztecShuffle.oldEncoding (d k) q) (AztecShuffle.newEncoding (d (k+1)) q)

def shearedRaw (d : CoverTrajectory) (t N : ℕ) : RawArray N :=
  fun j => (particleRow (d (t+j.val+1)) ⟨j.val,by omega⟩).val

def shearedBit (d : CoverTrajectory) (t : ℕ) {N : ℕ} (q : Slot N) : ℕ :=
  pairBit (d (t+q.1.val+1)) ⟨q.1.val,by omega⟩ q.2

private theorem row_time_congr (d : CoverTrajectory) (k l n : ℕ) (he : k=l)
    (hk : n<k) (hl : n<l) :
    particleRow (d k) ⟨n,hk⟩ = particleRow (d l) ⟨n,hl⟩ := by
  subst l
  rfl

theorem shearedRaw_zero (d : CoverTrajectory) (N : ℕ) : shearedRaw d 0 N = packedRaw N := by
  funext j i
  simp only [shearedRaw,packedRaw]
  rw [row_time_congr d (0+j.val+1) (j.val+1) j.val (by omega) (by omega) (by omega)]
  change (particleRow (d (j.val+1)) ⟨j.val,by omega⟩).val i = i.val
  exact congrFun (congrArg Subtype.val (particleRow_top_eq_packed (d (j.val+1)))) i

private theorem sheared_lowerRight (d : CoverTrajectory) (t : ℕ) {N : ℕ} (q : Slot N) :
    lowerRight (shearedRaw d (t+1) N) q =
      lowerRight (particleRaw (d (t+q.1.val+1)))
        ⟨⟨q.1.val,by omega⟩,q.2⟩ := by
  rcases q with ⟨⟨n,hn⟩,i⟩
  cases n with
  | zero => simp [lowerRight]
  | succ n =>
    unfold lowerRight
    dsimp only
    by_cases hi : i.val < n+1
    · rw [dite_eq_left hi,dite_eq_left hi]
      congr 1
      change (particleRow (d (t+1+n+1)) ⟨n,by omega⟩).val _ =
        (particleRow (d (t+(n+1)+1)) ⟨n,by omega⟩).val _
      exact congrFun (congrArg Subtype.val
        (row_time_congr d (t+1+n+1) (t+(n+1)+1) n (by omega) (by omega) (by omega))) _
    · rw [dite_eq_right hi,dite_eq_right hi]

private theorem sheared_lowerLeftFloor (d : CoverTrajectory) (t : ℕ) {N : ℕ} (q : Slot N) :
    lowerLeftFloor (shearedRaw d (t+1) N) q =
      lowerLeftFloor (particleRaw (d (t+q.1.val+1)))
        ⟨⟨q.1.val,by omega⟩,q.2⟩ := by
  rcases q with ⟨⟨n,hn⟩,i⟩
  cases n with
  | zero => simp [lowerLeftFloor]
  | succ n =>
    unfold lowerLeftFloor
    dsimp only
    by_cases hi : 0 < i.val
    · rw [dite_eq_left hi,dite_eq_left hi]
      congr 1
      change (particleRow (d (t+1+n+1)) ⟨n,by omega⟩).val _ =
        (particleRow (d (t+(n+1)+1)) ⟨n,by omega⟩).val _
      exact congrFun (congrArg Subtype.val
        (row_time_congr d (t+1+n+1) (t+(n+1)+1) n (by omega) (by omega) (by omega))) _
    · rw [dite_eq_right hi,dite_eq_right hi]

/-- The full pathwise sequential-update formula after the source time
shear. Both lower bounds are evaluated at the updated array. -/
theorem shearedRaw_update (d : CoverTrajectory) (h : TrajectoryRelated d)
    (t N : ℕ) (q : Slot N) :
    shearedRaw d (t+1) N q.1 q.2 =
      capAt (lowerRight (shearedRaw d (t+1) N) q)
        (max (shearedRaw d t N q.1 q.2 + shearedBit d t q)
          (lowerLeftFloor (shearedRaw d (t+1) N) q)) := by
  have hs := particleRow_eq_bernoulli_update_of_related
    (d (t+q.1.val+1)) (d ((t+q.1.val+1)+1)) (h (t+q.1.val+1))
    (⟨⟨q.1.val,by omega⟩,q.2⟩ : Slot (t+q.1.val+1))
  rw [sheared_lowerRight,sheared_lowerLeftFloor]
  have he : (t+1)+q.1.val+1 = (t+q.1.val+1)+1 := by omega
  change (particleRow (d ((t+1)+q.1.val+1)) ⟨q.1.val,by omega⟩).val q.2 = _
  rw [row_time_congr d ((t+1)+q.1.val+1) ((t+q.1.val+1)+1) q.1.val he (by omega) (by omega)]
  exact hs

theorem shearedRaw_legal (d : CoverTrajectory) (h : TrajectoryRelated d) (t N : ℕ) :
    Legal (shearedRaw d t N) := by
  cases t with
  | zero =>
    rw [shearedRaw_zero]
    exact (packed N).property
  | succ t =>
    constructor
    · intro j
      exact (particleRow (d (t+1+j.val+1)) ⟨j.val,by omega⟩).property
    · intro n hn
      have hi := shiftedRow_interlaces (d (t+n+2)) (n := n) (by omega)
      have hs := particleRow_of_shuffleRegistration (d (t+n+2)) (d ((t+n+2)+1))
        (shuffleRegistration_of_related _ _ (h (t+n+2))) ⟨n+1,by omega⟩
      rw [← hs] at hi
      have he₁ : t+1+n+1 = t+n+2 := by omega
      have he₂ : t+1+(n+1)+1 = (t+n+2)+1 := by omega
      change Interlaces (particleRow (d (t+1+n+1)) ⟨n,by omega⟩).val
        (particleRow (d (t+1+(n+1)+1)) ⟨n+1,by omega⟩).val
      rw [row_time_congr d (t+1+n+1) (t+n+2) n he₁ (by omega) (by omega),
        row_time_congr d (t+1+(n+1)+1) ((t+n+2)+1) (n+1) he₂ (by omega) (by omega)]
      exact hi

def shearedArray (d : CoverTrajectory) (h : TrajectoryRelated d) (t N : ℕ) : Array N :=
  ⟨shearedRaw d t N,shearedRaw_legal d h t N⟩

def shearedInfiniteArray (d : CoverTrajectory) (h : TrajectoryRelated d) (t : ℕ) : InfiniteArray where
  data n := (particleRow (d (t+n+1)) ⟨n,by omega⟩).val
  legal N := shearedRaw_legal d h t N

theorem shearedInfiniteArray_truncate (d : CoverTrajectory) (h : TrajectoryRelated d)
    (t N : ℕ) : (shearedInfiniteArray d h t).truncate N = shearedArray d h t N := rfl

theorem shearedBit_le_one (d : CoverTrajectory) (t : ℕ) {N : ℕ} (q : Slot N) :
    shearedBit d t q ≤ 1 :=
  pairBit_le_one (d (t+q.1.val+1)) ⟨q.1.val,by omega⟩ q.2

theorem shearedArray_zero (d : CoverTrajectory) (h : TrajectoryRelated d) (N : ℕ) :
    shearedArray d h 0 N = packed N := by
  apply Subtype.ext
  exact shearedRaw_zero d N

end InhomogeneousModels.AztecParticle
