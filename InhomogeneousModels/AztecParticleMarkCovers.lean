module

public import InhomogeneousModels.AztecParticleMarkMeasure

                                                                        
                                                     
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace InhomogeneousModels.AztecParticle
open AztecGeometry
attribute [local irreducible] particleRow rowEmbedding

instance (N : ℕ) : MeasurableSpace (DimerCover N) := ⊤
instance (N : ℕ) : MeasurableSingletonClass (DimerCover N) := ⟨fun _ => trivial⟩

def markedCovers (ω : MarkField) : CoverTrajectory
  | 0 => canonicalCover 0
  | k+1 => AztecShuffle.realizeShuffle (markedCovers ω k) (stageMarks ω k)

theorem markedCovers_related (ω : MarkField) : TrajectoryRelated (markedCovers ω) := by
  intro k q
  exact AztecShuffle.realizeShuffle_related _ _ q

theorem markedCovers_compatible (ω : MarkField) (k : ℕ) :
    MarksCompatible (markedCovers ω (k+1)) (stageMarks ω k) := by
  intro q p hp
  exact AztecShuffle.realizeShuffle_pair_mark _ _ q p hp

@[fun_prop] theorem measurable_markedCovers (k : ℕ) :
    Measurable (fun ω => markedCovers ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_countable (fun p : DimerCover k ×
      (Square (k+1) → AztecShuffle.PairDirection) => AztecShuffle.realizeShuffle p.1 p.2)).comp
      (ih.prodMk (measurable_stageMarks k))

def markedArray (ω : MarkField) (t N : ℕ) : Array N :=
  shearedArray (markedCovers ω) (markedCovers_related ω) t N

theorem markedArray_zero (ω : MarkField) (N : ℕ) : markedArray ω 0 N = packed N :=
  shearedArray_zero _ _ N

private theorem row_time_congr (d : CoverTrajectory) (k l n : ℕ) (he : k=l)
    (hk : n<k) (hl : n<l) :
    particleRow (d k) ⟨n,hk⟩ = particleRow (d l) ⟨n,hl⟩ := by subst l; rfl

private theorem marked_lowerRight (ω : MarkField) (t : ℕ) {N : ℕ} (q : Slot N) :
    lowerRight (markedArray ω (t+1) N).val q =
      lowerRight (particleRaw (markedCovers ω (t+q.1.val+1)))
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
      change (particleRow (markedCovers ω (t+1+n+1)) ⟨n,by omega⟩).val _ =
        (particleRow (markedCovers ω (t+(n+1)+1)) ⟨n,by omega⟩).val _
      exact congrFun (congrArg Subtype.val
        (row_time_congr _ (t+1+n+1) (t+(n+1)+1) n (by omega) (by omega) (by omega))) _
    · rw [dite_eq_right hi,dite_eq_right hi]

private theorem marked_lowerLeftFloor (ω : MarkField) (t : ℕ) {N : ℕ} (q : Slot N) :
    lowerLeftFloor (markedArray ω (t+1) N).val q =
      lowerLeftFloor (particleRaw (markedCovers ω (t+q.1.val+1)))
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
      change (particleRow (markedCovers ω (t+1+n+1)) ⟨n,by omega⟩).val _ =
        (particleRow (markedCovers ω (t+(n+1)+1)) ⟨n,by omega⟩).val _
      exact congrFun (congrArg Subtype.val
        (row_time_congr _ (t+1+n+1) (t+(n+1)+1) n (by omega) (by omega) (by omega))) _
    · rw [dite_eq_right hi,dite_eq_right hi]

                                                                      
                                                                     
theorem markedArray_update (ω : MarkField) (t N : ℕ) (q : Slot N) :
    (markedArray ω (t+1) N).val q.1 q.2 =
      capAt (lowerRight (markedArray ω (t+1) N).val q)
        (max ((markedArray ω t N).val q.1 q.2 +
          markBit (ω (t,q.1.val) ((markedArray ω t N).val q.1 q.2)))
          (lowerLeftFloor (markedArray ω (t+1) N).val q)) := by
  have hs := shiftedRow_eq_marked_update (markedCovers ω (t+q.1.val+1))
    (stageMarks ω (t+q.1.val)) (markedCovers_compatible ω (t+q.1.val))
    (⟨⟨q.1.val,by omega⟩,q.2⟩ : Slot (t+q.1.val+1))
  have hr := particleRow_of_shuffleRegistration (markedCovers ω (t+q.1.val+1))
    (markedCovers ω ((t+q.1.val+1)+1))
    (shuffleRegistration_of_related _ _ (markedCovers_related ω (t+q.1.val+1)))
    ⟨q.1.val,by omega⟩
  rw [← hr] at hs
  simp only [Fin.castSucc_mk] at hs
  rw [marked_lowerRight,marked_lowerLeftFloor]
  change (particleRow (markedCovers ω ((t+1)+q.1.val+1)) ⟨q.1.val,by omega⟩).val q.2 = _
  rw [row_time_congr (markedCovers ω) ((t+1)+q.1.val+1) ((t+q.1.val+1)+1)
    q.1.val (by omega) (by omega) (by omega)]
  simpa only [stageMarks,Nat.add_sub_cancel,particleRaw,markedArray,shearedArray,shearedRaw,
    particleRow] using hs

end InhomogeneousModels.AztecParticle
