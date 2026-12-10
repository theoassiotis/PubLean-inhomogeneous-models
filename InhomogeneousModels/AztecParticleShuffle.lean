module

public import InhomogeneousModels.AztecParticleUpdate
public import InhomogeneousModels.AztecShuffleCornersLocal

/-! The literal local delete/slide/fill relation supplies the dimer
occupation registration used by the deterministic particle update. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

private theorem occupies_southEast_iff (u : AztecShuffle.LocalState) :
    AztecShuffle.Occupies u .southEast ↔
      AztecShuffle.HasSide u .south ∨ AztecShuffle.HasSide u .east := by
  cases u with
  | empty => simp [AztecShuffle.Occupies,AztecShuffle.HasSide]
  | single s => cases s <;> simp [AztecShuffle.Occupies,AztecShuffle.HasSide]
  | pair p => cases p <;> simp [AztecShuffle.Occupies,AztecShuffle.HasSide]

private theorem old_southEast_iff_down {N : ℕ} (d : DimerCover N)
    (x : Fin (N+1)) (j : Fin N) :
    AztecShuffle.Occupies (AztecShuffle.oldEncoding d (x,j.castSucc)) .southEast ↔
      (d.val (x,j)).2 = j.castSucc := by
  rw [occupies_southEast_iff,AztecShuffle.oldEncoding_hasSide,AztecShuffle.oldEncoding_hasSide]
  constructor
  · rintro (⟨⟨s,y,k⟩,ho,he⟩ | ⟨⟨s,y,k⟩,ho,he⟩)
    all_goals
      cases s <;> simp only [embedEdge,Prod.mk.injEq] at he
    all_goals try exact (Side.noConfusion he.1)
    all_goals
      obtain ⟨_,hx,hk⟩ := he
      have hj : k = j := Fin.ext (congrArg (fun a : Fin (N+1) => a.val) hk)
      subst k
      change d.val (left _) = right _ at ho
      first
      | change d.val (y.succ,j) = (y,j.castSucc) at ho
        rw [hx] at ho
        exact congrArg Prod.snd ho
      | change d.val (y.castSucc,j) = (y,j.castSucc) at ho
        rw [hx] at ho
        exact congrArg Prod.snd ho
  · intro hd
    obtain ⟨⟨s,y,k⟩,hv,hh⟩ := d.property (x,j)
    have hj : k = j := by
      apply Fin.ext
      cases s <;> exact congrArg (fun v : Vertical N => v.2.val) hv
    subst k
    cases s with
    | west =>
      have hx : y.castSucc = x := congrArg Prod.fst hv
      right
      refine ⟨(.west,(y,j)),?_,?_⟩
      · change d.val (left _) = right _
        rw [hv,hh]
      · simp only [embedEdge,hx]
    | north =>
      have hx : y.succ = x := congrArg Prod.fst hv
      left
      refine ⟨(.north,(y,j)),?_,?_⟩
      · change d.val (left _) = right _
        rw [hv,hh]
      · simp only [embedEdge,hx]
    | east =>
      have ht : j.succ = j.castSucc := (congrArg Prod.snd hh).trans hd
      have htv := congrArg Fin.val ht
      simp only [Fin.val_succ,Fin.val_castSucc] at htv
      omega
    | south =>
      have ht : j.succ = j.castSucc := (congrArg Prod.snd hh).trans hd
      have htv := congrArg Fin.val ht
      simp only [Fin.val_succ,Fin.val_castSucc] at htv
      omega

/-- Actual local square moves imply the exact selected-row registration.
There is no assumption about particle positions in this hypothesis. -/
theorem shuffleRegistration_of_related {N : ℕ} (d : DimerCover N)
    (e : DimerCover (N+1))
    (h : ∀ q, AztecShuffle.Related (AztecShuffle.oldEncoding d q) (AztecShuffle.newEncoding e q)) :
    ShuffleRegistration d e := by
  intro j x
  have hc := AztecShuffle.related_occupies_complement (h (x,j.castSucc)) .southEast
  have hn : Selected e (x,j.castSucc) ↔
      AztecShuffle.Occupies (AztecShuffle.newEncoding e (x,j.castSucc)) .southEast := by
    rw [occupies_southEast_iff,AztecShuffle.newEncoding_hasSide,AztecShuffle.newEncoding_hasSide]
    rfl
  rw [hn,hc,old_southEast_iff_down]
  have hl := matched_levels d (x,j)
  dsimp only at hl
  simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
  omega

theorem particleRow_eq_bernoulli_update_of_related {N : ℕ}
    (d : DimerCover N) (e : DimerCover (N+1))
    (h : ∀ q, AztecShuffle.Related (AztecShuffle.oldEncoding d q) (AztecShuffle.newEncoding e q))
    (q : Slot N) :
    (particleRow e q.1.castSucc).val q.2 =
      capAt (lowerRight (particleRaw d) q)
        (max (particleRaw d q.1 q.2 + pairBit d q.1 q.2)
          (lowerLeftFloor (particleRaw d) q)) :=
  particleRow_eq_bernoulli_update_of_shuffleRegistration d e (shuffleRegistration_of_related d e h) q

end InhomogeneousModels.AztecParticle
