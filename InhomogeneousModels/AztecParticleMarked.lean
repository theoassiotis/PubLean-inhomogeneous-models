module

public import InhomogeneousModels.AztecParticleTrajectory

                                                                       
                                                                    
                                       
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

def markBit : AztecShuffle.PairDirection → ℕ
  | .westEast => 1 | .northSouth => 0

theorem markBit_le_one (p : AztecShuffle.PairDirection) : markBit p ≤ 1 := by cases p <;> decide

def MarksCompatible {N : ℕ} (d : DimerCover N) (marks : Square N → AztecShuffle.PairDirection) : Prop :=
  ∀ q p, AztecShuffle.newEncoding d q = .pair p → marks q = p

theorem inverse_down_sides {N : ℕ} (d : DimerCover N) (x k : Fin N)
    (hd : (d.val.symm (x,k.castSucc)).2 = k) :
    Occupied d (.west,(x,k)) ∨ Occupied d (.north,(x,k)) := by
  obtain ⟨⟨s,y,l⟩,hv,hh⟩ := d.property (d.val.symm (x,k.castSucc))
  have hr : right (s,(y,l)) = (x,k.castSucc) := hh.trans (d.val.apply_symm_apply _)
  have hl : (left (s,(y,l))).2 = k := (congrArg Prod.snd hv).trans hd
  cases s with
  | west =>
    have hx : y = x := congrArg Prod.fst hr
    have hk : l = k := hl
    subst y l
    left
    unfold Occupied
    rw [hv,Equiv.apply_symm_apply]
    rfl
  | north =>
    have hx : y = x := congrArg Prod.fst hr
    have hk : l = k := hl
    subst y l
    right
    unfold Occupied
    rw [hv,Equiv.apply_symm_apply]
    rfl
  | east =>
    have ht := congrArg (fun p : Horizontal N => p.2.val) hr
    have hk := congrArg Fin.val hl
    simp only [left,right,Fin.val_succ,Fin.val_castSucc] at ht hk
    omega
  | south =>
    have ht := congrArg (fun p : Horizontal N => p.2.val) hr
    have hk := congrArg Fin.val hl
    simp only [left,right,Fin.val_succ,Fin.val_castSucc] at ht hk
    omega

private theorem markBit_eq_east_local (u : AztecShuffle.LocalState)
    (p : AztecShuffle.PairDirection)
    (hm : ∀ q, u = .pair q → p=q)
    (hs : AztecShuffle.HasSide u .south ∨ AztecShuffle.HasSide u .east)
    (hd : AztecShuffle.HasSide u .west ∨ AztecShuffle.HasSide u .north) :
    markBit p = if AztecShuffle.HasSide u .east then 1 else 0 := by
  cases u with
  | empty => simp [AztecShuffle.HasSide] at hs
  | single s => cases s <;> simp_all [AztecShuffle.HasSide]
  | pair q =>
    have he := hm q rfl
    subst p
    cases q <;> simp [markBit,AztecShuffle.HasSide]

theorem markBit_eq_eastBit_of_inverse_down {N : ℕ} (d : DimerCover N)
    (marks : Square N → AztecShuffle.PairDirection) (hm : MarksCompatible d marks)
    (j : Fin N) (i : Fin (j.val+1))
    (hd : (d.val.symm (rowEmbedding d j i,j.castSucc)).2 = j) :
    markBit (marks (rowEmbedding d j i,j)) = eastBit d j i := by
  have hs := particleRow_selected d j i
  have hw := inverse_down_sides d (rowEmbedding d j i) j hd
  have h := markBit_eq_east_local (AztecShuffle.newEncoding d (rowEmbedding d j i,j))
    (marks (rowEmbedding d j i,j)) (hm (rowEmbedding d j i,j))
    (by simpa only [AztecShuffle.newEncoding_hasSide,Selected,Occupied,AztecShuffle.Occupied] using hs)
    (by simpa only [AztecShuffle.newEncoding_hasSide,Occupied,AztecShuffle.Occupied] using hw)
  have heq : AztecShuffle.HasSide (AztecShuffle.newEncoding d (rowEmbedding d j i,j)) .east ↔
      Occupied d (.east,(rowEmbedding d j i,j)) := by
    simpa only [Occupied,AztecShuffle.Occupied] using
      AztecShuffle.newEncoding_hasSide d (rowEmbedding d j i,j) .east
  by_cases he : Occupied d (.east,(rowEmbedding d j i,j))
  · rw [ite_eq_left (heq.mpr he)] at h
    simpa only [eastBit,ite_eq_left he] using h
  · rw [ite_eq_right (fun hs => he (heq.mp hs))] at h
    simpa only [eastBit,ite_eq_right he] using h

theorem shiftedRow_eq_capped_marks {N n : ℕ} (d : DimerCover N) (hn : n+1 < N)
    (marks : Square N → AztecShuffle.PairDirection) (hm : MarksCompatible d marks)
    (i : Fin (n+2)) :
    (shiftedRow d ⟨n+1,hn⟩).val i =
      capAt (rowCap (particleRow d ⟨n,by omega⟩).val i)
        (max ((particleRow d ⟨n+1,hn⟩).val i + markBit (marks (rowEmbedding d ⟨n+1,hn⟩ i,⟨n+1,hn⟩)))
          (rowFloor (particleRow d ⟨n,by omega⟩).val i)) := by
  refine capped_increment_eq _ _ _ _ _ (markBit_le_one _)
    (shiftedCoordinate_bounds d ⟨n+1,hn⟩ i)
    (rowFloor_le_of_interlaces (shiftedRow_interlaces (n := n) d hn) i)
    (rowCap_ge_of_interlaces (shiftedRow_interlaces (n := n) d hn) i) ?_
  intro hl hu
  have hne := lowerRow_ne_of_free (particleRow d ⟨n,by omega⟩).property.monotone i
    ((particleRow d ⟨n+1,hn⟩).val i) hl hu
  have hs : ¬ Selected d (rowEmbedding d ⟨n+1,hn⟩ i,⟨n,by omega⟩) := by
    intro h
    obtain ⟨k,hk⟩ := (selected_iff_particleRow _ _ _).mp h
    exact hne k hk
  have hd := (inverse_down_iff d ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl _).mpr hs
  have he := markBit_eq_eastBit_of_inverse_down d marks hm ⟨n+1,hn⟩ i hd
  change shiftedCoordinate d ⟨n+1,hn⟩ i = _
  rw [shiftedCoordinate,he]

                                                                     
                                                                     
theorem shiftedRow_eq_marked_update {N : ℕ} (d : DimerCover N)
    (marks : Square N → AztecShuffle.PairDirection) (hm : MarksCompatible d marks) (q : Slot N) :
    (shiftedRow d q.1).val q.2 =
      capAt (lowerRight (particleRaw d) q)
        (max (particleRaw d q.1 q.2 + markBit (marks (rowEmbedding d q.1 q.2,q.1)))
          (lowerLeftFloor (particleRaw d) q)) := by
  rcases q with ⟨⟨n,hn⟩,i⟩
  cases n with
  | zero =>
    have hd : (d.val.symm (rowEmbedding d ⟨0,hn⟩ i,(⟨0,hn⟩ : Fin N).castSucc)).2 =
        (⟨0,hn⟩ : Fin N) := by
      have h := matched_levels d
        (d.val.symm (rowEmbedding d ⟨0,hn⟩ i,(⟨0,hn⟩ : Fin N).castSucc))
      rw [Equiv.apply_symm_apply] at h
      apply Fin.ext
      dsimp only [Fin.val_castSucc] at h ⊢
      omega
    have he := markBit_eq_eastBit_of_inverse_down d marks hm ⟨0,hn⟩ i hd
    change shiftedCoordinate d ⟨0,hn⟩ i = _
    simp [lowerRight,lowerLeftFloor,capAt,particleRaw,shiftedCoordinate,he]
  | succ n =>
    have h := shiftedRow_eq_capped_marks d hn marks hm i
    simpa [lowerRight,lowerLeftFloor,rowCap,rowFloor,particleRaw,Nat.add_sub_cancel] using h

end InhomogeneousModels.AztecParticle
