module

public import InhomogeneousModels.AztecParticleInterlacing

/-! Deterministic cap/max form of the shuffled particle move. Free square
choices are west-east versus north-south pairs; singleton orientations are
forced by the already updated lower row. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

/-- The Bernoulli outcome stored by a west-east pair in the selected cell.
Singletons carry outcome zero; their forced displacement is supplied by
the cap and push bounds. -/
def pairBit {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) : ℕ :=
  if Occupied d (.east,(rowEmbedding d j i,j)) ∧
      Occupied d (.west,(rowEmbedding d j i,j)) then 1 else 0

theorem pairBit_le_one {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) :
    pairBit d j i ≤ 1 := by unfold pairBit; split_ifs <;> omega

theorem east_companion_of_inverse_down {N : ℕ} (d : DimerCover N) (x k : Fin N)
    (he : Occupied d (.east,(x,k)))
    (hd : (d.val.symm (x,k.castSucc)).2 = k) : Occupied d (.west,(x,k)) := by
  obtain ⟨⟨s,y,l⟩,hv,hh⟩ := d.property (d.val.symm (x,k.castSucc))
  have hr : right (s,(y,l)) = (x,k.castSucc) := hh.trans (d.val.apply_symm_apply _)
  have hl : (left (s,(y,l))).2 = k := (congrArg Prod.snd hv).trans hd
  cases s with
  | west =>
    have hx : y = x := congrArg Prod.fst hr
    have hk : l = k := hl
    subst y l
    unfold Occupied
    rw [hv,Equiv.apply_symm_apply]
    rfl
  | north =>
    have hx : y = x := congrArg Prod.fst hr
    have hk : l = k := hl
    subst y l
    have hn : Occupied d (.north,(x,k)) := by
      unfold Occupied
      rw [hv,Equiv.apply_symm_apply]
      rfl
    have hright : (x,k.succ) = (x,k.castSucc) := he.symm.trans hn
    have ht := congrArg (fun p : Horizontal N => p.2.val) hright
    simp only [Fin.val_succ,Fin.val_castSucc] at ht
    omega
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

theorem pairBit_eq_eastBit_of_inverse_down {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1))
    (hd : (d.val.symm (rowEmbedding d j i,j.castSucc)).2 = j) :
    pairBit d j i = eastBit d j i := by
  by_cases he : Occupied d (.east,(rowEmbedding d j i,j))
  · have hw := east_companion_of_inverse_down d _ _ he hd
    simp [pairBit,eastBit,he,hw]
  · simp [pairBit,eastBit,he]

def rowCap {m : ℕ} (b : Fin m → ℕ) (i : Fin (m+1)) : Option ℕ :=
  if h : i.val < m then some (b ⟨i.val,h⟩) else none

def rowFloor {m : ℕ} (b : Fin m → ℕ) (i : Fin (m+1)) : ℕ :=
  if h : 0 < i.val then b ⟨i.val-1,by have := i.isLt; omega⟩ + 1 else 0

/-- The elementary forced/free decomposition of equation (4). -/
theorem capped_increment_eq (old next lo coin : ℕ) (hi : Option ℕ)
    (hcoin : coin ≤ 1) (hstep : old ≤ next ∧ next ≤ old+1)
    (hlo : lo ≤ next) (hhi : ∀ b, hi = some b → next ≤ b)
    (hfree : lo ≤ old → (∀ b, hi = some b → old < b) → next = old+coin) :
    next = capAt hi (max (old+coin) lo) := by
  cases hi with
  | none =>
    change next = max (old+coin) lo
    by_cases hl : lo ≤ old
    · have hf := hfree hl (by intro b hb; cases hb)
      omega
    · omega
  | some b =>
    have hb := hhi b rfl
    change next = min b (max (old+coin) lo)
    by_cases hl : lo ≤ old
    · by_cases hu : old < b
      · have hf := hfree hl (by intro c hc; cases Option.some.inj hc; exact hu)
        omega
      · omega
    · omega

theorem rowFloor_le_of_interlaces {m : ℕ} {b : Fin m → ℕ} {a : Fin (m+1) → ℕ}
    (h : Interlaces b a) (i : Fin (m+1)) : rowFloor b i ≤ a i := by
  unfold rowFloor
  split_ifs with hi
  · have hb := (h ⟨i.val-1,by have := i.isLt; omega⟩).2
    have he : (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m).succ = i := Fin.ext (by simp; omega)
    rw [he] at hb
    omega
  · omega

theorem rowCap_ge_of_interlaces {m : ℕ} {b : Fin m → ℕ} {a : Fin (m+1) → ℕ}
    (h : Interlaces b a) (i : Fin (m+1)) (c : ℕ) (hc : rowCap b i = some c) :
    a i ≤ c := by
  unfold rowCap at hc
  split_ifs at hc with hi
  · have hb := (h ⟨i.val,hi⟩).1
    have he : (⟨i.val,hi⟩ : Fin m).castSucc = i := Fin.ext rfl
    rw [he] at hb
    cases Option.some.inj hc
    exact hb

                                                                     
                            
theorem lowerRow_ne_of_free {m : ℕ} {b : Fin m → ℕ} (hb : Monotone b)
    (i : Fin (m+1)) (old : ℕ) (hl : rowFloor b i ≤ old)
    (hu : ∀ c, rowCap b i = some c → old < c) : ∀ k, b k ≠ old := by
  intro k he
  by_cases hk : k.val < i.val
  · have hi : 0 < i.val := by omega
    have hf : b ⟨i.val-1,by have := i.isLt; omega⟩ + 1 ≤ old := by
      unfold rowFloor at hl
      rw [dite_eq_left hi] at hl
      exact hl
    have hm := hb (show k ≤ ⟨i.val-1,by have := i.isLt; omega⟩ by exact Nat.le_sub_one_of_lt hk)
    omega
  · have hi : i.val < m := by have := k.isLt; omega
    have hc : rowCap b i = some (b ⟨i.val,hi⟩) := by simp [rowCap,hi]
    have hm := hb (show (⟨i.val,hi⟩ : Fin m) ≤ k from Nat.le_of_not_gt hk)
    have ht := hu _ hc
    omega

                                                                     
                                                                   
theorem shiftedRow_eq_capped {N n : ℕ} (d : DimerCover N) (hn : n+1 < N)
    (i : Fin (n+2)) :
    (shiftedRow d ⟨n+1,hn⟩).val i =
      capAt (rowCap (particleRow d ⟨n,by omega⟩).val i)
        (max ((particleRow d ⟨n+1,hn⟩).val i + pairBit d ⟨n+1,hn⟩ i)
          (rowFloor (particleRow d ⟨n,by omega⟩).val i)) := by
  refine capped_increment_eq _ _ _ _ _ (pairBit_le_one d ⟨n+1,hn⟩ i)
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
  have he := pairBit_eq_eastBit_of_inverse_down d ⟨n+1,hn⟩ i hd
  change shiftedCoordinate d ⟨n+1,hn⟩ i = _
  rw [shiftedCoordinate,he]

theorem shiftedRow_bottom_eq {N : ℕ} (d : DimerCover N) (hN : 0 < N) (i : Fin 1) :
    (shiftedRow d ⟨0,hN⟩).val i =
      (particleRow d ⟨0,hN⟩).val i + pairBit d ⟨0,hN⟩ i := by
  have hd : (d.val.symm (rowEmbedding d ⟨0,hN⟩ i,(⟨0,hN⟩ : Fin N).castSucc)).2 =
      (⟨0,hN⟩ : Fin N) := by
    have h := matched_levels d
      (d.val.symm (rowEmbedding d ⟨0,hN⟩ i,(⟨0,hN⟩ : Fin N).castSucc))
    rw [Equiv.apply_symm_apply] at h
    apply Fin.ext
    dsimp only [Fin.val_castSucc] at h ⊢
    omega
  have he := pairBit_eq_eastBit_of_inverse_down d ⟨0,hN⟩ i hd
  change shiftedCoordinate d ⟨0,hN⟩ i = _
  rw [shiftedCoordinate,he]

/-- Equation (4) with the source time registration: the updated lower
row is the old cover's lower row. -/
theorem shiftedRow_eq_bernoulli_update {N : ℕ} (d : DimerCover N) (q : Slot N) :
    (shiftedRow d q.1).val q.2 =
      capAt (lowerRight (particleRaw d) q)
        (max (particleRaw d q.1 q.2 + pairBit d q.1 q.2)
          (lowerLeftFloor (particleRaw d) q)) := by
  rcases q with ⟨⟨n,hn⟩,i⟩
  cases n with
  | zero =>
    rw [shiftedRow_bottom_eq d hn i]
    simp [lowerRight,lowerLeftFloor,capAt,particleRaw]
  | succ n =>
    have h := shiftedRow_eq_capped d hn i
    simpa [lowerRight,lowerLeftFloor,rowCap,rowFloor,particleRaw,Nat.add_sub_cancel] using h

/-- The deterministic particle-coordinate assertion behind Proposition
12.8, once delete/slide/fill has supplied its literal occupation registration. -/
theorem particleRow_eq_bernoulli_update_of_shuffleRegistration {N : ℕ}
    (d : DimerCover N) (e : DimerCover (N+1)) (h : ShuffleRegistration d e) (q : Slot N) :
    (particleRow e q.1.castSucc).val q.2 =
      capAt (lowerRight (particleRaw d) q)
        (max (particleRaw d q.1 q.2 + pairBit d q.1 q.2)
          (lowerLeftFloor (particleRaw d) q)) := by
  rw [particleRow_of_shuffleRegistration d e h]
  exact shiftedRow_eq_bernoulli_update d q

end InhomogeneousModels.AztecParticle
