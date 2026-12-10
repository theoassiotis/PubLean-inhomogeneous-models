module

public import InhomogeneousModels.AztecParticleShift
public import Mathlib.Data.Fin.Tuple.Sort

                                                                         
                                                                          
                                                             
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

theorem matched_space {N : ℕ} (d : DimerCover N) (v : Vertical N) :
    (d.val v).1.val = v.1.val ∨ (d.val v).1.val + 1 = v.1.val := by
  obtain ⟨⟨s,x,j⟩,hv,hh⟩ := d.property v
  rw [← hh,← hv]
  cases s <;> simp [left,right]

theorem inverse_down_iff {N : ℕ} (d : DimerCover N)
    (j k : Fin N) (hjk : j.val+1=k.val) (x : Fin N) :
    (d.val.symm (x,k.castSucc)).2 = k ↔ ¬ Selected d (x,j) := by
  have hs : j.succ = k.castSucc := Fin.ext hjk
  rw [selected_iff_inverse_level,hs]
  have h := matched_levels d (d.val.symm (x,k.castSucc))
  rw [Equiv.apply_symm_apply] at h
  simp only [Fin.val_castSucc] at h
  simp only [Fin.ext_iff]
  omega

private theorem lower_prefix_card {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1)) :
    (Finset.univ.filter (fun x : Fin N =>
      x.val < (particleRow d j).val i ∧ Selected d (x,j))).card = i.val := by
  have he : (Finset.univ.filter (fun x : Fin N =>
      x.val < (particleRow d j).val i ∧ Selected d (x,j))).card =
      (Finset.Iio i).card := by
    symm
    apply Finset.card_bij (fun k _ => rowEmbedding d j k)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (particleRow d j).property (Finset.mem_Iio.mp hk),particleRow_selected d j k⟩
    · intro a ha b hb hab
      exact (rowEmbedding d j).injective hab
    · intro x hx
      obtain ⟨hx',hs⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k,hk⟩ := (selected_iff_particleRow d x j).mp hs
      refine ⟨k,Finset.mem_Iio.mpr ?_,Fin.ext hk⟩
      exact (particleRow d j).property.lt_iff_lt.mp (by simpa only [hk] using hx')
  rw [he,Fin.card_Iio]

private theorem shifted_prefix_card {N : ℕ} (d : DimerCover N) (j : Fin N) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (N+1) =>
      x.val ≤ r ∧ (d.val (x,j)).2 = j.succ)).card =
    (Finset.univ.filter (fun i : Fin (j.val+1) => (shiftedRow d j).val i ≤ r)).card := by
  symm
  apply Finset.card_bij (fun i _ =>
    (⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ : Fin (N+1)))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,
      by rw [shifted_source_match]⟩
  · intro a ha b hb hab
    exact (shiftedCoordinate_strictMono d j).injective (congrArg Fin.val hab)
  · intro x hx
    obtain ⟨hx',hu⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i,hi⟩ := (matched_up_iff_shiftedRow d j x).mp hu
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,Fin.ext hi⟩

private theorem down_prefix_card {N : ℕ} (d : DimerCover N) (j k : Fin N)
    (hjk : j.val+1=k.val) (r : Fin N) (hr : Selected d (r,j)) :
    (Finset.univ.filter (fun x : Fin (N+1) =>
      x.val ≤ r.val ∧ (d.val (x,k)).2 = k.castSucc)).card =
    (Finset.univ.filter (fun x : Fin N =>
      x.val < r.val ∧ (d.val.symm (x,k.castSucc)).2 = k)).card := by
  apply Finset.card_bij (fun x _ => (d.val (x,k)).1)
  · intro x hx
    obtain ⟨hx',hd⟩ := (Finset.mem_filter.mp hx).2
    have hspace := matched_space d (x,k)
    dsimp only at hspace
    have hr' : (d.val (x,k)).1.val ≠ r.val := by
      intro he
      have hh : d.val (x,k) = (r,k.castSucc) := Prod.ext (Fin.ext he) hd
      have hi : (d.val.symm (r,k.castSucc)).2 = k := by rw [← hh,Equiv.symm_apply_apply]
      exact (inverse_down_iff d j k hjk r).mp hi hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,?_⟩
    have hp : ((d.val (x,k)).1,k.castSucc) = d.val (x,k) := Prod.ext rfl hd.symm
    rw [hp,Equiv.symm_apply_apply]
  · intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.2
    have hh : d.val (x,k) = d.val (y,k) := Prod.ext he (hx'.trans hy'.symm)
    exact congrArg Prod.fst (d.val.injective hh)
  · intro x hx
    obtain ⟨hx',hd⟩ := (Finset.mem_filter.mp hx).2
    let v := d.val.symm (x,k.castSucc)
    have hv : v.2 = k := hd
    have hh : d.val (v.1,k) = (x,k.castSucc) := by
      rw [show (v.1,k) = v from Prod.ext rfl hv.symm,Equiv.apply_symm_apply]
    have hs := matched_space d (v.1,k)
    rw [hh] at hs
    dsimp only at hs
    refine ⟨v.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,?_⟩,?_⟩
    · rw [hh]
    · exact congrArg Prod.fst hh

/-- A selected lower-row point cuts the shifted upper row after exactly
one more point than its lower-row rank. -/
theorem shifted_prefix_at_lower {N : ℕ} (d : DimerCover N) (j k : Fin N)
    (hjk : j.val+1=k.val) (i : Fin (j.val+1)) :
    (Finset.univ.filter (fun a : Fin (k.val+1) =>
      (shiftedRow d k).val a ≤ (particleRow d j).val i)).card = i.val+1 := by
  let r : Fin N := rowEmbedding d j i
  have hr : Selected d (r,j) := particleRow_selected d j i
  have hdown := down_prefix_card d j k hjk r hr
  let V : Finset (Fin (N+1)) := Finset.univ.filter (fun x => x.val ≤ r.val)
  let H : Finset (Fin N) := Finset.univ.filter (fun x => x.val < r.val)
  have hV : V.card = r.val+1 := by
    have he : V = Finset.Iic r.castSucc := by ext x; simp [V,Fin.le_iff_val_le_val]
    rw [he,Fin.card_Iic]
    rfl
  have hH : H.card = r.val := by
    have he : H = Finset.Iio r := by
      ext x
      simp only [H,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
      rfl
    rw [he,Fin.card_Iio]
  have hpV := Finset.card_filter_add_card_filter_not (s := V)
    (fun x => (d.val (x,k)).2 = k.castSucc)
  have hpH := Finset.card_filter_add_card_filter_not (s := H)
    (fun x => (d.val.symm (x,k.castSucc)).2 = k)
  have heV : V.filter (fun x => ¬ (d.val (x,k)).2 = k.castSucc) =
      Finset.univ.filter (fun x : Fin (N+1) => x.val ≤ r.val ∧ (d.val (x,k)).2 = k.succ) := by
    ext x
    have he := matched_levels d (x,k)
    dsimp only at he
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,
      Fin.val_castSucc,Fin.val_succ]
    omega
  have heH : H.filter (fun x => ¬ (d.val.symm (x,k.castSucc)).2 = k) =
      Finset.univ.filter (fun x : Fin N => x.val < r.val ∧ Selected d (x,j)) := by
    ext x
    simp [H,inverse_down_iff d j k hjk x]
  have heVD : V.filter (fun x => (d.val (x,k)).2 = k.castSucc) =
      Finset.univ.filter (fun x : Fin (N+1) => x.val ≤ r.val ∧ (d.val (x,k)).2 = k.castSucc) := by
    ext x; simp [V]
  have heHD : H.filter (fun x => (d.val.symm (x,k.castSucc)).2 = k) =
      Finset.univ.filter (fun x : Fin N => x.val < r.val ∧ (d.val.symm (x,k.castSucc)).2 = k) := by
    ext x; simp [H]
  rw [heV,heVD,hV,shifted_prefix_card] at hpV
  rw [heH,heHD,hH] at hpH
  have hlo := lower_prefix_card d j i
  change (Finset.univ.filter (fun x : Fin N => x.val < r.val ∧ Selected d (x,j))).card = i.val at hlo
  rw [hlo] at hpH
  change (Finset.univ.filter (fun a : Fin (k.val+1) => (shiftedRow d k).val a ≤ r.val)).card = i.val+1
  omega

/-- The lower row from the old cover is the updated blocking row for the
shifted upper row, exactly as required by the level-dependent time shear. -/
theorem shiftedRow_interlaces {N n : ℕ} (d : DimerCover N)
    (hj : n+1 < N) :
    Interlaces (particleRow d ⟨n,by omega⟩).val (shiftedRow d ⟨n+1,by omega⟩).val := by
  intro i
  have hp := shifted_prefix_at_lower d ⟨n,by omega⟩ ⟨n+1,by omega⟩ rfl i
  constructor
  · apply (Tuple.lt_card_le_iff_apply_le_of_monotone
      (shiftedRow d ⟨n+1,by omega⟩).property.monotone).mp
    rw [hp]
    exact Nat.lt_succ_self _
  · by_contra h
    have hh : (shiftedRow d ⟨n+1,by omega⟩).val i.succ ≤
        (particleRow d ⟨n,by omega⟩).val i := le_of_not_gt h
    have hc := (Tuple.lt_card_le_iff_apply_le_of_monotone
      (shiftedRow d ⟨n+1,by omega⟩).property.monotone).mpr hh
    rw [hp] at hc
    simp only [Fin.val_succ] at hc
    omega

end InhomogeneousModels.AztecParticle
