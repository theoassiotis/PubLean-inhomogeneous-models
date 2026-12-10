module

public import InhomogeneousModels.HeightDualityBirthWindowStable

/-! Finite-depth forms of the source diagonal geometry. These retain arbitrary
legal source states, so the subsequent projection is a genuine forward lumping. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

theorem finite_index_le {N : ℕ} (z : Array N) (n : Fin N) (i : Fin (n.val+1)) :
    i.val ≤ z.val n i := by
  suffices H : ∀ k (i : Fin (n.val+1)), i.val = k → k ≤ z.val n i from H i.val i rfl
  intro k
  induction k with
  | zero => intro i _; exact Nat.zero_le _
  | succ k ih =>
    intro i hi
    let j : Fin (n.val+1) := ⟨k,by have := i.isLt; omega⟩
    have hj := ih j rfl
    have hji := z.property.1 n (show j < i by change k < i.val; omega)
    omega

theorem finite_particle_eq {N : ℕ} (z : Array N) (q : Slot N) :
    z.val q.1 q.2 = q.2.val + finiteValue z q.2.val (q.1.val-q.2.val) := by
  rcases q with ⟨⟨n,hn⟩,⟨i,hi⟩⟩
  change i < n+1 at hi
  have hidx := finite_index_le z ⟨n,hn⟩ ⟨i,hi⟩
  simp only [Fin.val_mk] at hidx ⊢
  unfold finiteValue
  rw [show i+(n-i)=n by omega,toDetState_entry z.val hn hi]
  omega

theorem finite_pushedBy_iff_plateau {N : ℕ} (z : Array N) (q s : Slot N) :
    pushedBy z.val q s ↔ q.2.val ≤ s.2.val ∧
      s.1.val-s.2.val = q.1.val-q.2.val ∧
      finiteValue z s.2.val (q.1.val-q.2.val) = finiteValue z q.2.val (q.1.val-q.2.val) := by
  have hqbound : q.2.val≤q.1.val := Nat.le_of_lt_succ q.2.isLt
  have hsbound : s.2.val≤s.1.val := Nat.le_of_lt_succ s.2.isLt
  have hq := finite_particle_eq z q
  have hs := finite_particle_eq z s
  constructor
  · intro h
    obtain ⟨hle,hidx,hall⟩ := h
    have hindex : s.2.val = q.2.val+(s.1.val-q.1.val) := hidx
    have hsame : s.1.val-s.2.val=q.1.val-q.2.val := by omega
    refine ⟨by omega,hsame,?_⟩
    have he := hall s hle le_rfl hidx
    rw [hsame] at hs
    omega
  · rintro ⟨hcol,hsame,he⟩
    have hle : q.1.val≤s.1.val := by omega
    have hidx : s.2.val=q.2.val+(s.1.val-q.1.val) := by omega
    refine ⟨hle,hidx,?_⟩
    intro t hqt hts hti
    have htbound : t.2.val≤t.1.val := Nat.le_of_lt_succ t.2.isLt
    have hti' : t.2.val=q.2.val+(t.1.val-q.1.val) := hti
    have htr : t.1.val-t.2.val=q.1.val-q.2.val := by omega
    have hqi : q.2.val≤t.2.val := by omega
    have his : t.2.val≤s.2.val := by omega
    have hlo := finiteValue_mono_index z q.2.val t.2.val (q.1.val-q.2.val) hqi
      (by have := t.1.isLt; omega)
    have hhi := finiteValue_mono_index z t.2.val s.2.val (q.1.val-q.2.val) his
      (by have := s.1.isLt; omega)
    have hvalue : finiteValue z t.2.val (q.1.val-q.2.val) =
        finiteValue z q.2.val (q.1.val-q.2.val) := le_antisymm (hhi.trans he.le) hlo
    have ht := finite_particle_eq z t
    rw [htr,hvalue] at ht
    omega

def finiteAvailable {N : ℕ} (z : Array N) (q : Slot N) : Prop :=
  q.1.val-q.2.val = 0 ∨ finiteValue z q.2.val (q.1.val-q.2.val) <
    finiteValue z q.2.val ((q.1.val-q.2.val)-1)

theorem finiteAvailable_iff_not_blocked {N : ℕ} (z : Array N) (q : Slot N) :
    finiteAvailable z q ↔ lowerRight z.val q ≠ some (z.val q.1 q.2) := by
  rcases q with ⟨⟨n,hn⟩,⟨i,hi⟩⟩
  change i < n+1 at hi
  simp only [finiteAvailable, Fin.val_mk]
  have hib : i ≤ n := by omega
  by_cases hlow : i < n
  · have hr : n-i ≠ 0 := by omega
    have hprev : i < n-1+1 := by omega
    let p : Slot N := ⟨⟨n-1,by omega⟩,⟨i,hprev⟩⟩
    have hp := finite_particle_eq z p
    have hq := finite_particle_eq z ⟨⟨n,hn⟩,⟨i,hi⟩⟩
    dsimp only [p] at hp
    simp only [Fin.val_mk] at hp hq
    rw [show n-1-i = (n-i)-1 by omega] at hp
    have hanti := finiteValue_succ_le z i ((n-i)-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n-i by omega)] at hanti
    simp only [hr,false_or,lowerRight,Fin.val_mk,hlow,dite_eq_left,
      Option.some.injEq,ne_eq]
    omega
  · have hr : n-i = 0 := by omega
    simp [hr,lowerRight,hlow]

theorem finite_birthUpdate_eq_plateau {N : ℕ} (z : Array N) (q s : Slot N) :
    birthUpdate z.val q s.1 s.2 = z.val s.1 s.2 +
      if finiteAvailable z q ∧ q.2.val ≤ s.2.val ∧
        s.1.val-s.2.val = q.1.val-q.2.val ∧
        finiteValue z s.2.val (q.1.val-q.2.val) = finiteValue z q.2.val (q.1.val-q.2.val)
      then 1 else 0 := by
  by_cases ha : finiteAvailable z q
  · have hn := (finiteAvailable_iff_not_blocked z q).1 ha
    simp only [birthUpdate,ite_eq_right hn,finite_pushedBy_iff_plateau,ha,true_and]
    split_ifs <;> omega
  · have hb : lowerRight z.val q = some (z.val q.1 q.2) := by
      by_contra hn
      exact ha ((finiteAvailable_iff_not_blocked z q).2 hn)
    simp [birthUpdate,hb,ha]

theorem birthArray_le {N : ℕ} (z : Array N) (q : Slot N) : z.val ≤ (birthArray z q).val := by
  intro n i
  change z.val n i ≤ birthUpdate z.val q n i
  rw [finite_birthUpdate_eq_plateau z q ⟨n,i⟩]
  exact Nat.le_add_right _ _

theorem finite_birthArray_value {N : ℕ} (z : Array N) (q : Slot N) (k s : ℕ) (hks : k+s < N) :
    finiteValue (birthArray z q) k s = finiteValue z k s +
      if finiteAvailable z q ∧ q.2.val ≤ k ∧ s = q.1.val-q.2.val ∧
        finiteValue z k (q.1.val-q.2.val) = finiteValue z q.2.val (q.1.val-q.2.val)
      then 1 else 0 := by
  let p := clockSlot N k s hks
  have hp := finite_particle_eq z p
  have hn := finite_particle_eq (birthArray z q) p
  have hu := finite_birthUpdate_eq_plateau z q p
  change (birthArray z q).val p.1 p.2 = _ at hu
  simp only [p,clockSlot,Nat.add_sub_cancel_left] at hp hn hu
  split_ifs at hu ⊢ <;> omega

end InhomogeneousModels.HeightDualityBirthWindow
