module

public import KM.GeneralGibbsClockDisplacement
public import KM.GeneralGibbsProjectivity
public import KM.GeneralGibbsKilledBoxes

/-! Local geometry for the top row while its lower prefix is in a fixed box.
Far from that box the top clock is the unrestricted single-site clock, with
the original wall test. A lower push can affect only the bounded central band. -/

@[expose] public section

noncomputable section

namespace KM.GeneralGibbs

attribute [local instance] Classical.propDecidable

variable {L : Lattice} {A : Layout} {d : ℕ}

private theorem size_le_succ (A : Layout) (d : ℕ) : A.size d ≤ d+1 := by
  cases A with
  | increasing => rfl
  | alternating => simp [Layout.size, rowSize]; omega

theorem abs_atCoord_le_of_boxSafe {B : ℕ} {a : LegalState L A d} (h : boxSafe B a)
    (j i : ℕ) : |atCoord a.val j i| ≤ (B : ℤ) := by
  unfold atCoord
  split_ifs with hj hi
  · exact abs_le.mpr (h ⟨j,hj⟩ ⟨i,hi⟩)
  all_goals simp

/-- The lower prefix stays in a signed box throughout this local test. -/
def prefixBox (B : ℕ) (a : LegalState L A (d+1)) : Prop :=
  boxSafe B (restrictLegal (Nat.le_succ d) a)

theorem abs_lowerCoord_le_of_prefixBox {B : ℕ} {a : LegalState L A (d+1)}
    (h : prefixBox B a) (hd : 0 < d) (j : ℕ) :
    |atCoord a.val (d-1) j| ≤ (B : ℤ) := by
  rw [← atCoord_restrict (Nat.le_succ d) a.prop (show d-1 < d by omega)]
  exact abs_atCoord_le_of_boxSafe h _ _

theorem atCoord_fin (a : Grid d) (l i : Fin d) :
    atCoord a l.val i.val = a l i := by simp [atCoord, l.isLt, i.isLt]

/-- A unit change at a site beyond the lower box preserves every
comparison with the frozen lower row. -/
private theorem adjacent_update_far (A : Layout) (d B : ℕ) (y x : ℕ → ℤ)
    (i : ℕ) (v : ℤ) (hy : ∀ j, |y j| ≤ (B : ℤ))
    (hfar : (B : ℤ)+1 < |x i|) (hstep : x i-1 ≤ v ∧ v ≤ x i+1)
    (h : Adjacent A d y x) : Adjacent A d y (Function.update x i v) := by
  classical
  have hcmp (j k : ℕ) :
      (y j ≤ Function.update x i v k ↔ y j ≤ x k) ∧
        (Function.update x i v k ≤ y j ↔ x k ≤ y j) := by
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      have hY := abs_le.mp (hy j)
      have hX : x i < -(B : ℤ)-1 ∨ (B : ℤ)+1 < x i := by
        by_contra hn
        push Not at hn
        exact (not_le_of_gt hfar) (abs_le.mpr ⟨by omega,hn.2⟩)
      rcases hX with hx | hx <;> constructor <;> omega
    · rw [Function.update_of_ne hk]
      exact ⟨Iff.rfl,Iff.rfl⟩
  unfold Adjacent at *
  split_ifs at h ⊢
  · intro j hj
    have hj' := h j hj
    refine ⟨(hcmp j j).1.mpr hj'.1, fun hjnext => ?_⟩
    exact lt_of_not_ge (fun hge => (not_le_of_gt (hj'.2 hjnext)) ((hcmp (j+1) j).1.mp hge))
  · intro j hj
    have hj' := h j hj
    refine ⟨(hcmp j j).2.mpr hj'.1, ?_⟩
    exact lt_of_not_ge (fun hge => (not_le_of_gt hj'.2) ((hcmp j (j+1)).2.mp hge))

theorem topClock_enabled_far (B : ℕ) (a : LegalState L A (d+1))
    (hP : prefixBox B a) (i : Fin (d+1)) (δ : Direction) (hi : i.val < A.size d)
    (hfar : (B : ℤ)+1 < |a.val (Fin.last d) i|)
    (hsite : InLattice L (match δ with
      | .right => a.val (Fin.last d) i + 1
      | .left => a.val (Fin.last d) i - 1)) :
    Enabled L A a.val (Fin.last d) i δ := by
  let x := atCoord a.val d
  let v : ℤ := match δ with | .right => x i.val + 1 | .left => x i.val - 1
  have hx : x i.val = a.val (Fin.last d) i := atCoord_fin a.val (Fin.last d) i
  have hv : InLattice L v := by cases δ <;> simpa only [v,hx] using hsite
  have hf : (B : ℤ)+1 < |x i.val| := by simpa only [hx] using hfar
  have hstep : x i.val-1 ≤ v ∧ v ≤ x i.val+1 := by
    cases δ <;> dsimp [v] <;> omega
  have hAdj (hd : 0 < d) : Adjacent A d (atCoord a.val (d-1)) (Function.update x i.val v) :=
    adjacent_update_far A d B _ _ _ _ (abs_lowerCoord_le_of_prefixBox hP hd) hf hstep
      (a.prop.2.2.2 d hd (Nat.lt_succ_self d))
  unfold Enabled
  simp only [Fin.val_last]
  have hAttempt : attempted a.val d i.val δ = Function.update x i.val v := by
    funext j
    by_cases hj : j = i.val
    · subst j
      cases δ <;> simp [attempted, v, x]
    · simp [attempted, v, x, Function.update_of_ne hj]
  rw [hAttempt]
  refine ⟨hi, ?_, ?_, hAdj⟩
  · rwa [Function.update_self]
  · by_cases hd : 0 < d
    · exact ordered_of_adjacent A hd (hAdj hd)
    · intro j k hj hk
      have h := size_le_succ A d
      omega

/-- The top-layer clock update changes precisely its own coordinate if enabled. -/
theorem topClock_entry (a : LegalState L A (d+1)) (i j : Fin (d+1)) (δ : Direction) :
    (legalMove a (Fin.last d, i, δ)).val (Fin.last d) j =
      if Enabled L A a.val (Fin.last d) i δ ∧ j = i then
        (match δ with | .right => a.val (Fin.last d) i + 1 | .left => a.val (Fin.last d) i - 1)
      else a.val (Fin.last d) j := by
  classical
  change clockMove L A a.val (Fin.last d, i, δ) (Fin.last d) j = _
  by_cases he : Enabled L A a.val (Fin.last d) i δ
  · rw [clockMove, ite_eq_left he]
    have hprop : propagated A a.val d i.val δ d = attempted a.val d i.val δ := by
      cases d <;> simp [propagated]
    by_cases hj : j.val < A.size d
    · simp only [Fin.val_last, hj, ite_true, hprop, he, true_and, attempted]
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, ite_true]
        have ht := atCoord_fin a.val (Fin.last d) i
        simp only [Fin.val_last] at ht
        cases δ <;> rw [ht]
      · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        rw [Function.update_of_ne hne, ite_eq_right hji]
        simpa only [Fin.val_last] using atCoord_fin a.val (Fin.last d) j
    · have hzero := a.prop.1 (Fin.last d) j (Nat.le_of_not_lt hj)
      have hji : j ≠ i := fun h => hj (h ▸ he.1)
      simp [Fin.val_last, hj, hji, hzero]
  · simp [clockMove, he]

/-- At a top-layer wall attempt the complete array stays fixed. -/
theorem topClock_blocked_of_outside (a : LegalState L A (d+1)) (i : Fin (d+1))
    (δ : Direction) (h : ¬ InLattice L (match δ with
      | .right => a.val (Fin.last d) i + 1
      | .left => a.val (Fin.last d) i - 1)) :
    legalMove a (Fin.last d, i, δ) = a := by
  apply Subtype.ext
  have he : ¬ Enabled L A a.val (Fin.last d) i δ := by
    intro en
    apply h
    have hw := en.2.1
    unfold attempted at hw
    rw [Function.update_self, atCoord_fin a.val (Fin.last d) i] at hw
    exact hw
  simp [legalMove, clockMove, he]

private theorem repair_far_eq (A : Layout) (d B i : ℕ) (y y' x : ℕ → ℤ)
    (hi : i < A.size d) (hy : ∀ j, |y j| ≤ (B : ℤ)) (hy' : ∀ j, |y' j| ≤ (B : ℤ))
    (hfar : (B : ℤ)+1 < |x i|) (ha : Adjacent A d y x) :
    repair A d y' x i = x i := by
  have hfar' : x i < -(B : ℤ)-1 ∨ (B : ℤ)+1 < x i := by
    by_contra hn
    push Not at hn
    exact (not_le_of_gt hfar) (abs_le.mpr ⟨by omega,hn.2⟩)
  unfold Adjacent at ha
  unfold repair
  simp only [hi, ite_true]
  cases hs : A.sameAbove d with
  | true =>
    simp only [hs, ite_true] at ha ⊢
    have hf0 := (ha i hi).1
    have hf1 := abs_le.mp (hy i)
    have hf2 := abs_le.mp (hy' i)
    have hr : (B : ℤ)+1 < x i := by omega
    by_cases hj : i+1 < A.size d
    · have hm := (ha i hi).2 hj
      have hbd := abs_le.mp (hy (i+1))
      omega
    · rw [ite_eq_right hj, max_eq_right (by omega)]
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at ha ⊢
    have hmin : (if i < A.size (d-1) then min (x i) (y' i) else x i) = x i := by
      by_cases hj : i < A.size (d-1)
      · have hm := (ha i hj).1
        have hb := abs_le.mp (hy i)
        have hb' := abs_le.mp (hy' i)
        rw [ite_eq_left hj, min_eq_left (by omega)]
      · rw [ite_eq_right hj]
    rw [hmin]
    by_cases hz : i = 0
    · simp [hz]
    · have hj : i-1 < A.size (d-1) := by
        cases A with
        | increasing => simp [Layout.size] at hi ⊢; omega
        | alternating =>
          have hd : 0 < d := by simp [Layout.size, rowSize] at hi; omega
          simp only [Layout.sameAbove, decide_eq_false_iff_not] at hs
          simp only [Layout.size, rowSize] at hi ⊢
          omega
      have hb := (ha (i-1) hj).2
      have hn : i-1+1=i := by omega
      rw [hn] at hb
      have hl := abs_le.mp (hy (i-1))
      have hl' := abs_le.mp (hy' (i-1))
      rw [ite_eq_right hz, max_eq_right (by omega)]

private theorem propagated_padding {a : LegalState L A (d+1)}
    (c : Clock (d+1)) (he : Enabled L A a.val c.1 c.2.1 c.2.2)
    (l : ℕ) (hl : l < d+1) (j : ℕ) (hj : A.size l ≤ j) :
    propagated A a.val c.1.val c.2.1.val c.2.2 l j = 0 := by
  have hz : atCoord a.val l j = 0 := by
    by_cases hdj : j < d+1
    · simpa only [atCoord, dite_eq_left hl, dite_eq_left hdj] using
        a.prop.1 ⟨l,hl⟩ ⟨j,hdj⟩ hj
    · simp [atCoord, hdj]
  have hatt (hlc : l = c.1.val) : attempted a.val l c.2.1.val c.2.2 j = 0 := by
    have hb : c.2.1.val < A.size l := hlc.symm ▸ he.1
    have hne : j ≠ c.2.1.val := by omega
    unfold attempted
    rw [Function.update_of_ne hne, hz]
  cases l with
  | zero =>
    unfold propagated
    split_ifs with h
    · exact hatt h.symm
    · exact hz
  | succ l =>
    unfold propagated
    split_ifs with h₁ h₂
    · exact hz
    · exact hatt h₂
    · simp [repair, show ¬ j < A.size (l+1) by omega]

theorem atCoord_legalMove_enabled (a : LegalState L A (d+1))
    (c : Clock (d+1)) (he : Enabled L A a.val c.1 c.2.1 c.2.2) (l : ℕ) (hl : l < d+1) :
    atCoord (legalMove a c).val l = propagated A a.val c.1.val c.2.1.val c.2.2 l := by
  funext j
  by_cases hj : j < A.size l
  · have hj' : j < d+1 := hj.trans_le ((size_le_succ A l).trans (by omega))
    simp [atCoord, legalMove, clockMove, he, hl, hj, hj']
  · rw [propagated_padding c he l hl j (Nat.le_of_not_lt hj)]
    simp [atCoord, legalMove, clockMove, he, hl, hj]

theorem lowerClock_top_entry_far (B : ℕ) (a : LegalState L A (d+1))
    (c : Clock (d+1)) (hc : c.1.val < d) (hP : prefixBox B a)
    (hP' : prefixBox B (legalMove a c)) (j : Fin (d+1))
    (hfar : (B : ℤ)+1 < |a.val (Fin.last d) j|) :
    (legalMove a c).val (Fin.last d) j = a.val (Fin.last d) j := by
  classical
  by_cases he : Enabled L A a.val c.1 c.2.1 c.2.2
  · by_cases hj : j.val < A.size d
    · have hd : 0 < d := by omega
      rw [← atCoord_fin (legalMove a c).val (Fin.last d) j,
        ← atCoord_fin a.val (Fin.last d) j]
      change atCoord (legalMove a c).val d j.val = atCoord a.val d j.val
      rw [atCoord_legalMove_enabled a c he d (Nat.lt_succ_self d)]
      have hprop : propagated A a.val c.1.val c.2.1.val c.2.2 d =
          repair A d (propagated A a.val c.1.val c.2.1.val c.2.2 (d-1)) (atCoord a.val d) := by
        cases d with
        | zero => omega
        | succ d => simp [propagated, show ¬ d+1 < c.1.val by omega,
            show d+1 ≠ c.1.val by omega]
      rw [hprop, ← atCoord_legalMove_enabled a c he (d-1) (by omega)]
      exact repair_far_eq A d B j.val _ _ _ hj (abs_lowerCoord_le_of_prefixBox hP hd)
        (abs_lowerCoord_le_of_prefixBox hP' hd) (by have heq := atCoord_fin a.val (Fin.last d) j; rw [Fin.val_last] at heq; rwa [heq])
        (a.prop.2.2.2 d hd (Nat.lt_succ_self d))
    · have hm := (legalMove a c).prop.1 (Fin.last d) j (Nat.le_of_not_lt hj)
      have ha := a.prop.1 (Fin.last d) j (Nat.le_of_not_lt hj)
      exact hm.trans ha.symm
  · simp [legalMove, clockMove, he]

/-- A safe lower prefix and a safe top row give a safe complete array. -/
theorem boxSafe_of_prefixBox_top {B C : ℕ} (hBC : B ≤ C) {a : LegalState L A (d+1)}
    (hP : prefixBox B a) (hTop : ∀ i : Fin (d+1), i.val < A.size d →
      |a.val (Fin.last d) i| ≤ (C : ℤ)) : boxSafe C a := by
  intro l i
  by_cases hl : l.val < d
  · by_cases hi : i.val < d
    · exact (boxSafe_mono hBC hP) ⟨l.val,hl⟩ ⟨i.val,hi⟩
    · have hs := size_le_succ A l.val
      have hz := a.prop.1 l i (by omega)
      simp [hz]
  · have he : l = Fin.last d := Fin.ext (by have := l.isLt; simp; omega)
    subst l
    by_cases hi : i.val < A.size d
    · exact abs_le.mp (hTop i hi)
    · simp [a.prop.1 (Fin.last d) i (Nat.le_of_not_lt hi)]

end KM.GeneralGibbs
