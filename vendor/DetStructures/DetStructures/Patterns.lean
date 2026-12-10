module

public import DetStructures.Statements

                                                                           
                                                                     
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures

@[simp] theorem entry_fin {N : ℕ} (a : State N) (n i : Fin N) :
    entry a n.val i.val = a n i := by
  simp [entry, n.isLt, i.isLt]

theorem store_admissible {N : ℕ} (b : Pattern N) : Admissible (store b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i hni
    have hi : ¬ i.val < n.val + 1 := by omega
    simp [store, hi]
  · intro n i j hij hjn
    have hj : j.val < n.val + 1 := by omega
    have hi : i.val < n.val + 1 := by omega
    simp only [store, hi, hj, dite_true]
    exact b.ordered n (show (⟨i.val, hi⟩ : Fin (n.val + 1)) < ⟨j.val, hj⟩ from hij)
  · intro n i hn hi
    have hn' : n < N := by omega
    have hi' : i < N := by omega
    have hi1 : i + 1 < N := by omega
    have hil : i < n + 1 := by omega
    have hiu : i < n + 1 + 1 := by omega
    have hiu1 : i + 1 < n + 1 + 1 := by omega
    simpa only [Fin.castSucc_mk, Fin.succ_mk, Interlaces, entry, hn, hn', hi', hi1, dite_true,
      store, hil, hiu, hiu1] using b.interlacing ⟨n, hn'⟩ hn ⟨i, hil⟩

/-- Read the genuine triangular cells from an admissible square array. -/
def patternOfAdmissible {N : ℕ} (a : State N) (ha : Admissible a) : Pattern N where
  rows n i := a n ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt n.isLt)⟩
  ordered n := by
    intro i j hij
    apply ha.2.1 n _ _ hij
    exact Nat.le_of_lt_succ j.isLt
  interlacing n hn := by
    intro i
    simpa only [Fin.val_castSucc, Fin.val_succ, entry, hn, n.isLt,
      show i.val < N from lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt n.isLt),
      show i.val + 1 < N by omega, dite_true] using
      ha.2.2 n.val i.val hn (Nat.le_of_lt_succ i.isLt)

@[simp] theorem store_patternOfAdmissible {N : ℕ} (a : State N) (ha : Admissible a) :
    store (patternOfAdmissible a ha) = a := by
  funext n i
  by_cases hi : i.val < n.val + 1
  · simp [store, hi, patternOfAdmissible]
  · have hni : n < i := by omega
    simp [store, hi, ha.1 n i hni]

theorem store_injective {N : ℕ} : Function.Injective (@store N) := by
  intro b c hbc
  have hr : b.rows = c.rows := by
    funext n i
    have hiN : i.val < N := lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt n.isLt)
    have hij := congrFun (congrFun hbc n) ⟨i.val, hiN⟩
    simpa only [store, i.isLt, dite_true] using hij
  cases b
  cases c
  cases hr
  rfl

/-- Equation (1): no additional states arise from the square storage. -/
theorem storageCorrespondence : StorageCorrespondenceTarget := by
  intro N
  refine ⟨store_admissible, ?_⟩
  intro a ha
  refine ⟨patternOfAdmissible a ha, store_patternOfAdmissible a ha, ?_⟩
  intro b hb
  apply store_injective
  exact hb.trans (store_patternOfAdmissible a ha).symm

/-- The densely packed initial condition is admissible at every depth. -/
theorem packed_admissible (N : ℕ) : Admissible (packed N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i hni
    simp [packed, not_le_of_gt hni]
  · intro n i j hij hjn
    have hin : i ≤ n := le_trans (le_of_lt hij) hjn
    simp [packed, hin, hjn, hij]
  · intro n i hn hi
    have hn' : n < N := by omega
    have hi' : i < N := by omega
    have hi1 : i + 1 < N := by omega
    simp [entry, hn, hn', hi', hi1, packed, hi, show i ≤ n + 1 by omega]

/-- A touching particle on the next level is pushed by the same clock. -/
theorem pushes_succ {N : ℕ} (a : State N) {n i m j : ℕ}
    (hp : Pushes a n i m j)
    (ht : entry a (m + 1) (j + 1) = entry a m j + 1) :
    Pushes a n i (m + 1) (j + 1) := by
  rcases hp with ⟨hnm, hj, hc⟩
  refine ⟨by omega, by omega, ?_⟩
  intro l hl
  have hl' := Finset.mem_Ico.mp hl
  by_cases hlm : l < m
  · exact hc l (Finset.mem_Ico.mpr ⟨hl'.1, hlm⟩)
  · have hlm' : l = m := by omega
    subst l
    have hd : i + (m + 1 - n) = j + 1 := by omega
    simpa only [hd, ← hj] using ht

/-- Every noninitial pushed cell has a touching pushed predecessor. -/
theorem pushes_pred {N : ℕ} (a : State N) {n i m j : ℕ}
    (hp : Pushes a n i m j) (hnm : n < m) :
    Pushes a n i (m - 1) (j - 1) ∧
      entry a m j = entry a (m - 1) (j - 1) + 1 := by
  rcases hp with ⟨hnm', hj, hc⟩
  have hprev : n ≤ m - 1 := by omega
  have hj' : j - 1 = i + (m - 1 - n) := by omega
  refine ⟨⟨hprev, hj', ?_⟩, ?_⟩
  · intro l hl
    apply hc l
    have hl' := Finset.mem_Ico.mp hl
    exact Finset.mem_Ico.mpr ⟨hl'.1, by omega⟩
  · have hh := hc (m - 1) (Finset.mem_Ico.mpr ⟨hprev, by omega⟩)
    have hm : m - 1 + 1 = m := by omega
    simpa only [hm, ← hj, ← hj'] using hh

/-- The stored jump has the literal increment-or-hold action on every valid cell. -/
theorem entry_jump_of_active {N : ℕ} (a : State N) (n i : Fin N)
    (hactive : i ≤ n ∧ ¬ Blocked a n i) {m j : ℕ} (hm : m < N) (hj : j < N) :
    entry (jump a n i) m j =
      if Pushes a n i m j then entry a m j + 1 else entry a m j := by
  simp [entry, hm, hj, jump, hactive]

/-- The clock rule in Definition 1.2 preserves the source interlacing space. -/
theorem jump_admissible {N : ℕ} (a : State N) (ha : Admissible a) (n i : Fin N) :
    Admissible (jump a n i) := by
  by_cases hactive : i ≤ n ∧ ¬ Blocked a n i
  · let b := jump a n i
    have he {m j : ℕ} (hm : m < N) (hj : j < N) :
        entry b m j = if Pushes a n i m j then entry a m j + 1 else entry a m j :=
      entry_jump_of_active a n i hactive hm hj
    have htri : ∀ m : ℕ, m < N →
        (∀ j k : ℕ, j < k → k ≤ m → entry b m j < entry b m k) ∧
        (∀ j : ℕ, j < m → entry b m j ≤ entry b (m - 1) j ∧
          entry b (m - 1) j < entry b m (j + 1)) := by
      intro m
      induction m with
      | zero => intro _; constructor <;> intros <;> omega
      | succ m ih =>
        intro hm
        have hm' : m < N := by omega
        have ih' := ih hm'
        have hinter : ∀ j : ℕ, j ≤ m →
            entry b (m + 1) j ≤ entry b m j ∧
              entry b m j < entry b (m + 1) (j + 1) := by
          intro j hj
          have hjN : j < N := by omega
          have hj1N : j + 1 < N := by omega
          have horig := ha.2.2 m j hm hj
          constructor
          · by_cases hp : Pushes a n i (m + 1) j
            · rw [he hm hjN, ite_eq_left hp]
              by_cases hn : n.val = m + 1
              · have hji : j = i.val := by
                  have hh := hp.2.1
                  omega
                have hne : entry a m j ≠ entry a (m + 1) j := by
                  intro hbad
                  apply hactive.2
                  refine ⟨by omega, by omega, ?_⟩
                  simpa only [hn, ← hji, Nat.add_sub_cancel] using hbad
                rw [he hm' hjN]
                split_ifs <;> omega
              · have hnm : n.val < m + 1 := by
                  have hh := hp.1
                  omega
                have hpred := pushes_pred a hp hnm
                have hpos : 0 < j := by
                  have hh := hp.2.1
                  omega
                have hprevP : Pushes a n i m (j - 1) := by
                  simpa only [Nat.add_sub_cancel] using hpred.1
                have hprevE : entry a (m + 1) j = entry a m (j - 1) + 1 := by
                  simpa only [Nat.add_sub_cancel] using hpred.2
                have hprevJ : entry b m (j - 1) = entry a m (j - 1) + 1 := by
                  rw [he hm' (by omega), ite_eq_left hprevP]
                have hh := ih'.1 (j - 1) j (by omega) hj
                omega
            · rw [he hm hjN, ite_eq_right hp, he hm' hjN]
              split_ifs <;> omega
          · rw [he hm' hjN, he hm hj1N]
            by_cases hp : Pushes a n i m j
            · rw [ite_eq_left hp]
              by_cases hq : Pushes a n i (m + 1) (j + 1)
              · rw [ite_eq_left hq]
                omega
              · rw [ite_eq_right hq]
                have hnot : entry a (m + 1) (j + 1) ≠ entry a m j + 1 := by
                  intro hbad
                  exact hq (pushes_succ a hp hbad)
                omega
            · rw [ite_eq_right hp]
              split_ifs <;> omega
        refine ⟨?_, ?_⟩
        · intro j k hjk hkm
          have hjm : j ≤ m := by omega
          have hk0 : 0 < k := by omega
          have hkm' : k - 1 ≤ m := by omega
          have hlower : entry b m j ≤ entry b m (k - 1) := by
            by_cases hjk' : j = k - 1
            · rw [hjk']
            · exact (ih'.1 j (k - 1) (by omega) hkm').le
          have hleft := (hinter j hjm).1
          have hright := (hinter (k - 1) hkm').2
          have hk : k - 1 + 1 = k := by omega
          rw [hk] at hright
          exact (hleft.trans hlower).trans_lt hright
        · intro j hj
          simpa only [Nat.add_sub_cancel] using hinter j (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro m j hmj
      have hp : ¬ Pushes a n i m j := by
        intro hp
        have hh := hp.2.1
        have hh' := hp.1
        have hi : i.val ≤ n.val := hactive.1
        have hlt : m.val < j.val := hmj
        omega
      simpa [jump, hactive, hp] using ha.1 m j hmj
    · intro m j k hjk hkm
      simpa only [entry_fin] using (htri m.val m.isLt).1 j.val k.val hjk hkm
    · intro m j hm hj
      have hh := (htri (m + 1) hm).2 j (by omega)
      simpa only [Nat.add_sub_cancel] using hh
  · simpa [jump, hactive] using ha

end DetStructures
