module

public import InhomogeneousModels.Dynamics
public import InhomogeneousModels.ScalarToeplitz
public import DetStructures.Patterns

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

                                                                           
                                       
def Rates.toDetEnvironment (a : Rates) : DetStructures.Environment where
  rate := a.atSite
  lower := a.lower
  upper := a.upper
  lower_pos := a.lowerPositive
  lower_le := a.lower_le
  le_upper := a.le_upper

/-- Embed literal triangular storage into the square storage for the
checked continuous construction. Cells outside the triangle are zero. -/
def toDetState {N : ℕ} (x : RawArray N) : DetStructures.State N :=
  fun n i => if h : i.val < n.val + 1 then x n ⟨i.val, h⟩ else 0

def fromDetState {N : ℕ} (x : DetStructures.State N) : RawArray N :=
  fun n i => x n ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt n.isLt)⟩

@[simp] theorem fromDetState_toDetState {N : ℕ} (x : RawArray N) :
    fromDetState (toDetState x) = x := by
  funext n i
  simp [fromDetState, toDetState, i.isLt]

theorem toDetState_injective {N : ℕ} : Function.Injective (@toDetState N) :=
  Function.LeftInverse.injective fromDetState_toDetState

theorem toDetState_fromDetState {N : ℕ} {x : DetStructures.State N}
    (hx : DetStructures.Admissible x) :
    toDetState (fromDetState x) = x := by
  funext n i
  by_cases hi : i.val < n.val + 1
  · simp [toDetState, fromDetState, hi]
  · have hni : n < i := by change n.val < i.val; omega
    simp [toDetState, hi, hx.1 n i hni]

theorem toDetState_entry {N : ℕ} (x : RawArray N) {n i : ℕ}
    (hn : n < N) (hi : i < n + 1) :
    DetStructures.entry (toDetState x) n i = x ⟨n, hn⟩ ⟨i, hi⟩ := by
  have hiN : i < N := by omega
  simp [DetStructures.entry, toDetState, hn, hi, hiN]

theorem toDetState_admissible {N : ℕ} {x : RawArray N} (hx : Legal x) :
    DetStructures.Admissible (toDetState x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i hni
    have h : ¬ i.val < n.val + 1 := by change n.val < i.val at hni; omega
    simp [toDetState, h]
  · intro n i j hij hj
    have hi : i.val < n.val + 1 := by change i.val < j.val at hij; change j.val ≤ n.val at hj; omega
    have hj' : j.val < n.val + 1 := Nat.lt_succ_of_le hj
    simp only [toDetState, hi, hj', ↓reduceDIte]
    exact hx.1 n hij
  · intro n i hn hi
    have hn' : n < N := by omega
    have hi' : i < n + 1 := by omega
    have hi'' : i < n + 1 + 1 := by omega
    have his : i + 1 < n + 1 + 1 := by omega
    rw [toDetState_entry x hn hi'', toDetState_entry x hn' hi', toDetState_entry x hn his]
    exact hx.2 n hn ⟨i, hi'⟩

theorem fromDetState_legal {N : ℕ} {x : DetStructures.State N} (hx : DetStructures.Admissible x) :
    Legal (fromDetState x) := by
  refine ⟨?_, ?_⟩
  · intro n i j hij
    exact hx.2.1 n _ _ hij (Nat.le_of_lt_succ j.isLt)
  · intro n hn i
    have h := hx.2.2 n i.val hn (Nat.le_of_lt_succ i.isLt)
    have hn' : n < N := by omega
    have hi : i.val < n + 1 := i.isLt
    have hi' : i.val < N := hi.trans hn
    have his : i.val + 1 < N := by omega
    simpa only [DetStructures.entry, hn, hn', hi', his, ↓reduceDIte, fromDetState,
      Fin.val_castSucc, Fin.val_succ] using h

/-- The square and triangular legal state spaces agree exactly. -/
def detStateEquiv (N : ℕ) : Array N ≃ {x : DetStructures.State N // DetStructures.Admissible x} where
  toFun x := ⟨toDetState x.val, toDetState_admissible x.property⟩
  invFun x := ⟨fromDetState x.val, fromDetState_legal x.property⟩
  left_inv x := Subtype.ext (fromDetState_toDetState x.val)
  right_inv x := Subtype.ext (toDetState_fromDetState x.property)

@[simp] theorem toDetState_packed (N : ℕ) :
    toDetState (packed N).val = DetStructures.packed N := by
  funext n i
  have h : i.val < n.val + 1 ↔ i ≤ n := Nat.lt_succ_iff
  simp [toDetState, packed, packedRaw, DetStructures.packed, h]

theorem toDetState_top {N : ℕ} (x : Array (N + 1)) :
    DetStructures.top (toDetState x.val) = (topRow x).val := by
  funext i
  exact toDetState_entry x.val (Nat.lt_succ_self N) i.isLt

def detClockIndex {N : ℕ} (q : Slot N) : Fin N :=
  ⟨q.2.val, q.2.isLt.trans_le (Nat.succ_le_of_lt q.1.isLt)⟩

private theorem blocked_toDetState_iff {N : ℕ} (x : RawArray N) (q : Slot N) :
    DetStructures.Blocked (toDetState x) q.1 q.2 =
      (lowerRight x q = some (x q.1 q.2)) := by
  apply propext
  by_cases h : q.2.val < q.1.val
  · have hq : 0 < q.1.val := Nat.zero_lt_of_lt h
    have hn : q.1.val - 1 < N := by have := q.1.isLt; omega
    have hi : q.2.val < q.1.val - 1 + 1 := by omega
    simp only [lowerRight, h, ↓reduceDIte, Option.some.injEq, DetStructures.Blocked, hq,
      true_and, toDetState_entry x hn hi, toDetState_entry x q.1.isLt q.2.isLt]
  · simp [lowerRight, h, DetStructures.Blocked]

private theorem pushes_toDetState_iff {N : ℕ} (x : RawArray N) (q r : Slot N) :
    DetStructures.Pushes (toDetState x) q.1 q.2 r.1 r.2 ↔ pushedBy x q r := by
  let n := q.1.val
  let i := q.2.val
  let m := r.1.val
  have hin : i < n + 1 := q.2.isLt
  have hmN : m < N := r.1.isLt
  change (n ≤ m ∧ r.2.val = i + (m - n) ∧ _) ↔ (n ≤ m ∧ r.2.val = i + (m - n) ∧ _)
  constructor
  · rintro ⟨hnm, hj, hs⟩
    refine ⟨hnm, hj, ?_⟩
    have hc (l : ℕ) (hnl : n ≤ l) (hlm : l ≤ m) :
        DetStructures.entry (toDetState x) l (i + (l - n)) = x q.1 q.2 + (l - n) := by
      induction l with
      | zero =>
        have hn0 : n = 0 := by omega
        have hnN : n < N := q.1.isLt
        simpa only [hn0, Nat.sub_self, add_zero] using toDetState_entry x hnN hin
      | succ l ih =>
        by_cases hbase : n = l + 1
        · have hnN : n < N := q.1.isLt
          simpa only [← hbase, Nat.sub_self, add_zero] using toDetState_entry x hnN hin
        · have hn' : n ≤ l := by omega
          have hl' : l ≤ m := by omega
          rw [hs l (Finset.mem_Ico.mpr ⟨hn', by omega⟩), ih hn' hl']
          omega
    intro s hns hsm hsi
    have hsentry := hc s.1.val hns hsm
    rw [← hsi, toDetState_entry x s.1.isLt s.2.isLt] at hsentry
    exact hsentry
  · rintro ⟨hnm, hj, hs⟩
    refine ⟨hnm, hj, ?_⟩
    intro l hl
    obtain ⟨hnl, hlm⟩ := Finset.mem_Ico.mp hl
    have hlN : l < N := hlm.trans hmN
    have hlsN : l + 1 < N := (Nat.succ_le_of_lt hlm).trans_lt hmN
    have hil : i + (l - n) < l + 1 := by omega
    have hils : i + (l + 1 - n) < (l + 1) + 1 := by omega
    let r₀ : Slot N := ⟨⟨l, hlN⟩, ⟨i + (l - n), hil⟩⟩
    let r₁ : Slot N := ⟨⟨l + 1, hlsN⟩, ⟨i + (l + 1 - n), hils⟩⟩
    have h₀ := hs r₀ hnl hlm.le rfl
    have h₁ := hs r₁ (hnl.trans (Nat.le_succ l)) (Nat.succ_le_of_lt hlm) rfl
    rw [toDetState_entry x hlsN hils, toDetState_entry x hlN hil]
    change x r₁.1 r₁.2 = x r₀.1 r₀.2 + 1
    rw [h₀, h₁]
    change x q.1 q.2 + (l + 1 - n) = x q.1 q.2 + (l - n) + 1
    omega

                                                                          
                                                                    
theorem toDetState_birthUpdate {N : ℕ} (x : RawArray N) (q : Slot N) :
    toDetState (birthUpdate x q) = DetStructures.jump (toDetState x) q.1 (detClockIndex q) := by
  funext n i
  have hq : detClockIndex q ≤ q.1 := Nat.le_of_lt_succ q.2.isLt
  rw [DetStructures.jump, show DetStructures.Blocked (toDetState x) q.1 (detClockIndex q) =
    (lowerRight x q = some (x q.1 q.2)) from blocked_toDetState_iff x q]
  by_cases hi : i.val < n.val + 1
  · let r : Slot N := ⟨n, ⟨i.val, hi⟩⟩
    have hequiv : DetStructures.Pushes (toDetState x) q.1 (detClockIndex q) n i ↔ pushedBy x q r :=
      pushes_toDetState_iff x q r
    by_cases hb : lowerRight x q = some (x q.1 q.2)
    · simp [toDetState, birthUpdate, hb, hi]
    · simp only [toDetState, birthUpdate, hi, ↓reduceDIte, hb, not_false_eq_true, hq, and_self,
        ite_true, ite_false, hequiv, r]
  · have hn : ¬ DetStructures.Pushes (toDetState x) q.1 (detClockIndex q) n i := by
      rintro ⟨hn, hj, -⟩
      change q.1.val ≤ n.val at hn
      change i.val = q.2.val + (n.val - q.1.val) at hj
      have := q.2.isLt
      omega
    have hi' : ¬ i ≤ n := fun h => hi (Nat.lt_succ_of_le h)
    by_cases hb : lowerRight x q = some (x q.1 q.2) <;>
      simp [toDetState, hi', hb, hq, hn]

theorem birthUpdate_legal {N : ℕ} (x : Array N) (q : Slot N) :
    Legal (birthUpdate x.val q) := by
  have h := DetStructures.jump_admissible (toDetState x.val) (toDetState_admissible x.property)
    q.1 (detClockIndex q)
  rw [← toDetState_birthUpdate] at h
  simpa only [fromDetState_toDetState] using fromDetState_legal h

end InhomogeneousModels
