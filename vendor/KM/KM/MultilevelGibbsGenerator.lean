module

public import KM.AlternatingProjectivity
public import KM.GibbsState
public import KM.DoobPaths

                                                                           
                                                                                
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.MultilevelGibbsGenerator
open BoundedAlternating GibbsState

                                                                      
                                                                      
theorem repairRow_self {l : ℕ} (hl : 0 < l) (lower upper : ℕ → ℕ)
    (ha : Adjacent l lower upper) (hz : ∀ i, rowSize l ≤ i → upper i = 0) :
    repairRow l lower upper = upper := by
  funext i
  by_cases hi : i < rowSize l
  · simp only [repairRow, hi, ite_true]
    unfold Adjacent at ha
    by_cases hp : l % 2 = 1
    · simp only [hp, ite_true] at ha ⊢
      have hb := ha i hi
      by_cases hn : i + 1 < rowSize l
      · rw [ite_eq_left hn, min_eq_left (by have := hb.2 hn; omega), max_eq_right hb.1]
      · rw [ite_eq_right hn, max_eq_right hb.1]
    · simp only [hp, ite_false] at ha ⊢
      have hle : (if i = 0 then 0 else lower (i - 1) + 1) ≤ upper i := by
        by_cases he : i = 0
        · simp [he]
        · have hr : i - 1 < rowSize (l - 1) := by unfold rowSize at *; omega
          have hb := (ha (i - 1) hr).2
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at hb
          simp only [he, ite_false]
          omega
      by_cases hn : i < rowSize (l - 1)
      · rw [ite_eq_left hn, min_eq_left (ha i hn).1, max_eq_right hle]
      · rw [ite_eq_right hn, max_eq_right hle]
  · simp [repairRow, hi, hz i (by omega)]

                                                                        
                                                                          
                                                          
theorem clockMove_repair_above {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (dir : Direction) {l : ℕ}
    (hs : source.val < l) (hl : l < d) :
    entry (clockMove a source index dir) l =
      repairRow l (entry (clockMove a source index dir) (l - 1)) (entry a l) := by
  have hlpos : 0 < l := by omega
  by_cases he : Enabled a source.val index.val dir
  · rw [entry_clockMove a ha source index dir he hl,
      entry_clockMove a ha source index dir he (show l - 1 < d by omega)]
    cases l with
    | zero => omega
    | succ l =>
      simp [propagatedRows, show ¬ l + 1 < source.val by omega,
        show l + 1 ≠ source.val by omega]
  · simp only [clockMove, he, ite_false]
    exact (repairRow_self hlpos _ _ (ha.2.2 l hlpos hl)
      (fun i hi => entry_zero_of_dummy a ha hl hi)).symm

/-- The appended row after repair by the actual new prefix top row. -/
def repairTop {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ) : Fin (rowSize d) → ℕ :=
  fun i => repairRow d (entry a (d - 1)) (paddedRow x) i.val

theorem repairTop_self {d : ℕ} (hd : 0 < d) (a : State d)
    (x : Fin (rowSize d) → ℕ) (ha : Admissible (stack a x)) : repairTop a x = x := by
  have hadj := (stack_admissible_iff a x).mp ha |>.2.2 hd
  have he := repairRow_self hd (entry a (d - 1)) (paddedRow x) hadj
    (fun i hi => by simp [paddedRow, not_lt.mpr hi])
  funext i
  exact (congrFun he i.val).trans (paddedRow_apply x i)

private theorem restrict_eq_dropTop {d : ℕ} (a : State (d + 1)) :
    AlternatingProjectivity.restrictState (Nat.le_succ d) a = dropTop a := rfl

private theorem restrict_stack {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ) :
    AlternatingProjectivity.restrictState (Nat.le_succ d) (stack a x) = a := by
  rw [restrict_eq_dropTop, dropTop_stack]

/-- Every old clock evolves the old prefix exactly, before repairing the
new top row. There is no change to the alternating source clocks. -/
theorem dropTop_clockMove_stack {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (ha : Admissible (stack a x)) (source index : Fin d) (dir : Direction) :
    dropTop (clockMove (stack a x) source.castSucc index.castSucc dir) =
      clockMove a source index dir := by
  have h := AlternatingProjectivity.clockMove_restrict (Nat.le_succ d) (stack a x)
    ha source index dir
  simpa only [restrict_eq_dropTop, dropTop_stack,
    show Fin.castLE (Nat.le_succ d) source = source.castSucc from Fin.ext rfl,
    show Fin.castLE (Nat.le_succ d) index = index.castSucc from Fin.ext rfl] using h

/-- Actual top row after an old clock, including a blocked old clock. -/
theorem topRow_clockMove_stack_lower {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (ha : Admissible (stack a x)) (source index : Fin d) (dir : Direction) :
    topRow (clockMove (stack a x) source.castSucc index.castSucc dir) =
      repairTop (clockMove a source index dir) x := by
  have hd : 0 < d := by have := source.isLt; omega
  have hpre := dropTop_clockMove_stack a x ha source index dir
  have hnew := clockMove_admissible (stack a x) ha source.castSucc index.castSucc dir
  have hentry := AlternatingProjectivity.entry_restrict (Nat.le_succ d)
    (clockMove (stack a x) source.castSucc index.castSucc dir) hnew
      (show d - 1 < d by omega)
  rw [restrict_eq_dropTop, hpre] at hentry
  funext i
  unfold topRow repairTop
  rw [clockMove_repair_above (stack a x) ha source.castSucc index.castSucc dir
    (show source.castSucc.val < d from source.isLt) (Nat.lt_succ_self d),
    ← hentry, entry_stack_top_fun]

                                                                          
theorem clockMove_stack_lower {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (ha : Admissible (stack a x)) (source index : Fin d) (dir : Direction) :
    clockMove (stack a x) source.castSucc index.castSucc dir =
      stack (clockMove a source index dir) (repairTop (clockMove a source index dir) x) := by
  have hnew := clockMove_admissible (stack a x) ha source.castSucc index.castSucc dir
  rw [← stack_dropTop_topRow _ hnew, dropTop_clockMove_stack a x ha,
    topRow_clockMove_stack_lower a x ha]

/-- The actual update of the new top row by its own clock, with the lower
blocking inequalities and the reflecting array wall tested by `Enabled`. -/
def upperMove {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (index : Fin (d + 1)) (dir : Direction) : Fin (rowSize d) → ℕ :=
  if Enabled (stack a x) d index.val dir then
    fun i => attemptedRow (stack a x) d index.val dir i.val else x

theorem clockMove_stack_upper {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (ha : Admissible (stack a x)) (index : Fin (d + 1)) (dir : Direction) :
    clockMove (stack a x) (Fin.last d) index dir = stack a (upperMove a x index dir) := by
  have hp := AlternatingProjectivity.clockMove_restrict_above (Nat.le_succ d)
    (stack a x) ha (Fin.last d) index dir (by simp)
  simp only [restrict_eq_dropTop, dropTop_stack] at hp
  have ht : topRow (clockMove (stack a x) (Fin.last d) index dir) = upperMove a x index dir := by
    by_cases he : Enabled (stack a x) d index.val dir
    · funext i
      unfold topRow
      rw [entry_clockMove (stack a x) ha (Fin.last d) index dir he (Nat.lt_succ_self d)]
      simp only [upperMove, he, ite_true, Fin.val_last]
      cases d with
      | zero => simp [propagatedRows]
      | succ d => simp [propagatedRows]
    · simp only [upperMove, he, ite_false, clockMove, Fin.val_last]
      funext i
      exact (entry_stack_top a x i.val).trans (paddedRow_apply x i)
  have hnew := clockMove_admissible (stack a x) ha (Fin.last d) index dir
  rw [← stack_dropTop_topRow _ hnew, hp, ht]

theorem delta_stack {d : ℕ} (a b : State d) (x z : Fin (rowSize d) → ℕ) :
    DetStructures.delta (stack a x) (stack b z) =
      DetStructures.delta a b * DetStructures.delta x z := by
  have he : stack a x = stack b z ↔ a = b ∧ x = z := by
    constructor
    · intro h
      exact Prod.mk.inj ((stack_injective d) h)
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [DetStructures.delta, he]
  split_ifs <;> simp_all

theorem lower_clock_delta {d : ℕ} (a b : State d) (x z : Fin (rowSize d) → ℕ)
    (ha : Admissible (stack a x)) (source index : Fin d) (dir : Direction) :
    DetStructures.delta (clockMove (stack a x) source.castSucc index.castSucc dir) (stack b z) -
      DetStructures.delta (stack a x) (stack b z) =
      (DetStructures.delta (clockMove a source index dir) b - DetStructures.delta a b) *
        DetStructures.delta (repairTop b x) z := by
  rw [clockMove_stack_lower a x ha, delta_stack, delta_stack]
  have hin : DetStructures.delta (clockMove a source index dir) b *
      DetStructures.delta (repairTop (clockMove a source index dir) x) z =
      DetStructures.delta (clockMove a source index dir) b *
        DetStructures.delta (repairTop b x) z := by
    by_cases he : clockMove a source index dir = b
    · rw [he]
    · simp [DetStructures.delta, he]
  have hout : DetStructures.delta a b * DetStructures.delta x z =
      DetStructures.delta a b * DetStructures.delta (repairTop b x) z := by
    by_cases he : a = b
    · subst b
      rw [repairTop_self (by have := source.isLt; omega) a x ha]
    · simp [DetStructures.delta, he]
  rw [hin, hout, sub_mul]

/-- Every padded source-index clock has literal rate zero. -/
theorem clockRate_stack_padding (R : Rates) {d : ℕ} (a : State d)
    (x : Fin (rowSize d) → ℕ) (source : Fin d) (dir : Direction) :
    clockRate R (stack a x) (source.castSucc, Fin.last d, dir) = 0 := by
  have hn : ¬ d < rowSize source.val := not_lt.mpr (rowSize_le_depth source.isLt)
  simp [clockRate, hn]

theorem clockRate_stack_lower (R : Rates) {d : ℕ} (a : State d)
    (x : Fin (rowSize d) → ℕ) (source index : Fin d) (dir : Direction) :
    clockRate R (stack a x) (source.castSucc, index.castSucc, dir) =
      clockRate R a (source, index, dir) := by
  simp [clockRate, stack, source.isLt, index.isLt]

/-- Actual rates for the appended row. The reflecting-array left clock is
still tested by `upperMove`; a dual row's strictly positive wall rate is thus
blocked in the array rather than killed. -/
def upperRate (R : Rates) {d : ℕ} (x : Fin (rowSize d) → ℕ)
    (index : Fin (d + 1)) (dir : Direction) : ℝ :=
  if hi : index.val < rowSize d then
    let S := activeRates R (Level.ofHeight d).isDual
    match dir with
    | .right => S.birth (x ⟨index.val, hi⟩)
    | .left => S.death (x ⟨index.val, hi⟩)
  else 0

theorem clockRate_stack_upper (R : Rates) {d : ℕ} (a : State d)
    (x : Fin (rowSize d) → ℕ) (index : Fin (d + 1)) (dir : Direction) :
    clockRate R (stack a x) (Fin.last d, index, dir) = upperRate R x index dir := by
  simp only [clockRate, Fin.val_last, upperRate]
  by_cases hi : index.val < rowSize d
  · cases dir <;> simp [hi, stack, paddedRow]
  · simp [hi]

                                                                       
                                                                            
                                                                              
theorem arrayGenerator_stack (E : BoundedPaths.Environment) {d : ℕ}
    (a b : State d) (x z : Fin (rowSize d) → ℕ) (ha : Admissible (stack a x)) :
    arrayGenerator E.rates (d + 1) (stack a x) (stack b z) =
      arrayGenerator E.rates d a b * DetStructures.delta (repairTop b x) z +
      DetStructures.delta a b *
        ∑ j : Fin (d + 1), ∑ dir : Direction, upperRate E.rates x j dir *
          (DetStructures.delta (upperMove a x j dir) z - DetStructures.delta x z) := by
  have hap := stack_prefix_admissible a x ha
  rw [← BoundedAlternating.clockGenerator_eq_arrayGenerator E,
    ← BoundedAlternating.clockGenerator_eq_arrayGenerator E]
  simp only [BoundedAlternating.clockGenerator, ha, hap, ite_true]
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlower :
      (∑ r : Fin d, ∑ c : Fin (d + 1) × Direction,
        clockRate E.rates (stack a x) (r.castSucc, c.1, c.2) *
          (DetStructures.delta (clockMove (stack a x) r.castSucc c.1 c.2) (stack b z) -
            DetStructures.delta (stack a x) (stack b z))) =
      (∑ c : Clock d, clockRate E.rates a c *
        (DetStructures.delta (clockMove a c.1 c.2.1 c.2.2) b - DetStructures.delta a b)) *
          DetStructures.delta (repairTop b x) z := by
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp only [clockRate_stack_padding, zero_mul, Finset.sum_const_zero, add_zero,
      clockRate_stack_lower, lower_clock_delta a b x z ha]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro dir hdir
    ring
  rw [hlower]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro dir hdir
  rw [clockRate_stack_upper, clockMove_stack_upper a x ha, delta_stack, delta_stack]
  ring

private theorem update_right_ge (lower : ℕ → ℕ) (j i : ℕ) :
    lower i ≤ Function.update lower j (lower j + 1) i := by
  by_cases hi : i = j
  · subst i
    simp
  · simp [Function.update_of_ne hi]

/-- Exact right-push rule across a Same edge: only the directly aligned
upper coordinate can be pushed, and exactly at equality. -/
theorem repairRow_right_same {l : ℕ} (_hl : 0 < l) (hp : l % 2 = 1)
    (lower upper : ℕ → ℕ) (ha : Adjacent l lower upper)
    (hz : ∀ i, rowSize l ≤ i → upper i = 0) (j : ℕ) (hj : j < rowSize l) (i : ℕ) :
    repairRow l (Function.update lower j (lower j + 1)) upper i =
      if i = j ∧ lower j = upper j then upper i + 1 else upper i := by
  have h := ha
  simp only [Adjacent, hp, ite_true] at h
  by_cases hi : i < rowSize l
  · have hb := h i hi
    have hmin : (if i + 1 < rowSize l then
        min (upper i) (Function.update lower j (lower j + 1) (i + 1) - 1) else upper i) =
        upper i := by
      by_cases hn : i + 1 < rowSize l
      · simp only [hn, ite_true]
        apply min_eq_left
        have ho := hb.2 hn
        have hu := update_right_ge lower j (i + 1)
        omega
      · simp [hn]
    simp only [repairRow, hi, hp, ite_true, hmin]
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self, true_and]
      by_cases he : lower j = upper j
      · simp [he]
      · simp only [he, ite_false]
        apply max_eq_right
        omega
    · simp only [Function.update_of_ne hij, hij, false_and, ite_false]
      exact max_eq_right hb.1
  · have hij : i ≠ j := by omega
    simp [repairRow, hi, hij, hz i (by omega)]

/-- Exact right-push rule across an Up edge: the next upper coordinate is
pushed exactly when it lies immediately to the right of the lower particle. -/
theorem repairRow_right_up {l : ℕ} (hl : 0 < l) (hp : l % 2 ≠ 1)
    (lower upper : ℕ → ℕ) (ha : Adjacent l lower upper)
    (hz : ∀ i, rowSize l ≤ i → upper i = 0) (j : ℕ)
    (hj : j < rowSize (l - 1)) (i : ℕ) :
    repairRow l (Function.update lower j (lower j + 1)) upper i =
      if i = j + 1 ∧ upper i = lower j + 1 then upper i + 1 else upper i := by
  have h := ha
  simp only [Adjacent, hp, ite_false] at h
  by_cases hi : i < rowSize l
  · have hmin : (if i < rowSize (l - 1) then
        min (upper i) (Function.update lower j (lower j + 1) i) else upper i) = upper i := by
      by_cases hn : i < rowSize (l - 1)
      · simp only [hn, ite_true]
        exact min_eq_left ((h i hn).1.trans (update_right_ge lower j i))
      · simp [hn]
    simp only [repairRow, hi, hp, ite_true, ite_false, hmin]
    by_cases he : i = 0
    · subst i
      simp
    · have hr : i - 1 < rowSize (l - 1) := by unfold rowSize at *; omega
      have hb := (h (i - 1) hr).2
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at hb
      simp only [he, ite_false]
      by_cases hij : i = j + 1
      · subst i
        have hb' := (h j hj).2
        simp only [Nat.add_sub_cancel, Function.update_self, true_and]
        by_cases heq' : upper (j + 1) = lower j + 1
        · simp [heq']
        · simp only [heq', ite_false]
          apply max_eq_right
          omega
      · have hj' : i - 1 ≠ j := by omega
        simp only [Function.update_of_ne hj', hij, false_and, ite_false]
        apply max_eq_right
        omega
  · have hij : i ≠ j + 1 := by unfold rowSize at *; omega
    simp [repairRow, hi, hij, hz i (by omega)]

private theorem update_left_le (lower : ℕ → ℕ) (j i : ℕ) :
    Function.update lower j (lower j - 1) i ≤ lower i := by
  by_cases hi : i = j
  · subst i
    simp
  · simp [Function.update_of_ne hi]

/-- Exact left-push rule across a Same edge. Strictness of the actually
moved lower row excludes a collision; the wall uses natural subtraction. -/
theorem repairRow_left_same {l : ℕ} (_hl : 0 < l) (hp : l % 2 = 1)
    (lower upper : ℕ → ℕ) (ha : Adjacent l lower upper)
    (hz : ∀ i, rowSize l ≤ i → upper i = 0) (j : ℕ)
    (hj : j < rowSize (l - 1))
    (hnew : RowStrict (l - 1) (Function.update lower j (lower j - 1))) (i : ℕ) :
    repairRow l (Function.update lower j (lower j - 1)) upper i =
      if i + 1 = j ∧ upper i + 1 = lower j then upper i - 1 else upper i := by
  have h := ha
  simp only [Adjacent, hp, ite_true] at h
  have hj' : j < rowSize l := by unfold rowSize at *; omega
  by_cases hi : i < rowSize l
  · have hb := h i hi
    have hbound := (update_left_le lower j i).trans hb.1
    simp only [repairRow, hi, hp, ite_true]
    by_cases hn : i + 1 < rowSize l
    · simp only [hn, ite_true]
      by_cases hij : i + 1 = j
      · have hne : i ≠ j := by omega
        have hg := hnew i j (by omega) hj
        rw [Function.update_of_ne hne, Function.update_self] at hg
        simp only [hij, Function.update_self, Function.update_of_ne hne, true_and]
        have hbj := hb.2 hn
        rw [hij] at hbj
        by_cases he : upper i + 1 = lower j
        · simp only [he, ite_true]
          rw [min_eq_right (by omega), max_eq_right (by omega)]
          omega
        · simp only [he, ite_false]
          rw [min_eq_left (by omega), max_eq_right hb.1]
      · have hnext : i + 1 ≠ j := hij
        simp only [Function.update_of_ne hnext, hij, false_and, ite_false]
        rw [min_eq_left (by have := hb.2 hn; omega), max_eq_right hbound]
    · have hij : i + 1 ≠ j := by omega
      simp only [hn, ite_false, hij, false_and]
      exact max_eq_right hbound
  · have hij : i + 1 ≠ j := by omega
    simp [repairRow, hi, hij, hz i (by omega)]

/-- Exact left-push rule across an Up edge: an aligned upper particle is
pushed at equality, including the reflecting-array wall at coordinate zero. -/
theorem repairRow_left_up {l : ℕ} (hl : 0 < l) (hp : l % 2 ≠ 1)
    (lower upper : ℕ → ℕ) (ha : Adjacent l lower upper)
    (hz : ∀ i, rowSize l ≤ i → upper i = 0) (j : ℕ)
    (hj : j < rowSize (l - 1))
    (hnew : RowStrict (l - 1) (Function.update lower j (lower j - 1))) (i : ℕ) :
    repairRow l (Function.update lower j (lower j - 1)) upper i =
      if i = j ∧ upper i = lower j then upper i - 1 else upper i := by
  have h := ha
  simp only [Adjacent, hp, ite_false] at h
  have hbound (hi : i < rowSize l) :
      (if i = 0 then 0 else Function.update lower j (lower j - 1) (i - 1) + 1) ≤ upper i := by
    by_cases he : i = 0
    · simp [he]
    · have hr : i - 1 < rowSize (l - 1) := by unfold rowSize at *; omega
      have hb := (h (i - 1) hr).2
      have hu := update_left_le lower j (i - 1)
      simp only [he, ite_false]
      rw [show i - 1 + 1 = i by omega] at hb
      omega
  by_cases hi : i < rowSize l
  · simp only [repairRow, hi, hp, ite_true, ite_false]
    by_cases hij : i = j
    · subst i
      simp only [hj, ite_true, Function.update_self, true_and]
      by_cases he : upper j = lower j
      · simp only [he, ite_true]
        rw [min_eq_right (by omega)]
        apply max_eq_right
        by_cases hjzero : j = 0
        · simp [hjzero]
        · have hprev : j - 1 < rowSize (l - 1) := by omega
          have hg := hnew (j - 1) j (by omega) hj
          have hne : j - 1 ≠ j := by omega
          rw [Function.update_of_ne hne, Function.update_self] at hg
          simp only [hjzero, ite_false, Function.update_of_ne hne]
          omega
      · simp only [he, ite_false]
        rw [min_eq_left (by have := (h j hj).1; omega), max_eq_right (hbound hi)]
    · simp only [hij, false_and, ite_false]
      by_cases hn : i < rowSize (l - 1)
      · rw [ite_eq_left hn, Function.update_of_ne hij,
          min_eq_left (h i hn).1, max_eq_right (hbound hi)]
      · rw [ite_eq_right hn, max_eq_right (hbound hi)]
  · have hij : i ≠ j := by unfold rowSize at *; omega
    simp [repairRow, hi, hij, hz i (by omega)]

theorem propagatedRows_source {d : ℕ} (a : State d) (source index : ℕ) (dir : Direction) :
    propagatedRows a source index dir source = attemptedRow a source index dir := by
  cases source <;> simp [propagatedRows]

theorem entry_clockMove_source {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (dir : Direction) (he : Enabled a source.val index.val dir) :
    entry (clockMove a source index dir) source.val = attemptedRow a source.val index.val dir := by
  rw [entry_clockMove a ha source index dir he source.isLt, propagatedRows_source]

/-- First right-push across a Same edge of an actual enabled array clock. -/
theorem clockMove_first_right_same {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (he : Enabled a source.val index.val .right)
    (hl : source.val + 1 < d) (hp : (source.val + 1) % 2 = 1) (i : ℕ) :
    entry (clockMove a source index .right) (source.val + 1) i =
      if i = index.val ∧ entry a source.val index.val = entry a (source.val + 1) index.val
      then entry a (source.val + 1) i + 1 else entry a (source.val + 1) i := by
  rw [clockMove_repair_above a ha source index .right (by omega) hl,
    Nat.add_sub_cancel, entry_clockMove_source a ha source index .right he]
  apply repairRow_right_same (by omega) hp _ _
    (by simpa only [Nat.add_sub_cancel] using ha.2.2 (source.val + 1) (by omega) hl)
    (fun j hj => entry_zero_of_dummy a ha hl hj)
  have hj := he.2.1
  unfold rowSize at *
  omega

/-- First right-push across an Up edge of an actual enabled array clock. -/
theorem clockMove_first_right_up {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (he : Enabled a source.val index.val .right)
    (hl : source.val + 1 < d) (hp : (source.val + 1) % 2 ≠ 1) (i : ℕ) :
    entry (clockMove a source index .right) (source.val + 1) i =
      if i = index.val + 1 ∧ entry a (source.val + 1) i = entry a source.val index.val + 1
      then entry a (source.val + 1) i + 1 else entry a (source.val + 1) i := by
  rw [clockMove_repair_above a ha source index .right (by omega) hl,
    Nat.add_sub_cancel, entry_clockMove_source a ha source index .right he]
  apply repairRow_right_up (by omega) hp _ _
    (by simpa only [Nat.add_sub_cancel] using ha.2.2 (source.val + 1) (by omega) hl)
    (fun j hj => entry_zero_of_dummy a ha hl hj)
  simpa only [Nat.add_sub_cancel] using he.2.1

/-- First left-push across a Same edge of an actual enabled array clock.
The moved lower row's strictness is supplied by proved admissibility. -/
theorem clockMove_first_left_same {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (he : Enabled a source.val index.val .left)
    (hl : source.val + 1 < d) (hp : (source.val + 1) % 2 = 1) (i : ℕ) :
    entry (clockMove a source index .left) (source.val + 1) i =
      if i + 1 = index.val ∧ entry a (source.val + 1) i + 1 = entry a source.val index.val
      then entry a (source.val + 1) i - 1 else entry a (source.val + 1) i := by
  rw [clockMove_repair_above a ha source index .left (by omega) hl,
    Nat.add_sub_cancel, entry_clockMove_source a ha source index .left he]
  apply repairRow_left_same (by omega) hp _ _
    (by simpa only [Nat.add_sub_cancel] using ha.2.2 (source.val + 1) (by omega) hl)
    (fun j hj => entry_zero_of_dummy a ha hl hj)
  · simpa only [Nat.add_sub_cancel] using he.2.1
  · have hs := (clockMove_admissible a ha source index .left).2.1 source
    rw [entry_clockMove_source a ha source index .left he] at hs
    simpa only [Nat.add_sub_cancel, attemptedRow, movedPosition, RowStrict] using hs

/-- First left-push across an Up edge of an actual enabled array clock. -/
theorem clockMove_first_left_up {d : ℕ} (a : State d) (ha : Admissible a)
    (source index : Fin d) (he : Enabled a source.val index.val .left)
    (hl : source.val + 1 < d) (hp : (source.val + 1) % 2 ≠ 1) (i : ℕ) :
    entry (clockMove a source index .left) (source.val + 1) i =
      if i = index.val ∧ entry a (source.val + 1) i = entry a source.val index.val
      then entry a (source.val + 1) i - 1 else entry a (source.val + 1) i := by
  rw [clockMove_repair_above a ha source index .left (by omega) hl,
    Nat.add_sub_cancel, entry_clockMove_source a ha source index .left he]
  apply repairRow_left_up (by omega) hp _ _
    (by simpa only [Nat.add_sub_cancel] using ha.2.2 (source.val + 1) (by omega) hl)
    (fun j hj => entry_zero_of_dummy a ha hl hj)
  · simpa only [Nat.add_sub_cancel] using he.2.1
  · have hs := (clockMove_admissible a ha source index .left).2.1 source
    rw [entry_clockMove_source a ha source index .left he] at hs
    simpa only [Nat.add_sub_cancel, attemptedRow, movedPosition, RowStrict] using hs

/-- Repair acts coordinatewise in the old upper row. -/
theorem repairRow_congr_upper_at (l : ℕ) (lower upper other : ℕ → ℕ) (i : ℕ)
    (h : upper i = other i) : repairRow l lower upper i = repairRow l lower other i := by
  simp only [repairRow, h]

private theorem repairRow_neighbor_value {l : ℕ} (lower upper : ℕ → ℕ) (j : ℕ)
    (hj : j < rowSize l) (dir : Direction)
    (hfix : repairRow l lower (Function.update upper j (movedPosition dir (upper j))) j =
      movedPosition dir (upper j)) :
    repairRow l lower upper j = upper j ∨
      repairRow l lower upper j = movedPosition dir (upper j) := by
  simp only [repairRow, hj, ite_true, Function.update_self] at hfix ⊢
  cases dir <;> simp only [movedPosition, Nat.max_def, Nat.min_def] at hfix ⊢ <;>
    split_ifs at hfix ⊢ <;> omega

                                                                        
                                                                         
                                                                            
theorem repairRow_eq_legal_neighbor {l : ℕ} (hl : 0 < l) (lower upper : ℕ → ℕ)
    (hlower : RowStrict (l - 1) lower)
    (hz : ∀ i, rowSize l ≤ i → upper i = 0)
    (hbad : ¬ Adjacent l lower upper) (j : ℕ) (hj : j < rowSize l) (dir : Direction)
    (hlegal : Adjacent l lower (Function.update upper j (movedPosition dir (upper j)))) :
    repairRow l lower upper = Function.update upper j (movedPosition dir (upper j)) := by
  let other := Function.update upper j (movedPosition dir (upper j))
  have hzother : ∀ i, rowSize l ≤ i → other i = 0 := by
    intro i hi
    have hne : i ≠ j := by omega
    exact (Function.update_of_ne hne _ _).trans (hz i hi)
  have hfix := repairRow_self hl lower other hlegal hzother
  have hout (i : ℕ) (hi : i ≠ j) : repairRow l lower upper i = upper i := by
    have hc := repairRow_congr_upper_at l lower upper other i
      (Function.update_of_ne hi (movedPosition dir (upper j)) upper).symm
    rw [hc, congrFun hfix]
    exact Function.update_of_ne hi _ _
  have hfixj : repairRow l lower other j = movedPosition dir (upper j) :=
    (congrFun hfix j).trans (Function.update_self _ _ _)
  rcases repairRow_neighbor_value lower upper j hj dir hfixj with he | he
  · have hself : repairRow l lower upper = upper := by
      funext i
      by_cases hi : i = j
      · simpa only [hi] using he
      · exact hout i hi
    exact False.elim (hbad (hself ▸ repairRow_adjacent hl lower upper hlower))
  · funext i
    by_cases hi : i = j
    · subst i
      simpa only [Function.update_self] using he
    · rw [Function.update_of_ne hi]
      exact hout i hi

def activeIndex (d : ℕ) (j : Fin (rowSize d)) : Fin (d + 1) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (GibbsState.rowSize_le d)⟩

def rowMove {m : ℕ} (x : Fin m → ℕ) (j : Fin m) (dir : Direction) : Fin m → ℕ :=
  Function.update x j (movedPosition dir (x j))

def wallAllowed {m : ℕ} (x : Fin m → ℕ) (j : Fin m) (dir : Direction) : Prop :=
  dir = .left → 0 < x j

theorem paddedRow_move {m : ℕ} (x : Fin m → ℕ) (j : Fin m) (dir : Direction) :
    paddedRow (rowMove x j dir) = Function.update (paddedRow x) j.val (movedPosition dir (x j)) := by
  funext i
  by_cases hi : i < m
  · by_cases hij : i = j.val
    · subst i
      simp [paddedRow, rowMove]
    · have hfin : (⟨i, hi⟩ : Fin m) ≠ j := fun h => hij (congrArg Fin.val h)
      simp [paddedRow, rowMove, hi, Function.update_of_ne hfin, Function.update_of_ne hij]
  · have hij : i ≠ j.val := by have := j.isLt; omega
    simp [paddedRow, hi, Function.update_of_ne hij]

theorem attemptedRow_stack_top {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ)
    (j : Fin (rowSize d)) (dir : Direction) :
    attemptedRow (stack a x) d j.val dir = paddedRow (rowMove x j dir) := by
  rw [paddedRow_move]
  simp only [attemptedRow, entry_stack_top_fun, paddedRow_apply]

theorem enabled_stack_top_active {d : ℕ} (hd : 0 < d) (a : State d)
    (x : Fin (rowSize d) → ℕ) (j : Fin (rowSize d)) (dir : Direction) :
    Enabled (stack a x) d j.val dir ↔ wallAllowed x j dir ∧
      Adjacent d (entry a (d - 1)) (paddedRow (rowMove x j dir)) := by
  simp only [Enabled, Nat.lt_succ_self, j.isLt, true_and,
    entry_stack_top, paddedRow_apply, hd, forall_const, attemptedRow_stack_top, wallAllowed]
  rw [entry_stack_prefix_fun a x (show d - 1 < d by omega)]

theorem upperMove_active {d : ℕ} (hd : 0 < d) (a : State d)
    (x : Fin (rowSize d) → ℕ) (j : Fin (rowSize d)) (dir : Direction) :
    upperMove a x (activeIndex d j) dir =
      if wallAllowed x j dir ∧ Adjacent d (entry a (d - 1)) (paddedRow (rowMove x j dir))
      then rowMove x j dir else x := by
  simp only [upperMove, activeIndex, enabled_stack_top_active hd,
    attemptedRow_stack_top]
  split_ifs <;> first | rfl | (funext i; exact paddedRow_apply _ i)

/-- Legality indicator for the actual top-row interlacing interval. -/
def legalIndicator {d : ℕ} (a : State d) (x : Fin (rowSize d) → ℕ) : ℝ :=
  if Adjacent d (entry a (d - 1)) (paddedRow x) then 1 else 0

theorem indicator_delta {d : ℕ} (a : State d) (x z : Fin (rowSize d) → ℕ) :
    DetStructures.delta x z * legalIndicator a z =
      DetStructures.delta x z * legalIndicator a x := by
  by_cases h : x = z
  · subst z
    rfl
  · simp [DetStructures.delta, h]

theorem repairTop_eq_neighbor {d : ℕ} (hd : 0 < d) (a : State d) (ha : Admissible a)
    (x : Fin (rowSize d) → ℕ) (j : Fin (rowSize d)) (dir : Direction)
    (hbad : ¬ Adjacent d (entry a (d - 1)) (paddedRow x))
    (hlegal : Adjacent d (entry a (d - 1)) (paddedRow (rowMove x j dir))) :
    repairTop a x = rowMove x j dir := by
  have hs := ha.2.1 ⟨d - 1, by omega⟩
  have hlower : RowStrict (d - 1) (entry a (d - 1)) := hs
  rw [paddedRow_move] at hlegal
  have he := repairRow_eq_legal_neighbor hd (entry a (d - 1)) (paddedRow x) hlower
    (fun i hi => by simp [paddedRow, not_lt.mpr hi]) hbad j.val j.isLt dir (by simpa only [paddedRow_apply] using hlegal)
  simp only [paddedRow_apply] at he
  funext i
  exact (congrFun he i.val).trans (congrFun (paddedRow_move x j dir).symm i.val |>.trans
    (paddedRow_apply _ i))

theorem repairTop_eq_self_of_adjacent {d : ℕ} (hd : 0 < d) (a : State d)
    (x : Fin (rowSize d) → ℕ) (hlegal : Adjacent d (entry a (d - 1)) (paddedRow x)) :
    repairTop a x = x := by
  have he := repairRow_self hd _ _ hlegal (fun i hi => by simp [paddedRow, not_lt.mpr hi])
  funext i
  exact (congrFun he i.val).trans (paddedRow_apply x i)

/-- Exact local boundary selection, one actual upper clock at a time.
It includes killing in the free top row, blocking at the array wall, and the
unique repair destination when the old pair does not interlace. -/
theorem upper_clock_boundary_selection {d : ℕ} (hd : 0 < d) (a : State d)
    (ha : Admissible a) (x z : Fin (rowSize d) → ℕ)
    (j : Fin (rowSize d)) (dir : Direction) :
    ((if wallAllowed x j dir then legalIndicator a (rowMove x j dir) else 0) - legalIndicator a x) *
        DetStructures.delta (repairTop a x) z +
      legalIndicator a x *
        (DetStructures.delta (upperMove a x (activeIndex d j) dir) z - DetStructures.delta x z) =
      ((if wallAllowed x j dir then DetStructures.delta (rowMove x j dir) z else 0) -
        DetStructures.delta x z) * legalIndicator a z := by
  simp only [sub_mul]
  rw [indicator_delta a x z]
  by_cases hw : wallAllowed x j dir
  · simp only [hw, ite_true]
    rw [indicator_delta]
    by_cases hx : Adjacent d (entry a (d - 1)) (paddedRow x)
    · rw [repairTop_eq_self_of_adjacent hd a x hx, upperMove_active hd]
      by_cases hv : Adjacent d (entry a (d - 1)) (paddedRow (rowMove x j dir))
      · simp [legalIndicator, hx, hv, hw]
      · simp [legalIndicator, hx, hv, hw]
    · by_cases hv : Adjacent d (entry a (d - 1)) (paddedRow (rowMove x j dir))
      · rw [repairTop_eq_neighbor hd a ha x j dir hx hv]
        simp [legalIndicator, hx, hv]
      · simp [legalIndicator, hx, hv]
  · simp only [hw, ite_false, zero_sub, zero_mul]
    rw [upperMove_active hd]
    simp only [hw, false_and, ite_false, sub_self, mul_zero, add_zero]
    by_cases hx : Adjacent d (entry a (d - 1)) (paddedRow x)
    · rw [repairTop_eq_self_of_adjacent hd a x hx]
      simp [legalIndicator, hx]
    · simp [legalIndicator, hx]

/-- Literal new-top clock generator, with its conservative blocked-clock
diagonal, as it occurs in `arrayGenerator_stack`. -/
def upperGenerator (R : Rates) {d : ℕ} (a : State d) (x z : Fin (rowSize d) → ℕ) : ℝ :=
  ∑ j : Fin (d + 1), ∑ dir : Direction, upperRate R x j dir *
    (DetStructures.delta (upperMove a x j dir) z - DetStructures.delta x z)

/-- Free row generator, killed at the half-line wall. Collision killing is
supplied by the test function's actual chamber zero extension. -/
def freeTopGenerator (R : Rates) (d : ℕ) (f : (Fin (rowSize d) → ℕ) → ℝ)
    (x : Fin (rowSize d) → ℕ) : ℝ :=
  PolynomialEigenfunction.generator R (Level.ofHeight d).isDual f x

private theorem sum_direction (f : Direction → ℝ) :
    (∑ dir : Direction, f dir) = f .right + f .left := by
  change (∑ dir ∈ ({Direction.right, Direction.left} : Finset Direction), f dir) = _
  simp

theorem freeTopGenerator_clocks (R : Rates) (d : ℕ)
    (f : (Fin (rowSize d) → ℕ) → ℝ) (x : Fin (rowSize d) → ℕ) :
    freeTopGenerator R d f x =
      ∑ j : Fin (rowSize d), ∑ dir : Direction, upperRate R x (activeIndex d j) dir *
        ((if wallAllowed x j dir then f (rowMove x j dir) else 0) - f x) := by
  unfold freeTopGenerator PolynomialEigenfunction.generator
  apply Finset.sum_congr rfl
  intro j hj
  rw [sum_direction]
  simp only [upperRate, activeIndex, j.isLt, dite_true, wallAllowed, rowMove,
    movedPosition, PolynomialEigenfunction.upRow, PolynomialEigenfunction.downRow]
  by_cases hz : x j = 0
  · simp [hz]
  · have hp : 0 < x j := by omega
    simp [hz, hp]

theorem sum_upperRate_active (R : Rates) {d : ℕ} (x : Fin (rowSize d) → ℕ)
    (F : Fin (d + 1) → Direction → ℝ) :
    (∑ j : Fin (d + 1), ∑ dir : Direction, upperRate R x j dir * F j dir) =
      ∑ j : Fin (rowSize d), ∑ dir : Direction,
        upperRate R x (activeIndex d j) dir * F (activeIndex d j) dir := by
  symm
  apply Fintype.sum_of_injective (activeIndex d)
    (fun i j h => Fin.ext (congrArg (fun q : Fin (d + 1) => q.val) h))
  · intro i hi
    have hn : ¬ i.val < rowSize d := by
      intro he
      apply hi
      exact ⟨⟨i.val, he⟩, Fin.ext rfl⟩
    simp [upperRate, hn]
  · intro i
    rfl

/-- All-depth, both-parity local two-level generator identity. It is proved
from the literal upper clocks and repair uniqueness, without a link
commutation or a Gibbs-preservation hypothesis. -/
theorem local_generator_boundary_selection (R : Rates) {d : ℕ} (hd : 0 < d)
    (a : State d) (ha : Admissible a) (x z : Fin (rowSize d) → ℕ) :
    freeTopGenerator R d (legalIndicator a) x * DetStructures.delta (repairTop a x) z +
      legalIndicator a x * upperGenerator R a x z =
      freeTopGenerator R d (fun y => DetStructures.delta y z) x * legalIndicator a z := by
  rw [freeTopGenerator_clocks, freeTopGenerator_clocks, upperGenerator, sum_upperRate_active]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro dir hdir
  have h := upper_clock_boundary_selection hd a ha x z j dir
  nlinarith only [congrArg (fun r : ℝ => upperRate R x (activeIndex d j) dir * r) h]

/-- Interlacing with the actual strict lower row already forces strictness
of every legal upper row; this supplies collision killing automatically. -/
theorem strictMono_of_legal {d : ℕ} (hd : 0 < d) (a : State d)
    (x : Fin (rowSize d) → ℕ) (hx : Adjacent d (entry a (d - 1)) (paddedRow x)) :
    StrictMono x := by
  intro i j hij
  have h := adjacent_rowStrict hd _ _ hx i.val j.val hij j.isLt
  simpa only [paddedRow_apply] using h

theorem chamberExtension_legalIndicator {d : ℕ} (hd : 0 < d) (a : State d) :
    PolynomialEigenfunction.chamberExtension
      (fun x : LinkIntertwining.NatOrdered (rowSize d) => legalIndicator a x.val) =
        legalIndicator a := by
  funext x
  by_cases hx : StrictMono x
  · simp [PolynomialEigenfunction.chamberExtension, hx]
  · have hn : ¬ Adjacent d (entry a (d - 1)) (paddedRow x) :=
      fun h => hx (strictMono_of_legal hd a x h)
    simp [PolynomialEigenfunction.chamberExtension, hx, legalIndicator, hn]

theorem chamberExtension_rowDelta {m : ℕ} (z : LinkIntertwining.NatOrdered m) :
    PolynomialEigenfunction.chamberExtension
      (fun x : LinkIntertwining.NatOrdered m => DetStructures.delta x.val z.val) =
        fun x => DetStructures.delta x z.val := by
  funext x
  by_cases hx : StrictMono x
  · simp [PolynomialEigenfunction.chamberExtension, hx]
  · have hn : x ≠ z.val := fun he => hx (he ▸ z.property)
    simp [PolynomialEigenfunction.chamberExtension, hx, DetStructures.delta, hn]

/-- The supplied local selection identity expressed with the actual killed
strict-row generator, including collision zero extension and wall killing. -/
theorem killed_generator_boundary_selection (R : Rates) {d : ℕ} (hd : 0 < d)
    (a : State d) (ha : Admissible a)
    (x z : LinkIntertwining.NatOrdered (rowSize d)) :
    PolynomialEigenfunction.killedGenerator R (Level.ofHeight d).isDual
        (fun y => legalIndicator a y.val) x * DetStructures.delta (repairTop a x.val) z.val +
      legalIndicator a x.val * upperGenerator R a x.val z.val =
      PolynomialEigenfunction.killedGenerator R (Level.ofHeight d).isDual
        (fun y => DetStructures.delta y.val z.val) x * legalIndicator a z.val := by
  simp only [PolynomialEigenfunction.killedGenerator, chamberExtension_legalIndicator hd,
    chamberExtension_rowDelta]
  exact local_generator_boundary_selection R hd a ha x.val z.val

/-- Exact identification of the Same raw link with the actual interlacing
indicator used by the supplied local generator identity. -/
theorem linkSame_eq_legalIndicator {R : Rates} (hL : R.lattice = .halfLine) (n : ℕ)
    (a : State (2 * n + 1)) (lower upper : Chamber R.lattice (n + 1))
    (htop : entry a (2 * n) = chamberEntry lower) :
    linkSame R upper lower = (∏ i, weight R (lower.val i).val) *
      legalIndicator a (chamberRow (rowSize_odd n) upper) := by
  unfold legalIndicator
  rw [padded_chamberRow, show 2 * n + 1 - 1 = 2 * n by omega, htop,
    adjacent_same_iff hL n]
  simp [linkSame]

/-- Exact identification of the Up raw link with the actual interlacing
indicator used by the supplied local generator identity. -/
theorem linkUp_eq_legalIndicator {R : Rates} (hL : R.lattice = .halfLine) (n : ℕ)
    (a : State (2 * n + 2)) (lower : Chamber R.lattice (n + 1))
    (upper : Chamber R.lattice (n + 2))
    (htop : entry a (2 * n + 1) = chamberEntry lower) :
    linkUp R upper lower = (∏ i, dualWeight R (lower.val i).val) *
      legalIndicator a (chamberRow (rowSize_even (n + 1)) upper) := by
  unfold legalIndicator
  rw [padded_chamberRow, show 2 * n + 2 - 1 = 2 * n + 1 by omega, htop,
    adjacent_up_iff hL n]
  simp [linkUp]

#print axioms killed_generator_boundary_selection
#print axioms linkSame_eq_legalIndicator
#print axioms linkUp_eq_legalIndicator
#print axioms local_generator_boundary_selection
#print axioms upper_clock_boundary_selection
#print axioms repairRow_eq_legal_neighbor
#print axioms clockMove_first_right_same
#print axioms clockMove_first_right_up
#print axioms clockMove_first_left_same
#print axioms clockMove_first_left_up
#print axioms repairRow_left_same
#print axioms repairRow_left_up
#print axioms repairRow_right_same
#print axioms repairRow_right_up
#print axioms clockMove_repair_above
#print axioms clockMove_stack_lower
#print axioms clockMove_stack_upper
#print axioms arrayGenerator_stack

end KM.MultilevelGibbsGenerator
