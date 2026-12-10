module

public import KM.GibbsTower
public import KM.HalfLineChambers
public import KM.BoundedAlternating

                                                                    
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.GibbsState
open GibbsTower
open MeasureTheory

theorem rowSize_le (d : ℕ) : rowSize d ≤ d + 1 := by
  unfold rowSize
  have := Nat.div_le_self d 2
  omega

def paddedRow {m : ℕ} (y : Fin m → ℕ) (i : ℕ) : ℕ := if h : i < m then y ⟨i, h⟩ else 0

@[simp] theorem paddedRow_apply {m : ℕ} (y : Fin m → ℕ) (i : Fin m) :
    paddedRow y i.val = y i := by simp [paddedRow]

/-- Append exactly one actual row, padding every unused square coordinate
by zero. Earlier rows and their square coordinates are retained. -/
def stack {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ) : State (d + 1) :=
  fun l i => if hl : l.val < d then
    if hi : i.val < d then a ⟨l.val, hl⟩ ⟨i.val, hi⟩ else 0
  else paddedRow y i.val

def dropTop {d : ℕ} (a : State (d + 1)) : State d :=
  fun l i => a l.castSucc i.castSucc

@[simp] theorem dropTop_stack {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ) :
    dropTop (stack a y) = a := by
  funext l i
  simp [dropTop, stack, l.isLt, i.isLt]

theorem entry_stack_prefix {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ)
    {l : ℕ} (hl : l < d) (i : ℕ) : entry (stack a y) l i = entry a l i := by
  by_cases hi : i < d
  · simp [entry, stack, hl, hi, Nat.lt_succ_of_lt hl, Nat.lt_succ_of_lt hi]
  · by_cases hi' : i < d + 1 <;>
      simp [entry, stack, hl, hi, hi', Nat.lt_succ_of_lt hl]

theorem entry_stack_prefix_fun {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ)
    {l : ℕ} (hl : l < d) : entry (stack a y) l = entry a l :=
  funext (entry_stack_prefix a y hl)

@[simp] theorem entry_stack_top {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ)
    (i : ℕ) : entry (stack a y) d i = paddedRow y i := by
  by_cases hi : i < d + 1
  · simp [entry, stack, hi]
  · have hn : ¬ i < rowSize d := by have := rowSize_le d; omega
    simp [entry, paddedRow, hi, hn]

theorem entry_stack_top_fun {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ) :
    entry (stack a y) d = paddedRow y := funext (entry_stack_top a y)

theorem stack_injective (d : ℕ) : Function.Injective
    (fun p : State d × (Fin (rowSize d) → ℕ) => stack p.1 p.2) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  apply Prod.ext
  · have he := congrArg (@dropTop d) h
    simpa only [dropTop_stack] using he
  · funext i
    have he := congrArg (fun s : State (d + 1) => entry s d i.val) h
    simpa only [entry_stack_top, paddedRow_apply] using he

theorem stack_prefix_admissible {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ)
    (h : Admissible (stack a y)) : Admissible a := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i hi
    simpa [stack, l.isLt, i.isLt] using h.1 l.castSucc i.castSucc hi
  · intro l i j hij hj
    rw [← entry_stack_prefix a y l.isLt i, ← entry_stack_prefix a y l.isLt j]
    exact h.2.1 l.castSucc i j hij hj
  · intro l hl hld
    rw [← entry_stack_prefix_fun a y hld,
      ← entry_stack_prefix_fun a y (show l - 1 < d by omega)]
    exact h.2.2 l hl (Nat.lt_succ_of_lt hld)

theorem stack_admissible_iff {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ) :
    Admissible (stack a y) ↔ Admissible a ∧ StrictMono y ∧
      (0 < d → Adjacent d (entry a (d - 1)) (paddedRow y)) := by
  constructor
  · intro h
    refine ⟨stack_prefix_admissible a y h, ?_, ?_⟩
    · intro i j hij
      have hh := h.2.1 (Fin.last d) i.val j.val hij j.isLt
      simpa only [Fin.val_last, entry_stack_top, paddedRow_apply] using hh
    · intro hd
      have hh := h.2.2 d hd (Nat.lt_succ_self d)
      rw [entry_stack_prefix_fun a y (show d - 1 < d by omega)] at hh
      simpa only [entry_stack_top_fun] using hh
  · rintro ⟨ha, hy, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro l i hi
      by_cases hl : l.val < d
      · by_cases hid : i.val < d
        · simpa [stack, hl, hid] using ha.1 ⟨l.val, hl⟩ ⟨i.val, hid⟩ hi
        · simp [stack, hl, hid]
      · have he : l.val = d := by have := l.isLt; omega
        rw [he] at hi
        simp [stack, paddedRow, he, not_lt.mpr hi]
    · intro l i j hij hj
      by_cases hl : l.val < d
      · rw [entry_stack_prefix a y hl, entry_stack_prefix a y hl]
        exact ha.2.1 ⟨l.val, hl⟩ i j hij hj
      · have he : l.val = d := by have := l.isLt; omega
        have hj' : j < rowSize d := by simpa only [he] using hj
        have hi : i < rowSize d := lt_trans hij hj'
        simpa only [he, entry_stack_top, paddedRow, dite_eq_left hi, dite_eq_left hj'] using
          hy (show (⟨i, hi⟩ : Fin (rowSize d)) < ⟨j, hj'⟩ from hij)
    · intro l hl hld
      by_cases hlt : l < d
      · rw [entry_stack_prefix_fun a y hlt,
          entry_stack_prefix_fun a y (show l - 1 < d by omega)]
        exact ha.2.2 l hl hlt
      · have he : l = d := by omega
        subst l
        rw [entry_stack_prefix_fun a y (show d - 1 < d by omega)]
        simpa only [entry_stack_top_fun] using hb hl

@[simp] theorem rowSize_even (n : ℕ) : rowSize (2 * n) = n + 1 := by
  unfold rowSize
  omega

@[simp] theorem rowSize_odd (n : ℕ) : rowSize (2 * n + 1) = n + 1 := by
  unfold rowSize
  omega

def chamberEntry {R : Rates} {m : ℕ} (x : Chamber R.lattice m) : ℕ → ℕ :=
  paddedRow (fun i => (x.val i).val.toNat)

@[simp] theorem chamberEntry_apply {R : Rates} {m : ℕ} (x : Chamber R.lattice m)
    (i : Fin m) : chamberEntry x i.val = (x.val i).val.toNat := paddedRow_apply _ i

def chamberRow {R : Rates} {d m : ℕ} (hm : rowSize d = m) (x : Chamber R.lattice m) :
    Fin (rowSize d) → ℕ := fun i => (x.val (Fin.cast hm i)).val.toNat

theorem padded_chamberRow {R : Rates} {d m : ℕ} (hm : rowSize d = m)
    (x : Chamber R.lattice m) : paddedRow (chamberRow hm x) = chamberEntry x := by
  subst m
  rfl

theorem natCoord_le_iff {R : Rates} (hL : R.lattice = .halfLine) (x y : Site R.lattice) :
    x.val.toNat ≤ y.val.toNat ↔ x ≤ y := by
  have hx := HalfLineChambers.site_nonneg R hL x
  have hy := HalfLineChambers.site_nonneg R hL y
  change x.val.toNat ≤ y.val.toNat ↔ x.val ≤ y.val
  omega

theorem natCoord_lt_iff {R : Rates} (hL : R.lattice = .halfLine) (x y : Site R.lattice) :
    x.val.toNat < y.val.toNat ↔ x < y := by
  have hx := HalfLineChambers.site_nonneg R hL x
  have hy := HalfLineChambers.site_nonneg R hL y
  change x.val.toNat < y.val.toNat ↔ x.val < y.val
  omega

theorem chamberRow_strictMono {R : Rates} (hL : R.lattice = .halfLine)
    {d m : ℕ} (hm : rowSize d = m) (x : Chamber R.lattice m) :
    StrictMono (chamberRow hm x) := by
  intro i j hij
  exact (natCoord_lt_iff hL _ _).mpr (x.property hij)

theorem chamberRow_injective {R : Rates} (hL : R.lattice = .halfLine)
    {d m : ℕ} (hm : rowSize d = m) : Function.Injective (@chamberRow R d m hm) := by
  subst m
  intro x y h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hi := congrFun h i
  change (x.val i).val.toNat = (y.val i).val.toNat at hi
  have hx := HalfLineChambers.site_nonneg R hL (x.val i)
  have hy := HalfLineChambers.site_nonneg R hL (y.val i)
  omega

theorem stack_chamber_injective {R : Rates} (hL : R.lattice = .halfLine)
    {d m : ℕ} (hm : rowSize d = m) : Function.Injective
      (fun p : State d × Chamber R.lattice m => stack p.1 (chamberRow hm p.2)) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have he : (a, chamberRow hm x) = (b, chamberRow hm y) := stack_injective d h
  exact Prod.ext (Prod.mk.inj he).1 (chamberRow_injective hL hm (Prod.mk.inj he).2)

theorem adjacent_same_iff {R : Rates} (hL : R.lattice = .halfLine) (n : ℕ)
    (lower upper : Chamber R.lattice (n + 1)) :
    Adjacent (2 * n + 1) (chamberEntry lower) (chamberEntry upper) ↔
      InterlacesSame lower upper := by
  simp only [Adjacent, show (2 * n + 1) % 2 = 1 by omega, ite_true, rowSize_odd]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      exact (natCoord_le_iff hL _ _).mp (by simpa only [chamberEntry_apply] using (h i.val i.isLt).1)
    · intro i j hij
      have hnext : i.val + 1 < n + 1 := by omega
      have hh := (h i.val i.isLt).2 hnext
      rw [hij] at hh
      exact (natCoord_lt_iff hL _ _).mp (by simpa only [chamberEntry_apply] using hh)
  · intro h i hi
    refine ⟨?_, ?_⟩
    · have hh := (natCoord_le_iff hL _ _).mpr (h.1 ⟨i, hi⟩)
      simpa [chamberEntry, paddedRow, hi] using hh
    · intro hj
      have hh := (natCoord_lt_iff hL _ _).mpr (h.2 ⟨i, hi⟩ ⟨i + 1, hj⟩ rfl)
      simpa [chamberEntry, paddedRow, hi, hj] using hh

theorem adjacent_up_iff {R : Rates} (hL : R.lattice = .halfLine) (n : ℕ)
    (lower : Chamber R.lattice (n + 1)) (upper : Chamber R.lattice (n + 2)) :
    Adjacent (2 * n + 2) (chamberEntry lower) (chamberEntry upper) ↔
      InterlacesUp lower upper := by
  simp only [Adjacent, show (2 * n + 2) % 2 = 0 by omega, Nat.zero_ne_one, ite_false,
    show 2 * n + 2 - 1 = 2 * n + 1 by omega, rowSize_odd]
  constructor
  · intro h i
    have hh := h i.val i.isLt
    constructor
    · apply (natCoord_le_iff hL _ _).mp
      rw [← chamberEntry_apply upper i.castSucc, ← chamberEntry_apply lower i]
      exact hh.1
    · apply (natCoord_lt_iff hL _ _).mp
      rw [← chamberEntry_apply lower i, ← chamberEntry_apply upper i.succ]
      exact hh.2
  · intro h i hi
    have hh := h ⟨i, hi⟩
    constructor
    · have he := (natCoord_le_iff hL _ _).mpr hh.1
      simpa [chamberEntry, paddedRow, hi, show i < n + 2 by omega] using he
    · have he := (natCoord_lt_iff hL _ _).mpr hh.2
      simpa [chamberEntry, paddedRow, hi, show i + 1 < n + 2 by omega] using he

                                                             
def originalState (R : Rates) (hL : R.lattice = .halfLine) :
    (n : ℕ) → OriginalTower R n → State (2 * n + 1)
  | 0, x => stack (fun i => Fin.elim0 i) (chamberRow (rowSize_even 0) x)
  | n + 1, x => stack
      (stack (originalState R hL n x.1.1) (chamberRow (rowSize_odd n) x.1.2))
      (chamberRow (rowSize_even (n + 1)) x.2)

def dualState (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : DualTower R n) : State (2 * n + 2) :=
  stack (originalState R hL n x.1) (chamberRow (rowSize_odd n) x.2)

theorem originalState_succ (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : OriginalTower R (n + 1)) :
    originalState R hL (n + 1) x =
      stack (dualState R hL n x.1) (chamberRow (rowSize_even (n + 1)) x.2) := rfl

@[simp] theorem dropTop_dualState (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : DualTower R n) : dropTop (dualState R hL n x) = originalState R hL n x.1 :=
  dropTop_stack _ _

@[simp] theorem dropTop_originalState_succ (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (x : OriginalTower R (n + 1)) :
    dropTop (originalState R hL (n + 1) x) = dualState R hL n x.1 := dropTop_stack _ _

theorem originalState_top (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : OriginalTower R n) :
    entry (originalState R hL n x) (2 * n) = chamberEntry (originalTop R n x) := by
  cases n with
  | zero => exact (entry_stack_top_fun _ _).trans (padded_chamberRow _ _)
  | succ n => exact (entry_stack_top_fun _ _).trans (padded_chamberRow _ _)

theorem dualState_top (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : DualTower R n) :
    entry (dualState R hL n x) (2 * n + 1) = chamberEntry (dualTop R n x) :=
  (entry_stack_top_fun _ _).trans (padded_chamberRow _ _)

theorem originalState_injective (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Function.Injective (originalState R hL n) := by
  induction n with
  | zero =>
    intro x y h
    have he : ((fun i : Fin 0 => Fin.elim0 i), x) = ((fun i : Fin 0 => Fin.elim0 i), y) :=
      stack_chamber_injective hL (rowSize_even 0) h
    exact (Prod.mk.inj he).2
  | succ n ih =>
    rintro ⟨⟨p, y⟩, x⟩ ⟨⟨q, z⟩, w⟩ h
    have hout : (dualState R hL n (p, y), x) = (dualState R hL n (q, z), w) :=
      stack_chamber_injective hL (rowSize_even (n + 1)) h
    have hin : (originalState R hL n p, y) = (originalState R hL n q, z) :=
      stack_chamber_injective hL (rowSize_odd n) (Prod.mk.inj hout).1
    exact Prod.ext (Prod.ext (ih (Prod.mk.inj hin).1) (Prod.mk.inj hin).2)
      (Prod.mk.inj hout).2

theorem dualState_injective (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Function.Injective (dualState R hL n) := by
  rintro ⟨p, x⟩ ⟨q, y⟩ h
  have he : (originalState R hL n p, x) = (originalState R hL n q, y) :=
    stack_chamber_injective hL (rowSize_odd n) h
  exact Prod.ext (originalState_injective R hL n (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem state_admissible_iff (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    (∀ p, Admissible (originalState R hL n p) ↔ OriginalAdmissible R n p) ∧
    (∀ p, Admissible (dualState R hL n p) ↔ DualAdmissible R n p) := by
  have same (n : ℕ)
      (ho : ∀ p, Admissible (originalState R hL n p) ↔ OriginalAdmissible R n p) :
      ∀ p, Admissible (dualState R hL n p) ↔ DualAdmissible R n p := by
    intro p
    rw [dualState, stack_admissible_iff]
    constructor
    · intro h
      refine ⟨(ho p.1).mp h.1, ?_⟩
      apply (adjacent_same_iff hL n _ _).mp
      have hb := h.2.2 (show 0 < 2 * n + 1 by omega)
      rw [show 2 * n + 1 - 1 = 2 * n by omega, originalState_top, padded_chamberRow] at hb
      exact hb
    · intro h
      refine ⟨(ho p.1).mpr h.1, chamberRow_strictMono hL _ _, ?_⟩
      intro _
      rw [show 2 * n + 1 - 1 = 2 * n by omega, originalState_top, padded_chamberRow]
      exact (adjacent_same_iff hL n _ _).mpr h.2
  induction n with
  | zero =>
    have ho : ∀ p, Admissible (originalState R hL 0 p) ↔ OriginalAdmissible R 0 p := by
      intro p
      constructor
      · intro _
        trivial
      · intro _
        apply (stack_admissible_iff _ _).mpr
        refine ⟨?_, chamberRow_strictMono hL _ _, by omega⟩
        refine ⟨?_, ?_, ?_⟩
        · intro l
          exact Fin.elim0 l
        · intro l
          exact Fin.elim0 l
        · intro l _ hl
          omega
    exact ⟨ho, same 0 ho⟩
  | succ n ih =>
    have ho : ∀ p, Admissible (originalState R hL (n + 1) p) ↔
        OriginalAdmissible R (n + 1) p := by
      intro p
      rw [originalState_succ, stack_admissible_iff]
      constructor
      · intro h
        have hc := (ih.2 p.1).mp h.1
        refine ⟨hc.1, hc.2, ?_⟩
        apply (adjacent_up_iff hL n _ _).mp
        have hb := h.2.2 (show 0 < 2 * n + 2 by omega)
        rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, dualState_top,
          padded_chamberRow] at hb
        exact hb
      · intro h
        refine ⟨(ih.2 p.1).mpr ⟨h.1, h.2.1⟩, chamberRow_strictMono hL _ _, ?_⟩
        intro _
        rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, dualState_top, padded_chamberRow]
        exact (adjacent_up_iff hL n _ _).mpr h.2.2
    exact ⟨ho, same (n + 1) ho⟩

theorem originalState_admissible_iff (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (p : OriginalTower R n) :
    Admissible (originalState R hL n p) ↔ OriginalAdmissible R n p :=
  (state_admissible_iff R hL n).1 p

theorem dualState_admissible_iff (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (p : DualTower R n) :
    Admissible (dualState R hL n p) ↔ DualAdmissible R n p :=
  (state_admissible_iff R hL n).2 p

                                                                          
def originalStateLaw {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : PMF (State (2 * n + 1)) :=
  (originalLaw hR hL n top).map (originalState R hL n)

def dualStateLaw {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : PMF (State (2 * n + 2)) :=
  (dualLaw hR hL n top).map (dualState R hL n)

theorem originalStateLaw_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : OriginalTower R n) :
    originalStateLaw hR hL n top (originalState R hL n p) =
      top (originalTop R n p) * originalWeight R hL n p := by
  rw [originalStateLaw, PMF.map_apply]
  simp only [(originalState_injective R hL n).eq_iff, tsum_ite_eq']
  exact originalLaw_apply hR hL n top p

theorem dualStateLaw_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : DualTower R n) :
    dualStateLaw hR hL n top (dualState R hL n p) =
      top (dualTop R n p) * GibbsTower.dualWeight R hL n p := by
  rw [dualStateLaw, PMF.map_apply]
  simp only [(dualState_injective R hL n).eq_iff, tsum_ite_eq']
  exact dualLaw_apply hR hL n top p

theorem originalStateLaw_support_admissible {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (a : State (2 * n + 1)) (ha : a ∈ (originalStateLaw hR hL n top).support) :
    Admissible a := by
  obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact (originalState_admissible_iff R hL n p).mpr
    ((originalLaw_mem_support_iff hR hL n top p).mp hp).2

theorem dualStateLaw_support_admissible {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (a : State (2 * n + 2)) (ha : a ∈ (dualStateLaw hR hL n top).support) :
    Admissible a := by
  obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact (dualState_admissible_iff R hL n p).mpr
    ((dualLaw_mem_support_iff hR hL n top p).mp hp).2

def topRow {d : ℕ} (a : State (d + 1)) : Fin (rowSize d) → ℕ :=
  fun i => entry a d i.val

theorem topRow_strictMono {d : ℕ} (a : State (d + 1)) (ha : Admissible a) :
    StrictMono (topRow a) := by
  intro i j hij
  exact ha.2.1 (Fin.last d) i.val j.val hij j.isLt

/-- Every admissible square is exactly its square prefix and its genuine
top row, with all omitted square entries accounted for by the dummy zeros. -/
theorem stack_dropTop_topRow {d : ℕ} (a : State (d + 1)) (ha : Admissible a) :
    stack (dropTop a) (topRow a) = a := by
  funext l i
  by_cases hl : l.val < d
  · by_cases hi : i.val < d
    · simp [stack, dropTop, hl, hi]
    · have hid : rowSize l.val ≤ i.val := by have := rowSize_le l.val; omega
      simp [stack, hl, hi, ha.1 l i hid]
  · have he : l = Fin.last d := Fin.ext (by change l.val = d; have := l.isLt; omega)
    subst l
    by_cases hi : i.val < rowSize d
    · simp [stack, paddedRow, topRow, entry, hi, i.isLt, Fin.last]
    · simp [stack, paddedRow, hi, ha.1 (Fin.last d) i (Nat.le_of_not_gt hi)]

theorem dropTop_admissible {d : ℕ} (a : State (d + 1)) (ha : Admissible a) :
    Admissible (dropTop a) := by
  apply stack_prefix_admissible (dropTop a) (topRow a)
  rw [stack_dropTop_topRow a ha]
  exact ha

/-- Read a genuine top row as a half-line chamber. Strictness is obtained
from the source square's admissibility, rather than assumed separately. -/
def readTop (R : Rates) (hL : R.lattice = .halfLine) {d m : ℕ}
    (hm : rowSize d = m) (a : State (d + 1)) (ha : Admissible a) : Chamber R.lattice m :=
  ⟨fun i => HalfLineChambers.natSite R hL (topRow a (Fin.cast hm.symm i)), by
    intro i j hij
    exact (HalfLineChambers.natSite_lt_natSite R hL _ _).mpr (topRow_strictMono a ha hij)⟩

theorem chamberRow_readTop (R : Rates) (hL : R.lattice = .halfLine) {d m : ℕ}
    (hm : rowSize d = m) (a : State (d + 1)) (ha : Admissible a) :
    chamberRow hm (readTop R hL hm a ha) = topRow a := by
  subst m
  funext i
  simp [chamberRow, readTop, HalfLineChambers.natSite]

def originalOfAdmissible (R : Rates) (hL : R.lattice = .halfLine) :
    (n : ℕ) → (a : State (2 * n + 1)) → Admissible a → OriginalTower R n
  | 0, a, ha => readTop R hL (rowSize_even 0) a ha
  | n + 1, a, ha =>
    let b := dropTop a
    let hb := dropTop_admissible a ha
    let c := dropTop b
    let hc := dropTop_admissible b hb
    ((originalOfAdmissible R hL n c hc, readTop R hL (rowSize_odd n) b hb),
      readTop R hL (rowSize_even (n + 1)) a ha)

def dualOfAdmissible (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (a : State (2 * n + 2)) (ha : Admissible a) : DualTower R n :=
  (originalOfAdmissible R hL n (dropTop a) (dropTop_admissible a ha),
    readTop R hL (rowSize_odd n) a ha)

theorem originalState_originalOfAdmissible (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (a : State (2 * n + 1)) (ha : Admissible a) :
    originalState R hL n (originalOfAdmissible R hL n a ha) = a := by
  induction n with
  | zero =>
    change stack (fun i : Fin 0 => Fin.elim0 i)
      (chamberRow (rowSize_even 0) (readTop R hL (rowSize_even 0) a ha)) = a
    rw [chamberRow_readTop]
    have he : (fun i : Fin 0 => Fin.elim0 i) = dropTop a := Subsingleton.elim _ _
    rw [he, stack_dropTop_topRow a ha]
  | succ n ih =>
    simp only [originalOfAdmissible, originalState, ih, chamberRow_readTop]
    rw [stack_dropTop_topRow (dropTop a) (dropTop_admissible a ha), stack_dropTop_topRow a ha]

theorem dualState_dualOfAdmissible (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (a : State (2 * n + 2)) (ha : Admissible a) :
    dualState R hL n (dualOfAdmissible R hL n a ha) = a := by
  simp only [dualOfAdmissible, dualState, originalState_originalOfAdmissible,
    chamberRow_readTop]
  exact stack_dropTop_topRow a ha

theorem originalOfAdmissible_admissible (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (a : State (2 * n + 1)) (ha : Admissible a) :
    OriginalAdmissible R n (originalOfAdmissible R hL n a ha) := by
  apply (originalState_admissible_iff R hL n _).mp
  rw [originalState_originalOfAdmissible]
  exact ha

theorem dualOfAdmissible_admissible (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (a : State (2 * n + 2)) (ha : Admissible a) :
    DualAdmissible R n (dualOfAdmissible R hL n a ha) := by
  apply (dualState_admissible_iff R hL n _).mp
  rw [dualState_dualOfAdmissible]
  exact ha

                                                                         
                                                         
def originalEquiv (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    {p : OriginalTower R n // OriginalAdmissible R n p} ≃
      {a : State (2 * n + 1) // Admissible a} where
  toFun p := ⟨originalState R hL n p.val, (originalState_admissible_iff R hL n p.val).mpr p.property⟩
  invFun a := ⟨originalOfAdmissible R hL n a.val a.property,
    originalOfAdmissible_admissible R hL n a.val a.property⟩
  left_inv _p := Subtype.ext (originalState_injective R hL n
    (originalState_originalOfAdmissible R hL n _ _))
  right_inv a := Subtype.ext (originalState_originalOfAdmissible R hL n a.val a.property)

/-- Dual counterpart, including the depth-two singleton pair. -/
def dualEquiv (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    {p : DualTower R n // DualAdmissible R n p} ≃
      {a : State (2 * n + 2) // Admissible a} where
  toFun p := ⟨dualState R hL n p.val, (dualState_admissible_iff R hL n p.val).mpr p.property⟩
  invFun a := ⟨dualOfAdmissible R hL n a.val a.property,
    dualOfAdmissible_admissible R hL n a.val a.property⟩
  left_inv _p := Subtype.ext (dualState_injective R hL n
    (dualState_dualOfAdmissible R hL n _ _))
  right_inv a := Subtype.ext (dualState_dualOfAdmissible R hL n a.val a.property)

def originalSquareTop (n : ℕ) (a : State (2 * n + 1)) : Fin (n + 1) → ℕ :=
  fun i => entry a (2 * n) i.val

def dualSquareTop (n : ℕ) (a : State (2 * n + 2)) : Fin (n + 1) → ℕ :=
  fun i => entry a (2 * n + 1) i.val

/-- Exact natural-coordinate top marginal of the pushed Gibbs law. -/
theorem originalStateLaw_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (originalStateLaw hR hL n top).map (originalSquareTop n) =
      top.map (fun x => fun i => (x.val i).val.toNat) := by
  calc
    _ = ((originalLaw hR hL n top).map (originalTop R n)).map
        (fun x => fun i => (x.val i).val.toNat) := by
      simp only [originalStateLaw, PMF.map_comp]
      congr 1
      funext p i
      exact (congrFun (originalState_top R hL n p) i.val).trans
        (chamberEntry_apply _ i)
    _ = _ := by rw [originalLaw_map_top]

theorem dualStateLaw_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (dualStateLaw hR hL n top).map (dualSquareTop n) =
      top.map (fun x => fun i => (x.val i).val.toNat) := by
  calc
    _ = ((dualLaw hR hL n top).map (dualTop R n)).map
        (fun x => fun i => (x.val i).val.toNat) := by
      simp only [dualStateLaw, PMF.map_comp]
      congr 1
      funext p i
      exact (congrFun (dualState_top R hL n p) i.val).trans
        (chamberEntry_apply _ i)
    _ = _ := by rw [dualLaw_map_top]

theorem originalState_zero_apply (R : Rates) (hL : R.lattice = .halfLine)
    (x : Chamber R.lattice 1) (l i : Fin 1) :
    originalState R hL 0 x l i = (x.val 0).val.toNat := by
  fin_cases l
  fin_cases i
  rfl

theorem originalStateLaw_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (top : PMF (Chamber R.lattice 1)) :
    originalStateLaw hR hL 0 top = top.map (originalState R hL 0) := by
  unfold originalStateLaw originalLaw
  congr 1
  exact PMF.bind_pure top

/-- Genuine probability measures on the project's existing discrete square
state measurable spaces, obtained from the actual pushed Gibbs PMFs. -/
def originalStateMeasure {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : Measure (State (2 * n + 1)) :=
  (originalStateLaw hR hL n top).toMeasure

def dualStateMeasure {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : Measure (State (2 * n + 2)) :=
  (dualStateLaw hR hL n top).toMeasure

instance originalStateMeasure_probability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    IsProbabilityMeasure (originalStateMeasure hR hL n top) := by
  unfold originalStateMeasure
  infer_instance

instance dualStateMeasure_probability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    IsProbabilityMeasure (dualStateMeasure hR hL n top) := by
  unfold dualStateMeasure
  infer_instance

theorem originalStateMeasure_admissible {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    originalStateMeasure hR hL n top {a | Admissible a} = 1 := by
  apply (PMF.toMeasure_apply_eq_one_iff _ (Set.to_countable _).measurableSet).mpr
  intro a ha
  exact originalStateLaw_support_admissible hR hL n top a ha

theorem dualStateMeasure_admissible {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    dualStateMeasure hR hL n top {a | Admissible a} = 1 := by
  apply (PMF.toMeasure_apply_eq_one_iff _ (Set.to_countable _).measurableSet).mpr
  intro a ha
  exact dualStateLaw_support_admissible hR hL n top a ha

#print axioms originalState_admissible_iff
#print axioms dualState_admissible_iff
#print axioms originalEquiv
#print axioms dualEquiv
#print axioms originalStateLaw_support_admissible
#print axioms dualStateLaw_support_admissible
#print axioms originalStateLaw_map_top
#print axioms dualStateLaw_map_top
#print axioms originalStateMeasure_admissible
#print axioms dualStateMeasure_admissible

end KM.GibbsState
