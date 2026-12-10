module

public import KM.GeneralGibbsAppendLift
public import KM.GeneralGibbsStateEquiv
public import KM.Graphical.BlockFlowProbability

/-! The adjacent state inside the general array carries the source two-level
state under exact restriction to the active coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace KM.GeneralGibbs.AdjacentGeometry

open AppendCarrier AppendLift BlockKernels
open Graphical.BlockFlowProbability (rowInt upState_ext_int sameState_ext_int)

variable {L : Lattice} {A : Layout} {d n : ℕ}

def chamberOfCanonical (a : CanonicalRow L n) : Chamber L n :=
  ⟨fun i => ⟨a.val i.val, a.prop.1.1 i.val i.isLt⟩,
    fun i j hij => a.prop.1.2 i.val j.val hij j.isLt⟩

private theorem padRow_active (a : Chamber L n) (i : Fin n) :
    padRow a i.val = (a.val i).val := by simp [padRow, i.isLt]

def canonicalOfChamber (a : Chamber L n) : CanonicalRow L n :=
  ⟨padRow a, ⟨
    ⟨fun i hi => by
        rw [padRow_active a (⟨i, hi⟩ : Fin n)]
        exact (a.val ⟨i, hi⟩).prop,
      fun i j hij hj => by
        rw [padRow_active a (⟨i, hij.trans hj⟩ : Fin n), padRow_active a (⟨j, hj⟩ : Fin n)]
        exact a.prop hij⟩,
    fun i hi => by simp [padRow, Nat.not_lt.mpr hi]⟩⟩

/-- Exact conversion between a canonically padded row and its chamber. -/
def rowEquiv {m k : ℕ} (h : m = k) : CanonicalRow L m ≃ Chamber L k := by
  subst k
  exact
    { toFun := chamberOfCanonical
      invFun := canonicalOfChamber
      left_inv := by
        intro a
        apply Subtype.ext
        funext i
        change padRow (chamberOfCanonical a) i = a.val i
        by_cases hi : i < m
        · simp [padRow, chamberOfCanonical, hi]
        · simp [padRow, hi, a.prop.2 i (Nat.le_of_not_lt hi)]
      right_inv := by
        intro a
        apply Subtype.ext
        funext i
        apply Subtype.ext
        exact padRow_active a i }

@[simp] theorem rowEquiv_apply_int {m k : ℕ} (h : m = k)
    (a : CanonicalRow L m) (i : Fin k) :
    rowInt (rowEquiv h a) i = a.val i.val := by
  subst k
  rfl

@[simp] theorem rowEquiv_symm_val {m k : ℕ} (h : m = k) (a : Chamber L k) :
    ((rowEquiv h).symm a).val = padRow a := by
  subst k
  rfl

theorem up_legal_iff (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (y : CanonicalRow L (A.size d)) (x : CanonicalRow L (A.size (d+1))) :
    Legal y x ↔ InterlacesUp (rowEquiv hy y) (rowEquiv hx x) := by
  simp only [Legal, Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel, hy,
    InterlacesUp]
  constructor
  · intro h i
    change rowInt (rowEquiv hx x) i.castSucc ≤ rowInt (rowEquiv hy y) i ∧
      rowInt (rowEquiv hy y) i < rowInt (rowEquiv hx x) i.succ
    simpa only [rowEquiv_apply_int, Fin.val_castSucc, Fin.val_succ] using h i.val i.isLt
  · intro h i hi
    have hh := h ⟨i, hi⟩
    change rowInt (rowEquiv hx x) ((⟨i, hi⟩ : Fin n).castSucc) ≤
      rowInt (rowEquiv hy y) ⟨i, hi⟩ ∧
      rowInt (rowEquiv hy y) ⟨i, hi⟩ <
      rowInt (rowEquiv hx x) ((⟨i, hi⟩ : Fin n).succ) at hh
    simpa only [rowEquiv_apply_int, Fin.val_castSucc, Fin.val_succ] using hh

theorem same_legal_iff (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (y : CanonicalRow L (A.size d)) (x : CanonicalRow L (A.size (d+1))) :
    Legal y x ↔ InterlacesSame (rowEquiv hy y) (rowEquiv hx x) := by
  simp only [Legal, Adjacent, hsame, ite_true, hx, InterlacesSame]
  constructor
  · intro h
    constructor
    · intro i
      change rowInt (rowEquiv hy y) i ≤ rowInt (rowEquiv hx x) i
      simpa only [rowEquiv_apply_int] using (h i.val i.isLt).1
    · intro i j hij
      change rowInt (rowEquiv hx x) i < rowInt (rowEquiv hy y) j
      have hh := (h i.val i.isLt).2 (hij ▸ j.isLt)
      simpa only [rowEquiv_apply_int, hij] using hh
  · intro h i hi
    refine ⟨?_, ?_⟩
    · have hh := h.1 ⟨i, hi⟩
      change rowInt (rowEquiv hy y) ⟨i, hi⟩ ≤ rowInt (rowEquiv hx x) ⟨i, hi⟩ at hh
      simpa only [rowEquiv_apply_int] using hh
    · intro hj
      have hh := h.2 ⟨i, hi⟩ ⟨i+1, hj⟩ rfl
      change rowInt (rowEquiv hx x) ⟨i, hi⟩ < rowInt (rowEquiv hy y) ⟨i+1, hj⟩ at hh
      simpa only [rowEquiv_apply_int] using hh

/-- Upward interface of either array layout, in the exact paper carrier. -/
def upEquiv (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1) :
    ProjectedState (L := R.lattice) (A := A) (d := d) ≃ UpState R n where
  toFun a :=
    ⟨rowEquiv hx a.val.2, rowEquiv hy a.val.1, (up_legal_iff hup hy hx _ _).mp a.prop⟩
  invFun a :=
    ⟨((rowEquiv hy).symm a.y, (rowEquiv hx).symm a.x),
      (up_legal_iff hup hy hx _ _).mpr (by simpa only [Equiv.apply_symm_apply] using a.interlaces)⟩
  left_inv a := Subtype.ext (Prod.ext ((rowEquiv hy).symm_apply_apply _) ((rowEquiv hx).symm_apply_apply _))
  right_inv a := by
    apply upState_ext_int
    · intro i
      exact congrFun (congrArg rowInt ((rowEquiv hx).apply_symm_apply a.x)) i
    · intro i
      exact congrFun (congrArg rowInt ((rowEquiv hy).apply_symm_apply a.y)) i

/-- Equal-size interface of the alternating array, in the exact paper carrier. -/
def sameEquiv (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n) :
    ProjectedState (L := R.lattice) (A := A) (d := d) ≃ SameState R n where
  toFun a :=
    ⟨rowEquiv hx a.val.2, rowEquiv hy a.val.1, (same_legal_iff hsame hy hx _ _).mp a.prop⟩
  invFun a :=
    ⟨((rowEquiv hy).symm a.y, (rowEquiv hx).symm a.x),
      (same_legal_iff hsame hy hx _ _).mpr (by simpa only [Equiv.apply_symm_apply] using a.interlaces)⟩
  left_inv a := Subtype.ext (Prod.ext ((rowEquiv hy).symm_apply_apply _) ((rowEquiv hx).symm_apply_apply _))
  right_inv a := by
    apply sameState_ext_int
    · intro i
      exact congrFun (congrArg rowInt ((rowEquiv hx).apply_symm_apply a.x)) i
    · intro i
      exact congrFun (congrArg rowInt ((rowEquiv hy).apply_symm_apply a.y)) i

@[simp] theorem upEquiv_x (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    (upEquiv R hup hy hx a).x = rowEquiv hx a.val.2 := rfl

@[simp] theorem upEquiv_y (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    (upEquiv R hup hy hx a).y = rowEquiv hy a.val.1 := rfl

@[simp] theorem sameEquiv_x (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    (sameEquiv R hsame hy hx a).x = rowEquiv hx a.val.2 := rfl

@[simp] theorem sameEquiv_y (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    (sameEquiv R hsame hy hx a).y = rowEquiv hy a.val.1 := rfl

/-- An upward interface between consecutive layers of the increasing array. -/
def increasingUpEquiv (R : Rates) (d : ℕ) :
    ProjectedState (L := R.lattice) (A := .increasing) (d := d) ≃ UpState R (d+1) :=
  upEquiv R rfl rfl rfl

/-- The odd-to-even interface of the alternating array. -/
def alternatingSameEquiv (R : Rates) (k : ℕ) :
    ProjectedState (L := R.lattice) (A := .alternating) (d := 2*k) ≃ SameState R (k+1) :=
  sameEquiv R
    (by simp [Layout.sameAbove])
    (by simp [Layout.size, rowSize])
    (by simp [Layout.size, rowSize]; omega)

/-- The even-to-odd interface of the alternating array. -/
def alternatingUpEquiv (R : Rates) (k : ℕ) :
    ProjectedState (L := R.lattice) (A := .alternating) (d := 2*k+1) ≃ UpState R (k+1) :=
  upEquiv R
    (by simp [Layout.sameAbove]; omega)
    (by simp [Layout.size, rowSize]; omega)
    (by simp [Layout.size, rowSize]; omega)

open Graphical.FiniteArrows (Arrow update)

/-- The forward flow observation in the upward block event when the
underlying graphical list consists of one arrow. -/
def upArrowTest {R : Rates} (a b : UpState R n) (e : Arrow) : Prop :=
  (∀ i, update e (rowInt a.x i) = rowInt b.x i) ∧
    ∀ j, update e (rowInt a.y j) ≤ rowInt b.y j ∧
      rowInt b.y j < update e (rowInt a.y j + 1)

/-- The forward flow observation in the equal-size block event for one arrow. -/
def sameArrowTest {R : Rates} (a b : SameState R n) (e : Arrow) : Prop :=
  (∀ i, update e (rowInt a.x i) = rowInt b.x i) ∧
    ∀ j, rowInt b.y j ≤ update e (rowInt a.y j) ∧
      update e (rowInt a.y j - 1) < rowInt b.y j

theorem up_right_lower_test (z y y' : ℤ) :
    (update ⟨z, .right⟩ y ≤ y' ∧ y' < update ⟨z, .right⟩ (y+1)) ↔
      z ≠ y ∧ (y' = y ∨ (z = y+1 ∧ y' = y+1)) := by
  simp only [update]
  split_ifs <;> omega

theorem up_left_lower_test (z y y' : ℤ) :
    (update ⟨z, .left⟩ y ≤ y' ∧ y' < update ⟨z, .left⟩ (y+1)) ↔
      z ≠ y+1 ∧ (y' = y ∨ (z = y ∧ y' = y-1)) := by
  simp only [update]
  split_ifs <;> omega

theorem same_right_lower_test (z y y' : ℤ) :
    (y' ≤ update ⟨z, .right⟩ y ∧ update ⟨z, .right⟩ (y-1) < y') ↔
      z ≠ y-1 ∧ (y' = y ∨ (z = y ∧ y' = y+1)) := by
  simp only [update]
  split_ifs <;> omega

theorem same_left_lower_test (z y y' : ℤ) :
    (y' ≤ update ⟨z, .left⟩ y ∧ update ⟨z, .left⟩ (y-1) < y') ↔
      z ≠ y ∧ (y' = y ∨ (z = y-1 ∧ y' = y-1)) := by
  simp only [update]
  split_ifs <;> omega

theorem arrow_update_eq_self (e : Arrow) (z : ℤ) :
    update e z = z ↔ e.site ≠ z := by
  rcases e with ⟨s, dir⟩
  cases dir <;> simp only [update] <;> split_ifs <;> omega

/-- An upward one-arrow diagonal is lost precisely for an upper source or a
lower interval contraction. These statements include empty lower rows. -/
theorem upArrowTest_diag_right {R : Rates} (a : UpState R n) (z : ℤ) :
    upArrowTest a a ⟨z, .right⟩ ↔
      (∀ i, z ≠ rowInt a.x i) ∧ (∀ j, z ≠ rowInt a.y j) := by
  simp [upArrowTest, arrow_update_eq_self, up_right_lower_test]

theorem upArrowTest_diag_left {R : Rates} (a : UpState R n) (z : ℤ) :
    upArrowTest a a ⟨z, .left⟩ ↔
      (∀ i, z ≠ rowInt a.x i) ∧ (∀ j, z ≠ rowInt a.y j + 1) := by
  simp [upArrowTest, arrow_update_eq_self, up_left_lower_test]

/-- An equal-size one-arrow diagonal is lost precisely for an upper source
or a lower interval contraction, with the opposite index convention. -/
theorem sameArrowTest_diag_right {R : Rates} (a : SameState R n) (z : ℤ) :
    sameArrowTest a a ⟨z, .right⟩ ↔
      (∀ i, z ≠ rowInt a.x i) ∧ (∀ j, z ≠ rowInt a.y j - 1) := by
  simp [sameArrowTest, arrow_update_eq_self, same_right_lower_test]

theorem sameArrowTest_diag_left {R : Rates} (a : SameState R n) (z : ℤ) :
    sameArrowTest a a ⟨z, .left⟩ ↔
      (∀ i, z ≠ rowInt a.x i) ∧ (∀ j, z ≠ rowInt a.y j) := by
  simp [sameArrowTest, arrow_update_eq_self, same_left_lower_test]


section OwnClock

variable {y x : ℕ → ℤ} {i : ℕ}

private theorem up_size_succ (hup : A.sameAbove (d+1) = false) :
    A.size (d+1) = A.size d + 1 := by
  cases A with
  | increasing => rfl
  | alternating => simp [Layout.sameAbove, Layout.size, rowSize] at hup ⊢; omega

private theorem up_left_contact (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) {j : ℕ} (hj : j < A.size d)
    (he : x i = y j) : i = j := by
  have hord := ordered_of_adjacent A (Nat.zero_lt_succ d) h
  have hsz := up_size_succ hup
  simp only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h
  have hleft := (h j hj).1
  have hright := (h j hj).2
  rcases lt_trichotomy i j with hij | hij | hij
  · have hlt := hord i j hij (show j < A.size (d+1) by omega)
    omega
  · exact hij
  · by_cases hij' : i = j+1
    · rw [hij'] at he
      omega
    · have hlt := hord (j+1) i (by omega) hi
      omega

private theorem up_right_contact (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) {j : ℕ} (hj : j < A.size d)
    (he : x i = y j + 1) : i = j+1 := by
  have hord := ordered_of_adjacent A (Nat.zero_lt_succ d) h
  have hsz := up_size_succ hup
  simp only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h
  have hleft := (h j hj).1
  have hright := (h j hj).2
  rcases lt_trichotomy i (j+1) with hij | hij | hij
  · by_cases hij' : i = j
    · rw [hij'] at he
      omega
    · have hlt := hord i j (by omega) (show j < A.size (d+1) by omega)
      omega
  · exact hij
  · have hlt := hord (j+1) i hij hi
    omega

private theorem same_left_contact (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1))
    {j : ℕ} (hj : j < A.size (d+1)) (he : x i = y j) : i = j := by
  have hord := ordered_of_adjacent A (Nat.zero_lt_succ d) h
  simp only [Adjacent, hsame, ite_true] at h
  rcases lt_trichotomy i j with hij | hij | hij
  · have hright := (h (j-1) (by omega)).2 (by omega)
    rw [show j-1+1 = j by omega] at hright
    by_cases hj' : i = j-1
    · rw [hj'] at he
      omega
    · have hlt := hord i (j-1) (by omega) (show j-1 < A.size (d+1) by omega)
      omega
  · exact hij
  · have hleft := (h j hj).1
    have hlt := hord j i hij hi
    omega

private theorem same_right_contact (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1))
    {j : ℕ} (hj : j < A.size (d+1)) (he : x i = y j - 1) : i+1 = j := by
  have hord := ordered_of_adjacent A (Nat.zero_lt_succ d) h
  simp only [Adjacent, hsame, ite_true] at h
  rcases lt_trichotomy (i+1) j with hij | hij | hij
  · have hright := (h (j-1) (by omega)).2 (by omega)
    rw [show j-1+1 = j by omega] at hright
    have hlt := hord i (j-1) (by omega) (show j-1 < A.size (d+1) by omega)
    omega
  · exact hij
  · have hleft := (h j hj).1
    by_cases hj' : i = j
    · rw [hj'] at he
      omega
    · have hlt := hord j i (by omega) hi
      omega

theorem adjacent_up_upper_right_iff (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    Adjacent A (d+1) y (Function.update x i (x i + 1)) ↔
      ∀ j < A.size d, x i ≠ y j := by
  have hidx {j : ℕ} := up_left_contact hup h hi (j := j)
  simp only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h ⊢
  constructor
  · intro hnew j hj he
    have hij := hidx hj he
    have hcontra := (hnew j hj).1
    subst j
    rw [Function.update_self] at hcontra
    omega
  · intro hn j hj
    have hleft := (h j hj).1
    have hright := (h j hj).2
    constructor
    · by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        have hne := hn i hj
        omega
      · rwa [Function.update_of_ne hij]
    · by_cases hij : j+1 = i
      · rw [hij, Function.update_self]
        rw [hij] at hright
        omega
      · rwa [Function.update_of_ne hij]

theorem adjacent_up_upper_left_iff (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    Adjacent A (d+1) y (Function.update x i (x i - 1)) ↔
      ∀ j < A.size d, x i ≠ y j+1 := by
  have hidx {j : ℕ} := up_right_contact hup h hi (j := j)
  simp only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h ⊢
  constructor
  · intro hnew j hj he
    have hij := hidx hj he
    have hcontra := (hnew j hj).2
    rw [← hij, Function.update_self] at hcontra
    omega
  · intro hn j hj
    have hleft := (h j hj).1
    have hright := (h j hj).2
    constructor
    · by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        omega
      · rwa [Function.update_of_ne hij]
    · by_cases hij : j+1 = i
      · rw [hij, Function.update_self]
        rw [hij] at hright
        have hne := hn j hj
        omega
      · rwa [Function.update_of_ne hij]

theorem adjacent_same_upper_right_iff (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    Adjacent A (d+1) y (Function.update x i (x i + 1)) ↔
      ∀ j < A.size (d+1), x i ≠ y j-1 := by
  have hidx {j : ℕ} := same_right_contact hsame h hi (j := j)
  simp only [Adjacent, hsame, ite_true] at h ⊢
  constructor
  · intro hnew j hj he
    have hij := hidx hj he
    have hcontra := (hnew i hi).2 (hij ▸ hj)
    rw [Function.update_self, hij] at hcontra
    omega
  · intro hn j hj
    have hleft := (h j hj).1
    constructor
    · by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        omega
      · rwa [Function.update_of_ne hij]
    · intro hj'
      have hright := (h j hj).2 hj'
      by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        have hne := hn (i+1) hj'
        omega
      · rwa [Function.update_of_ne hij]

theorem adjacent_same_upper_left_iff (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    Adjacent A (d+1) y (Function.update x i (x i - 1)) ↔
      ∀ j < A.size (d+1), x i ≠ y j := by
  have hidx {j : ℕ} := same_left_contact hsame h hi (j := j)
  simp only [Adjacent, hsame, ite_true] at h ⊢
  constructor
  · intro hnew j hj he
    have hij := hidx hj he
    have hcontra := (hnew j hj).1
    subst j
    rw [Function.update_self] at hcontra
    omega
  · intro hn j hj
    have hleft := (h j hj).1
    constructor
    · by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        have hne := hn i hi
        omega
      · rwa [Function.update_of_ne hij]
    · intro hj'
      have hright := (h j hj).2 hj'
      by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        omega
      · rwa [Function.update_of_ne hij]

private theorem appendOwnMove_eq_if_adjacent
    (hi : i < A.size (d+1)) (dir : Direction) :
    appendOwnMove L A (d+1) y x i dir =
      let v := match dir with | .right => x i+1 | .left => x i-1
      let moved := Function.update x i v
      if InLattice L v ∧ Adjacent A (d+1) y moved then moved else x := by
  classical
  simp only [appendOwnMove, hi, true_and, Function.update_self]
  congr 1
  apply propext
  apply and_congr_right
  intro _
  exact and_iff_right_of_imp (ordered_of_adjacent A (Nat.zero_lt_succ d))

/-- At an upward interface the independent upper clock is blocked exactly
at a lower interval contraction, or at an attempt outside the lattice. -/
theorem appendOwnMove_up_right (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    appendOwnMove L A (d+1) y x i .right =
      if InLattice L (x i+1) ∧ (∀ j < A.size d, x i ≠ y j) then
        Function.update x i (x i+1) else x := by
  classical
  rw [appendOwnMove_eq_if_adjacent hi]
  simp only [adjacent_up_upper_right_iff hup h hi]

theorem appendOwnMove_up_left (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    appendOwnMove L A (d+1) y x i .left =
      if InLattice L (x i-1) ∧ (∀ j < A.size d, x i ≠ y j+1) then
        Function.update x i (x i-1) else x := by
  classical
  rw [appendOwnMove_eq_if_adjacent hi]
  simp only [adjacent_up_upper_left_iff hup h hi]

/-- At an equal-size interface the contraction tests follow the reversed
cut convention, while the array still blocks the outward wall attempt. -/
theorem appendOwnMove_same_right (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    appendOwnMove L A (d+1) y x i .right =
      if InLattice L (x i+1) ∧ (∀ j < A.size (d+1), x i ≠ y j-1) then
        Function.update x i (x i+1) else x := by
  classical
  rw [appendOwnMove_eq_if_adjacent hi]
  simp only [adjacent_same_upper_right_iff hsame h hi]

theorem appendOwnMove_same_left (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1)) :
    appendOwnMove L A (d+1) y x i .left =
      if InLattice L (x i-1) ∧ (∀ j < A.size (d+1), x i ≠ y j) then
        Function.update x i (x i-1) else x := by
  classical
  rw [appendOwnMove_eq_if_adjacent hi]
  simp only [adjacent_same_upper_left_iff hsame h hi]

end OwnClock


/-- For an active site, the only possible outward left step is at zero on
the half-line. -/
theorem outside_left_at_wall {z : ℤ} (hz : InLattice L z)
    (hw : ¬ InLattice L (z-1)) : L = .halfLine ∧ z = 0 := by
  cases L
  · unfold InLattice at hz hw
    simp at hz hw
    exact ⟨rfl, by omega⟩
  · exact (hw (Or.inl rfl)).elim

theorem original_left_channel_zero_at_wall {R : Rates} (hR : PositiveRates R) {z : ℤ}
    (hz : InLattice R.lattice z) (hw : ¬ InLattice R.lattice (z-1)) :
    Graphical.channelRate R z .left = 0 := by
  have ⟨hL, hz0⟩ := outside_left_at_wall hz hw
  have hz' : InLattice R.lattice 0 := Or.inr le_rfl
  simp [Graphical.channelRate, hz0, hz', hR.2.2 hL]

theorem same_left_wall_is_contraction {y x : ℕ → ℤ} {i : ℕ}
    (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hi : i < A.size (d+1))
    (hx : InLattice L (x i)) (hy : InLattice L (y i))
    (hw : ¬ InLattice L (x i-1)) : x i = y i := by
  have ⟨hL, hx0⟩ := outside_left_at_wall hx hw
  have hle := by
    simpa only [Adjacent, hsame, ite_true] using h
  have hy0 : 0 ≤ y i := hy.resolve_left (by simp [hL])
  have hb := (hle i hi).1
  omega

/-- The actual graphical arrow at a legal row's active coordinates,
completed by the array's fixed zero padding. -/
def arrowPadded (k : ℕ) (x : ℕ → ℤ) (e : Arrow) : ℕ → ℤ :=
  fun i => if i < k then update e (x i) else 0

section Push

variable {x y : ℕ → ℤ} {j : ℕ}

theorem repair_up_lower_right (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hj : j < A.size d) :
    repair A (d+1) (Function.update y j (y j+1)) x =
      arrowPadded (A.size (d+1)) x ⟨y j+1, .right⟩ := by
  funext i
  by_cases hi : i < A.size (d+1)
  · have hcontact := up_right_contact hup h hi hj
    have hsz := up_size_succ hup
    have hold : ∀ k < A.size d, x k ≤ y k ∧ y k < x (k+1) := by
      simpa only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] using h
    let yp := Function.update y j (y j+1)
    have hmin : (if i < A.size d then min (x i) (yp i) else x i) = x i := by
      split_ifs with hlow
      · apply min_eq_left
        have hb := (hold i hlow).1
        by_cases hij : i = j
        · subst i
          change x j ≤ Function.update y j (y j+1) j
          rw [Function.update_self]
          omega
        · change x i ≤ Function.update y j (y j+1) i
          rwa [Function.update_of_ne hij]
      · rfl
    simp only [arrowPadded, hi, ite_true, repair, hup, Bool.false_eq_true, ite_false,
      Nat.add_sub_cancel]
    change (let v := if i < A.size d then min (x i) (yp i) else x i
      if i = 0 then v else max (yp (i-1)+1) v) = update ⟨y j+1, .right⟩ (x i)
    dsimp only
    rw [hmin]
    by_cases hij : i = j+1
    · subst i
      have hbound := (hold j hj).2
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, yp, Function.update_self, update]
      split_ifs with hc
      · omega
      · exact max_eq_right (by omega)
    · have hne : x i ≠ y j+1 := fun he => hij (hcontact he)
      rw [arrow_update_eq_self ⟨y j+1, .right⟩ (x i) |>.mpr (Ne.symm hne)]
      by_cases hz : i = 0
      · simp only [hz, ite_true]
      · rw [ite_eq_right hz]
        have hp := (hold (i-1) (by omega)).2
        rw [show i-1+1=i by omega] at hp
        have hpred : i-1 ≠ j := by omega
        simp only [yp, Function.update_of_ne hpred]
        exact max_eq_right (by omega)
  · simp only [repair, arrowPadded, hi, ite_false]

theorem repair_up_lower_left (hup : A.sameAbove (d+1) = false)
    (h : Adjacent A (d+1) y x) (hj : j < A.size d)
    (hstrict : ∀ p q, p < q → q < A.size d →
      Function.update y j (y j-1) p < Function.update y j (y j-1) q) :
    repair A (d+1) (Function.update y j (y j-1)) x =
      arrowPadded (A.size (d+1)) x ⟨y j, .left⟩ := by
  funext i
  by_cases hi : i < A.size (d+1)
  · have hcontact := up_left_contact hup h hi hj
    have hsz := up_size_succ hup
    have hold : ∀ k < A.size d, x k ≤ y k ∧ y k < x (k+1) := by
      simpa only [Adjacent, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] using h
    let yp := Function.update y j (y j-1)
    simp only [arrowPadded, hi, ite_true, repair, hup, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
    change (let v := if i < A.size d then min (x i) (yp i) else x i
      if i = 0 then v else max (yp (i-1)+1) v) = update ⟨y j, .left⟩ (x i)
    by_cases hij : i = j
    · subst i
      have hx := (hold j hj).1
      have hmin : (if j < A.size d then min (x j) (yp j) else x j) =
          min (x j) (y j-1) := by simp [hj, yp]
      have hm : min (x j) (y j-1) = update ⟨y j, .left⟩ (x j) := by
        simp only [update]
        split_ifs <;> omega
      simp only [hmin]
      by_cases hz : j = 0
      · rw [ite_eq_left hz, hm]
      · rw [ite_eq_right hz, max_eq_right, hm]
        apply le_min
        · have hp := (hold (j-1) (by omega)).2
          rw [show j-1+1=j by omega] at hp
          change Function.update y j (y j-1) (j-1) + 1 ≤ x j
          rw [Function.update_of_ne (show j-1 ≠ j by omega)]
          omega
        · have hn := hstrict (j-1) j (by omega) hj
          rw [Function.update_self] at hn
          change Function.update y j (y j-1) (j-1) + 1 ≤ y j - 1
          omega
    · have hx : x i ≠ y j := fun he => hij (hcontact he)
      rw [arrow_update_eq_self ⟨y j, .left⟩ (x i) |>.mpr (Ne.symm hx)]
      have hmin : (if i < A.size d then min (x i) (yp i) else x i) = x i := by
        split_ifs with hlow
        · change min (x i) (Function.update y j (y j-1) i) = x i
          rw [Function.update_of_ne hij]
          exact min_eq_left (hold i hlow).1
        · rfl
      simp only [hmin]
      by_cases hz : i = 0
      · simp only [hz, ite_true]
      · rw [ite_eq_right hz]
        have hp := (hold (i-1) (by omega)).2
        rw [show i-1+1=i by omega] at hp
        change max (Function.update y j (y j-1) (i-1) + 1) (x i) = x i
        apply max_eq_right
        by_cases hpred : i-1=j
        · rw [hpred, Function.update_self]
          rw [hpred] at hp
          omega
        · rw [Function.update_of_ne hpred]
          omega
  · simp only [repair, arrowPadded, hi, ite_false]

theorem repair_same_lower_right (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hj : j < A.size (d+1)) :
    repair A (d+1) (Function.update y j (y j+1)) x =
      arrowPadded (A.size (d+1)) x ⟨y j, .right⟩ := by
  funext i
  by_cases hi : i < A.size (d+1)
  · have hcontact := same_left_contact hsame h hi hj
    have hold : ∀ k, k < A.size (d+1) →
        y k ≤ x k ∧ (k+1 < A.size (d+1) → x k < y (k+1)) := by
      simpa only [Adjacent, hsame, ite_true] using h
    let yp := Function.update y j (y j+1)
    have hmin : (if i+1 < A.size (d+1) then min (x i) (yp (i+1)-1) else x i) = x i := by
      split_ifs with hn
      · apply min_eq_left
        have ho := (hold i hi).2 hn
        change x i ≤ Function.update y j (y j+1) (i+1) - 1
        by_cases hij : i+1=j
        · rw [hij, Function.update_self]
          rw [hij] at ho
          omega
        · rw [Function.update_of_ne hij]
          omega
      · rfl
    simp only [repair, arrowPadded, hi, ite_true, hsame]
    change max (yp i) (if i+1 < A.size (d+1) then min (x i) (yp (i+1)-1) else x i) = _
    rw [hmin]
    have hx := (hold i hi).1
    by_cases hij : i = j
    · subst i
      simp only [yp, Function.update_self, update]
      split_ifs <;> omega
    · have hxne : x i ≠ y j := fun he => hij (hcontact he)
      rw [arrow_update_eq_self ⟨y j, .right⟩ (x i) |>.mpr (Ne.symm hxne)]
      change max (Function.update y j (y j+1) i) (x i) = x i
      rw [Function.update_of_ne hij]
      exact max_eq_right hx
  · simp only [repair, arrowPadded, hi, ite_false]

theorem repair_same_lower_left (hsame : A.sameAbove (d+1) = true)
    (h : Adjacent A (d+1) y x) (hj : j < A.size (d+1))
    (hstrict : ∀ p q, p < q → q < A.size (d+1) →
      Function.update y j (y j-1) p < Function.update y j (y j-1) q) :
    repair A (d+1) (Function.update y j (y j-1)) x =
      arrowPadded (A.size (d+1)) x ⟨y j-1, .left⟩ := by
  funext i
  by_cases hi : i < A.size (d+1)
  · have hcontact := same_right_contact hsame h hi hj
    have hold : ∀ k, k < A.size (d+1) →
        y k ≤ x k ∧ (k+1 < A.size (d+1) → x k < y (k+1)) := by
      simpa only [Adjacent, hsame, ite_true] using h
    let yp := Function.update y j (y j-1)
    simp only [repair, arrowPadded, hi, ite_true, hsame]
    change max (yp i) (if i+1 < A.size (d+1) then min (x i) (yp (i+1)-1) else x i) = _
    by_cases hij : i+1=j
    · have hi' : i+1 < A.size (d+1) := hij ▸ hj
      have hnot : i ≠ j := by omega
      have ho := (hold i hi).2 hi'
      rw [hij] at ho
      have hn := hstrict i j (by omega) hj
      rw [Function.update_of_ne hnot, Function.update_self] at hn
      have hx := (hold i hi).1
      simp only [hij, yp, Function.update_of_ne hnot, Function.update_self,
        update]
      split_ifs <;> omega
    · have hxne : x i ≠ y j-1 := fun he => hij (hcontact he)
      rw [arrow_update_eq_self ⟨y j-1, .left⟩ (x i) |>.mpr (Ne.symm hxne)]
      have hmin : (if i+1 < A.size (d+1) then min (x i) (yp (i+1)-1) else x i) = x i := by
        split_ifs with hn
        · apply min_eq_left
          have ho := (hold i hi).2 hn
          change x i ≤ Function.update y j (y j-1) (i+1) - 1
          rw [Function.update_of_ne hij]
          omega
        · rfl
      rw [hmin]
      apply max_eq_right
      have hx := (hold i hi).1
      by_cases he : i = j
      · subst i
        change Function.update y j (y j-1) j ≤ x j
        rw [Function.update_self]
        omega
      · change Function.update y j (y j-1) i ≤ x i
        rwa [Function.update_of_ne he]
  · simp only [repair, arrowPadded, hi, ite_false]

end Push


/-- Signed displacements used by one physical jump. -/
def arrowStep : Direction → ℤ
  | .right => 1
  | .left => -1

/-- The upward mixed cut contracts at y on a right arrow and y+1 on a left arrow. -/
def upContractionOffset : Direction → ℤ
  | .right => 0
  | .left => 1

/-- The equal-size mixed cut contracts at y-1 on a right arrow and y on a left arrow. -/
def sameContractionOffset : Direction → ℤ
  | .right => -1
  | .left => 0

private theorem eq_of_active_eq {k : ℕ} (a b : CanonicalRow L k)
    (he : ∀ j < k, a.val j = b.val j) : a = b := by
  apply Subtype.ext
  funext j
  by_cases hj : j < k
  · exact he j hj
  · rw [a.prop.2 j (Nat.le_of_not_lt hj), b.prop.2 j (Nat.le_of_not_lt hj)]

private theorem active_index_injective {k : ℕ} (a : CanonicalRow L k)
    {i j : ℕ} (hi : i < k) (hj : j < k) (he : a.val i = a.val j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((a.prop.1.2 i j hij hj).ne he)
  · exact hij
  · exact False.elim ((a.prop.1.2 j i hij hi).ne he.symm)

/-- A graphical arrow either leaves the whole lower row fixed away from
contractions, or changes the unique active coordinate at its expanding cut. -/
def LowerArrowOutcome {k : ℕ} (a b : CanonicalRow L k) (e : Arrow) (offset : ℤ) : Prop :=
  (b = a ∧ ∀ j < k, e.site ≠ a.val j + offset) ∨
    ∃ j < k, e.site = a.val j + offset + arrowStep e.direction ∧
      b.val = Function.update a.val j (a.val j + arrowStep e.direction)

private theorem lowerArrowOutcome_iff {k : ℕ} (a b : CanonicalRow L k) (e : Arrow) (offset : ℤ) :
    LowerArrowOutcome a b e offset ↔
      ∀ j < k, e.site ≠ a.val j + offset ∧
        (b.val j = a.val j ∨ (e.site = a.val j + offset + arrowStep e.direction ∧
          b.val j = a.val j + arrowStep e.direction)) := by
  have hstep : arrowStep e.direction ≠ 0 := by cases e.direction <;> decide
  constructor
  · rintro (⟨rfl, hc⟩ | ⟨i, hi, hs, hu⟩) j hj
    · exact ⟨hc j hj, Or.inl rfl⟩
    have htarget : b.val i = a.val i + arrowStep e.direction := by
      rw [hu, Function.update_self]
    have hnc : e.site ≠ a.val j + offset := by
      intro hjc
      have hne : j ≠ i := by intro h; subst j; omega
      have hjb : b.val j = a.val j := by rw [hu, Function.update_of_ne hne]
      have heq : b.val i = b.val j := by omega
      exact hne (active_index_injective b hi hj heq).symm
    refine ⟨hnc, ?_⟩
    by_cases he : j = i
    · subst j
      exact Or.inr ⟨hs, htarget⟩
    · exact Or.inl (by rw [hu, Function.update_of_ne he])
  · intro h
    by_cases hfix : ∀ j < k, b.val j = a.val j
    · exact Or.inl ⟨eq_of_active_eq b a hfix, fun j hj => (h j hj).1⟩
    · push Not at hfix
      obtain ⟨i, hi, hd⟩ := hfix
      obtain ⟨hs, htarget⟩ := (h i hi).2.resolve_left hd
      refine Or.inr ⟨i,hi,hs,?_⟩
      funext j
      by_cases he : j = i
      · subst j
        rw [Function.update_self]
        exact htarget
      · rw [Function.update_of_ne he]
        by_cases hj : j < k
        · rcases (h j hj).2 with hfixed | ⟨hs', _⟩
          · exact hfixed
          · have heq : a.val j = a.val i := by omega
            exact (he (active_index_injective a hj hi heq)).elim
        · rw [a.prop.2 j (Nat.le_of_not_lt hj), b.prop.2 j (Nat.le_of_not_lt hj)]

private theorem arrowPadded_iff {m k : ℕ} (h : m = k)
    (a b : CanonicalRow L m) (e : Arrow) :
    (∀ i : Fin k, update e (rowInt (rowEquiv h a) i) = rowInt (rowEquiv h b) i) ↔
      b.val = arrowPadded m a.val e := by
  constructor
  · intro he
    funext i
    by_cases hi : i < m
    · simp only [arrowPadded, hi, ite_true]
      simpa only [rowEquiv_apply_int] using (he (⟨i, h ▸ hi⟩ : Fin k)).symm
    · simp [arrowPadded, hi, b.prop.2 i (Nat.le_of_not_lt hi)]
  · intro he i
    simp only [rowEquiv_apply_int, he, arrowPadded, show i.val < m from h.symm ▸ i.isLt, ite_true]

/-- Forward and backward cuts for the upward adjacency as a single explicit
one-arrow statement on the projected array carrier. -/
theorem upArrowTest_projected (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow) :
    upArrowTest (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) e ↔
      b.val.2.val = arrowPadded (A.size (d+1)) a.val.2.val e ∧
        LowerArrowOutcome a.val.1 b.val.1 e (upContractionOffset e.direction) := by
  rw [upArrowTest, upEquiv_x, upEquiv_x, upEquiv_y, upEquiv_y, arrowPadded_iff hx,
    lowerArrowOutcome_iff]
  apply and_congr_right
  intro _
  rcases e with ⟨z, dir⟩
  have hc (j : ℕ) :
      (update ⟨z, dir⟩ (a.val.1.val j) ≤ b.val.1.val j ∧
        b.val.1.val j < update ⟨z, dir⟩ (a.val.1.val j+1)) ↔
      (z ≠ a.val.1.val j + upContractionOffset dir ∧
        (b.val.1.val j = a.val.1.val j ∨
          z = a.val.1.val j+upContractionOffset dir+arrowStep dir ∧
            b.val.1.val j = a.val.1.val j+arrowStep dir)) := by
    cases dir with
    | right => simpa [upContractionOffset, arrowStep] using
        up_right_lower_test z (a.val.1.val j) (b.val.1.val j)
    | left =>
      simpa [upContractionOffset, arrowStep, sub_eq_add_neg] using
        up_left_lower_test z (a.val.1.val j) (b.val.1.val j)
  simp only [rowEquiv_apply_int, hc]
  exact ⟨fun h j hj => h (⟨j, hy ▸ hj⟩ : Fin n), fun h j => h j.val (hy.symm ▸ j.isLt)⟩

/-- Forward and backward cuts for the equal-size adjacency on the same
exact projected array carrier. -/
theorem sameArrowTest_projected (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow) :
    sameArrowTest (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) e ↔
      b.val.2.val = arrowPadded (A.size (d+1)) a.val.2.val e ∧
        LowerArrowOutcome a.val.1 b.val.1 e (sameContractionOffset e.direction) := by
  rw [sameArrowTest, sameEquiv_x, sameEquiv_x, sameEquiv_y, sameEquiv_y, arrowPadded_iff hx,
    lowerArrowOutcome_iff]
  apply and_congr_right
  intro _
  rcases e with ⟨z, dir⟩
  have hc (j : ℕ) :
      (b.val.1.val j ≤ update ⟨z, dir⟩ (a.val.1.val j) ∧
        update ⟨z, dir⟩ (a.val.1.val j-1) < b.val.1.val j) ↔
      (z ≠ a.val.1.val j + sameContractionOffset dir ∧
        (b.val.1.val j = a.val.1.val j ∨
          z = a.val.1.val j+sameContractionOffset dir+arrowStep dir ∧
            b.val.1.val j = a.val.1.val j+arrowStep dir)) := by
    cases dir with
    | right =>
      simpa [sameContractionOffset, arrowStep, sub_eq_add_neg] using
        same_right_lower_test z (a.val.1.val j) (b.val.1.val j)
    | left =>
      simpa [sameContractionOffset, arrowStep, sub_eq_add_neg] using
        same_left_lower_test z (a.val.1.val j) (b.val.1.val j)
  simp only [rowEquiv_apply_int, hc]
  exact ⟨fun h j hj => h (⟨j, hy ▸ hj⟩ : Fin n), fun h j => h j.val (hy.symm ▸ j.isLt)⟩


/-- The moved lower row determines exactly the repair transport in the upward
generator. The signed arrow site is the expanding, rather than contracting,
cut for that lower move. -/
theorem upArrowTest_projected_lower_move (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow)
    (hne : b.val.1 ≠ a.val.1) :
    upArrowTest (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) e ↔
      b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val ∧
        ∃ j < A.size d, e.site = a.val.1.val j + upContractionOffset e.direction +
          arrowStep e.direction ∧ b.val.1.val =
            Function.update a.val.1.val j (a.val.1.val j + arrowStep e.direction) := by
  rw [upArrowTest_projected]
  let updated := ∃ j < A.size d, e.site = a.val.1.val j + upContractionOffset e.direction +
    arrowStep e.direction ∧ b.val.1.val =
      Function.update a.val.1.val j (a.val.1.val j + arrowStep e.direction)
  have hcase : LowerArrowOutcome a.val.1 b.val.1 e (upContractionOffset e.direction) ↔ updated := by
    simp only [LowerArrowOutcome, hne, false_and, false_or, updated]
  rw [hcase]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  all_goals
    have hrepaired : repair A (d+1) b.val.1.val a.val.2.val =
        arrowPadded (A.size (d+1)) a.val.2.val e := by
      obtain ⟨j,hj,hsite,hrow⟩ := h.2
      rcases e with ⟨z,dir⟩
      cases dir
      ·
        simp [upContractionOffset, arrowStep] at hsite hrow
        rw [hrow, hsite]
        exact repair_up_lower_right hup a.prop hj
      ·
        have hz : z = a.val.1.val j := by
          simpa [upContractionOffset, arrowStep] using hsite
        simp only [arrowStep, ← sub_eq_add_neg] at hrow
        rw [hrow, hz]
        apply repair_up_lower_left hup a.prop hj
        intro i l hil hl
        rw [← hrow]
        exact b.val.1.prop.1.2 i l hil hl
  · exact h.1.trans hrepaired.symm
  · exact h.1.trans hrepaired

/-- A changed lower row in the equal-size event transports the upper row by the
same repair operation, with the opposite cut convention. -/
theorem sameArrowTest_projected_lower_move (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow)
    (hne : b.val.1 ≠ a.val.1) :
    sameArrowTest (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) e ↔
      b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val ∧
        ∃ j < A.size d, e.site = a.val.1.val j + sameContractionOffset e.direction +
          arrowStep e.direction ∧ b.val.1.val =
            Function.update a.val.1.val j (a.val.1.val j + arrowStep e.direction) := by
  rw [sameArrowTest_projected]
  let updated := ∃ j < A.size d, e.site = a.val.1.val j + sameContractionOffset e.direction +
    arrowStep e.direction ∧ b.val.1.val =
      Function.update a.val.1.val j (a.val.1.val j + arrowStep e.direction)
  have hcase : LowerArrowOutcome a.val.1 b.val.1 e (sameContractionOffset e.direction) ↔ updated := by
    simp only [LowerArrowOutcome, hne, false_and, false_or, updated]
  rw [hcase]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  all_goals
    have hrepaired : repair A (d+1) b.val.1.val a.val.2.val =
        arrowPadded (A.size (d+1)) a.val.2.val e := by
      obtain ⟨j,hj,hsite,hrow⟩ := h.2
      have hj' : j < A.size (d+1) := (hy.trans hx.symm) ▸ hj
      rcases e with ⟨z,dir⟩
      cases dir
      ·
        have hz : z = a.val.1.val j := by simpa [sameContractionOffset, arrowStep] using hsite
        simp only [arrowStep] at hrow
        rw [hrow, hz]
        exact repair_same_lower_right hsame a.prop hj'
      ·
        have hz : z = a.val.1.val j-1 := by
          simpa [sameContractionOffset, arrowStep, sub_eq_add_neg] using hsite
        simp only [arrowStep, ← sub_eq_add_neg] at hrow
        rw [hrow, hz]
        apply repair_same_lower_left hsame a.prop hj'
        intro i l hil hl
        rw [← hrow]
        exact b.val.1.prop.1.2 i l hil ((hx.trans hy.symm) ▸ hl)
  · exact h.1.trans hrepaired.symm
  · exact h.1.trans hrepaired


private theorem arrowPadded_eq_updateAt {k : ℕ} (x : CanonicalRow L k) (e : Arrow)
    {i : ℕ} (hi : i < k) (hsite : e.site = x.val i) :
    arrowPadded k x.val e =
      Function.update x.val i (x.val i + arrowStep e.direction) := by
  funext j
  by_cases hji : j=i
  · subst j
    rw [Function.update_self]
    simp only [arrowPadded, hi, ite_true]
    rcases e with ⟨z,dir⟩
    change z = x.val i at hsite
    subst z
    cases dir <;> simp [update, arrowStep, sub_eq_add_neg]
  · rw [Function.update_of_ne hji]
    by_cases hj : j<k
    · simp only [arrowPadded, hj, ite_true]
      apply (arrow_update_eq_self e (x.val j)).mpr
      intro h
      apply hji
      apply active_index_injective x hj hi
      exact h.symm.trans hsite
    · simp [arrowPadded, hj, x.prop.2 j (Nat.le_of_not_lt hj)]

private theorem exists_arrow_source_of_ne {k : ℕ} {x b : CanonicalRow L k} {e : Arrow}
    (hneq : b ≠ x) (hrow : b.val = arrowPadded k x.val e) :
    ∃ i < k, e.site = x.val i := by
  by_contra h
  push Not at h
  apply hneq
  apply eq_of_active_eq
  intro i hi
  rw [hrow]
  simp only [arrowPadded, hi, ite_true]
  exact (arrow_update_eq_self e _).mpr (h i hi)

private theorem fixedLower_arrowPadded_iff
    (a b : ProjectedState (L := L) (A := A) (d := d)) (e : Arrow)
    (hlo : b.val.1 = a.val.1) (hne : b.val.2 ≠ a.val.2) :
    b.val.2.val = arrowPadded (A.size (d+1)) a.val.2.val e ↔
      ∃ i < A.size (d+1), e.site = a.val.2.val i ∧
        b.val.2.val = appendOwnMove L A (d+1) a.val.1.val a.val.2.val i e.direction := by
  constructor
  · intro hrow
    obtain ⟨i,hi,hs⟩ := exists_arrow_source_of_ne hne hrow
    refine ⟨i,hi,hs,?_⟩
    have hp := hrow.trans (arrowPadded_eq_updateAt _ _ hi hs)
    have hlegal : Adjacent A (d+1) a.val.1.val b.val.2.val := by
      have hb := b.prop
      change Adjacent A (d+1) b.val.1.val b.val.2.val at hb
      simpa only [hlo] using hb
    have hx := b.val.2.prop.1.1 i hi
    rw [hp, Function.update_self] at hx
    rw [hp] at hlegal
    cases hd : e.direction
    · simp only [hd, arrowStep] at hp hlegal hx
      rw [appendOwnMove_eq_if_adjacent hi, ite_eq_left ⟨hx, hlegal⟩]
      exact hp
    · simp only [hd, arrowStep, ← sub_eq_add_neg] at hp hlegal hx
      rw [appendOwnMove_eq_if_adjacent hi, ite_eq_left ⟨hx, hlegal⟩]
      exact hp
  · rintro ⟨i,hi,hs,hm⟩
    rw [arrowPadded_eq_updateAt _ _ hi hs]
    have ha (v : ℤ) :
        b.val.2.val = (if InLattice L v ∧ Adjacent A (d+1) a.val.1.val
              (Function.update a.val.2.val i v) then Function.update a.val.2.val i v
            else a.val.2.val) → b.val.2.val = Function.update a.val.2.val i v := by
      split_ifs with h
      · exact id
      · intro he
        exact (hne (Subtype.ext he)).elim
    rw [appendOwnMove_eq_if_adjacent hi] at hm
    cases hd : e.direction
    · simp only [hd] at hm
      exact ha _ hm
    · simp only [hd] at hm
      simpa only [arrowStep, ← sub_eq_add_neg] using ha _ hm

/-- For distinct upper endpoints and unchanged lower row in an upward
interface, live one-arrow events are exactly the array's own upper moves. -/
theorem upArrowTest_projected_own_move (R : Rates) (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow)
    (hlo : b.val.1 = a.val.1) (hne : b.val.2 ≠ a.val.2) :
    upArrowTest (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) e ↔
      ∃ i < A.size (d+1), e.site = a.val.2.val i ∧
        b.val.2.val = appendOwnMove R.lattice A (d+1) a.val.1.val a.val.2.val i e.direction := by
  rw [upArrowTest_projected]
  refine ⟨fun h => (fixedLower_arrowPadded_iff a b e hlo hne).mp h.1, ?_⟩
  rintro ⟨i, hi, hs, hown⟩
  have hrow := (fixedLower_arrowPadded_iff a b e hlo hne).mpr ⟨i,hi,hs,hown⟩
  refine ⟨hrow, Or.inl ⟨hlo, ?_⟩⟩
  have hlegal := b.prop
  change Adjacent A (d+1) b.val.1.val b.val.2.val at hlegal
  rw [hlo, hrow, arrowPadded_eq_updateAt _ _ hi hs] at hlegal
  cases hd : e.direction
  · simp only [hd, arrowStep] at hlegal
    simpa only [hs, upContractionOffset, add_zero] using
      (adjacent_up_upper_right_iff hup a.prop hi).mp hlegal
  · simp only [hd, arrowStep, ← sub_eq_add_neg] at hlegal
    simpa only [hs, upContractionOffset] using
      (adjacent_up_upper_left_iff hup a.prop hi).mp hlegal

/-- The same own-clock converse for the alternating equal-size interface. -/
theorem sameArrowTest_projected_own_move (R : Rates) (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (e : Arrow)
    (hlo : b.val.1 = a.val.1) (hne : b.val.2 ≠ a.val.2) :
    sameArrowTest (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) e ↔
      ∃ i < A.size (d+1), e.site = a.val.2.val i ∧
        b.val.2.val = appendOwnMove R.lattice A (d+1) a.val.1.val a.val.2.val i e.direction := by
  rw [sameArrowTest_projected]
  refine ⟨fun h => (fixedLower_arrowPadded_iff a b e hlo hne).mp h.1, ?_⟩
  rintro ⟨i, hi, hs, hown⟩
  have hrow := (fixedLower_arrowPadded_iff a b e hlo hne).mpr ⟨i,hi,hs,hown⟩
  refine ⟨hrow, Or.inl ⟨hlo, ?_⟩⟩
  have hlegal := b.prop
  change Adjacent A (d+1) b.val.1.val b.val.2.val at hlegal
  rw [hlo, hrow, arrowPadded_eq_updateAt _ _ hi hs] at hlegal
  cases hd : e.direction
  · simp only [hd, arrowStep] at hlegal
    intro j hj
    simpa only [hs, sameContractionOffset, ← sub_eq_add_neg] using
      (adjacent_same_upper_right_iff hsame a.prop hi).mp hlegal j ((hy.trans hx.symm) ▸ hj)
  · simp only [hd, arrowStep, ← sub_eq_add_neg] at hlegal
    intro j hj
    simpa only [hs, sameContractionOffset, add_zero] using
      (adjacent_same_upper_left_iff hsame a.prop hi).mp hlegal j ((hy.trans hx.symm) ▸ hj)


section OwnSum

open scoped BigOperators

theorem appendOwnGenerator_eq_active_sum (R : Rates) (y x x' : ℕ → ℤ) :
    appendOwnGenerator L A d R y x x' =
      ∑ i : Fin (A.size (d+1)), ∑ dir : Direction,
        (match dir with | .right => R.birth (x i.val) | .left => R.death (x i.val)) *
          (DetStructures.delta (appendOwnMove L A (d+1) y x i.val dir) x' -
            DetStructures.delta x x') := by
  classical
  let f (c : Fin (A.size (d+1)) × Direction) : ℝ :=
    (match c.2 with | .right => R.birth (x c.1.val) | .left => R.death (x c.1.val)) *
      (DetStructures.delta (appendOwnMove L A (d+1) y x c.1.val c.2) x' -
        DetStructures.delta x x')
  change _ = ∑ i, ∑ dir, f (i,dir)
  rw [← Fintype.sum_prod_type f]
  unfold appendOwnGenerator
  symm
  let e (c : Fin (A.size (d+1)) × Direction) : Fin (d+2) × Direction :=
    (Fin.castLE (size_le_succ A (d+1)) c.1, c.2)
  have hinj : Function.Injective e := fun a b h =>
    Prod.ext (Fin.ext (congrArg (fun p : Fin (d+2) × Direction => p.1.val) h))
      (congrArg (fun p : Fin (d+2) × Direction => p.2) h)
  apply Fintype.sum_of_injective e hinj
  · intro c hc
    have hi : ¬ c.1.val < A.size (d+1) := by
      intro hi
      exact hc ⟨(⟨c.1.val,hi⟩,c.2),Prod.ext (Fin.ext rfl) rfl⟩
    simp [hi]
  · intro c
    simp only [e, f, Fin.val_castLE, c.1.isLt, ite_true]
    cases c.2 <;> rfl

theorem appendOwnGenerator_offdiag_eq_active_sum (R : Rates) (y x x' : ℕ → ℤ)
    (h : x ≠ x') :
    appendOwnGenerator L A d R y x x' =
      ∑ i : Fin (A.size (d+1)), ∑ dir : Direction,
        (match dir with | .right => R.birth (x i.val) | .left => R.death (x i.val)) *
          (if appendOwnMove L A (d+1) y x i.val dir = x' then 1 else 0) := by
  simp only [appendOwnGenerator_eq_active_sum, DetStructures.delta, h, ite_false, sub_zero]

theorem appendOwnGenerator_diag_eq_active_sum (R : Rates) (y x : ℕ → ℤ) :
    appendOwnGenerator L A d R y x x =
      -∑ i : Fin (A.size (d+1)), ∑ dir : Direction,
        if appendOwnMove L A (d+1) y x i.val dir = x then 0
        else match dir with | .right => R.birth (x i.val) | .left => R.death (x i.val) := by
  classical
  rw [appendOwnGenerator_eq_active_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro dir _
  simp only [DetStructures.delta, ite_true]
  split_ifs <;> ring

end OwnSum


section OwnRates

open scoped BigOperators

private theorem step_right_live {x : ℤ} (hx : InLattice L x) :
    InLattice L (x+1) := by
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

private theorem if_guard_update_rate (x : ℕ → ℤ) (i : ℕ) (v : ℤ) (w : ℝ)
    (p : Prop) [Decidable p] (hv : v ≠ x i) :
    (if (if p then Function.update x i v else x) = x then 0 else w) =
      if p then w else 0 := by
  have hn : Function.update x i v ≠ x := by
    intro h
    apply hv
    simpa only [Function.update_self] using congrFun h i
  by_cases h : p <;> simp [h, hn]

private theorem same_size_next (hsame : A.sameAbove (d+1) = true) :
    A.size (d+1) = A.size d := by
  cases A with
  | increasing => simp [Layout.sameAbove] at hsame
  | alternating => simp [Layout.sameAbove, Layout.size, rowSize] at hsame ⊢; omega

/-- The original upper row loses precisely the active rates at its own
uncontracted sites, including the original zero death rate at the wall. -/
theorem appendOwnGenerator_diag_up (R : Rates) (hR : PositiveRates R)
    (hup : A.sameAbove (d+1) = false)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    appendOwnGenerator R.lattice A d R a.val.1.val a.val.2.val a.val.2.val =
      -∑ i : Fin (A.size (d+1)), ∑ dir : Direction,
        if ∀ j < A.size d, a.val.2.val i.val ≠ a.val.1.val j + upContractionOffset dir then
          Graphical.channelRate R (a.val.2.val i.val) dir else 0 := by
  rw [appendOwnGenerator_diag_eq_active_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro dir _
  let x := a.val.2.val i.val
  have hx : InLattice R.lattice x := a.val.2.prop.1.1 i.val i.isLt
  cases dir
  · rw [appendOwnMove_up_right hup a.prop i.isLt]
    have hd : a.val.2.val i.val + 1 ≠ a.val.2.val i.val := by omega
    let p := InLattice R.lattice (x+1) ∧ ∀ j < A.size d, x ≠ a.val.1.val j
    change (if (if p then Function.update a.val.2.val i.val (x+1) else a.val.2.val) =
      a.val.2.val then 0 else R.birth x) =
      if ∀ j < A.size d, x ≠ a.val.1.val j + upContractionOffset .right then
        Graphical.channelRate R x .right else 0
    have hw := step_right_live hx
    calc
      _ = (if p then R.birth x else 0) := if_guard_update_rate _ _ _ _ _ hd
      _ = _ := by simp [Graphical.channelRate, hx, hw, upContractionOffset, p]
  · rw [appendOwnMove_up_left hup a.prop i.isLt]
    have hd : a.val.2.val i.val - 1 ≠ a.val.2.val i.val := by omega
    let p := InLattice R.lattice (x-1) ∧ ∀ j < A.size d, x ≠ a.val.1.val j + 1
    change (if (if p then Function.update a.val.2.val i.val (x-1) else a.val.2.val) =
      a.val.2.val then 0 else R.death x) =
      if ∀ j < A.size d, x ≠ a.val.1.val j + upContractionOffset .left then
        Graphical.channelRate R x .left else 0
    calc
      _ = (if p then R.death x else 0) := if_guard_update_rate _ _ _ _ _ hd
      _ = _ := by
        by_cases hw : InLattice R.lattice (x-1)
        · simp [Graphical.channelRate, hx, hw, upContractionOffset, p]
        · have hz : R.death x = 0 := by
            simpa only [Graphical.channelRate, hx, ite_true] using original_left_channel_zero_at_wall hR hx hw
          simp [Graphical.channelRate, hw, hz, p]

/-- At the equal-size interface the outward upper wall attempt is one of
the contractions. The signed clock diagonal therefore still uses the
literal dual site rates. -/
theorem appendOwnGenerator_diag_same (R : Rates)
    (hsame : A.sameAbove (d+1) = true)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    appendOwnGenerator R.lattice A d (dualRates R) a.val.1.val a.val.2.val a.val.2.val =
      -∑ i : Fin (A.size (d+1)), ∑ dir : Direction,
        if ∀ j < A.size d, a.val.2.val i.val ≠ a.val.1.val j + sameContractionOffset dir then
          Graphical.channelRate (dualRates R) (a.val.2.val i.val) dir else 0 := by
  rw [appendOwnGenerator_diag_eq_active_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro dir _
  let x := a.val.2.val i.val
  have hx : InLattice R.lattice x := a.val.2.prop.1.1 i.val i.isLt
  have hl : InLattice (dualRates R).lattice x := hx
  have hsize := same_size_next hsame
  cases dir
  · rw [appendOwnMove_same_right hsame a.prop i.isLt]
    have hd : a.val.2.val i.val + 1 ≠ a.val.2.val i.val := by omega
    let p := InLattice R.lattice (x+1) ∧ ∀ j < A.size (d+1), x ≠ a.val.1.val j - 1
    change (if (if p then Function.update a.val.2.val i.val (x+1) else a.val.2.val) =
      a.val.2.val then 0 else (dualRates R).birth x) =
      if ∀ j < A.size d, x ≠ a.val.1.val j + sameContractionOffset .right then
        Graphical.channelRate (dualRates R) x .right else 0
    have hw := step_right_live hx
    calc
      _ = (if p then (dualRates R).birth x else 0) := if_guard_update_rate _ _ _ _ _ hd
      _ = _ := by
        simp [Graphical.channelRate, hl, hw, sameContractionOffset, ← sub_eq_add_neg, hsize, p]
  · rw [appendOwnMove_same_left hsame a.prop i.isLt]
    have hd : a.val.2.val i.val - 1 ≠ a.val.2.val i.val := by omega
    let p := InLattice R.lattice (x-1) ∧ ∀ j < A.size (d+1), x ≠ a.val.1.val j
    change (if (if p then Function.update a.val.2.val i.val (x-1) else a.val.2.val) =
      a.val.2.val then 0 else (dualRates R).death x) =
      if ∀ j < A.size d, x ≠ a.val.1.val j + sameContractionOffset .left then
        Graphical.channelRate (dualRates R) x .left else 0
    calc
      _ = (if p then (dualRates R).death x else 0) := if_guard_update_rate _ _ _ _ _ hd
      _ = _ := by
        by_cases hw : InLattice R.lattice (x-1)
        · simp [Graphical.channelRate, hl, hw, sameContractionOffset, hsize, p]
        · have hi : i.val < A.size d := hsize ▸ i.isLt
          have hy : InLattice R.lattice (a.val.1.val i.val) := a.val.1.prop.1.1 i.val hi
          have he := same_left_wall_is_contraction hsame a.prop i.isLt hx hy hw
          have hn : ¬ ∀ j < A.size d, x ≠ a.val.1.val j := fun h => h i.val hi he
          simp [hw, sameContractionOffset, hn, p]

end OwnRates

end KM.GeneralGibbs.AdjacentGeometry
