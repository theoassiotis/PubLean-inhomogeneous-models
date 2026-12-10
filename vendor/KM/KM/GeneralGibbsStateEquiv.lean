module

public import KM.GeneralGibbsBoundedPaths

/-! The Gibbs state carriers and the actual legal path carrier agree
through padding the inactive coordinates by zero. -/

@[expose] public section

noncomputable section

namespace KM.GeneralGibbs

attribute [local instance] Classical.propDecidable

private theorem size_le_depth (A : Layout) {l d : ℕ} (hl : l < d) : A.size l ≤ d := by
  cases A <;> simp [Layout.size, rowSize] <;> omega

private theorem atCoord_apply {d : ℕ} (a : Grid d) (l i : Fin d) :
    atCoord a l.val i.val = a l i := by simp [atCoord, l.isLt, i.isLt]

def padRow {L : Lattice} {k : ℕ} (x : Chamber L k) (i : ℕ) : ℤ :=
  if hi : i < k then (x.val ⟨i, hi⟩).val else 0

private theorem padRow_apply {L : Lattice} {k : ℕ} (x : Chamber L k) (i : Fin k) :
    padRow x i.val = (x.val i).val := by simp [padRow, i.isLt]

private theorem adjacent_up_iff {L : Lattice} {A : Layout} {l k : ℕ}
    (hs : A.sameAbove l = false) (hlo : A.size (l-1) = k)
    (y : Chamber L k) (x : Chamber L (k+1)) :
    Adjacent A l (padRow y) (padRow x) ↔ InterlacesUp y x := by
  simp only [Adjacent, hs, Bool.false_eq_true, ite_false, hlo, InterlacesUp]
  constructor
  · intro h i
    have hh := h i.val i.isLt
    change padRow x i.castSucc.val ≤ padRow y i.val ∧
      padRow y i.val < padRow x i.succ.val at hh
    simp only [padRow_apply] at hh
    exact hh
  · intro h i hi
    let j : Fin k := ⟨i, hi⟩
    change padRow x j.castSucc.val ≤ padRow y j.val ∧
      padRow y j.val < padRow x j.succ.val
    rw [padRow_apply, padRow_apply, padRow_apply]
    exact h j

private theorem adjacent_same_iff {L : Lattice} {A : Layout} {l k : ℕ}
    (hs : A.sameAbove l = true) (hup : A.size l = k)
    (y x : Chamber L k) :
    Adjacent A l (padRow y) (padRow x) ↔ InterlacesSame y x := by
  simp only [Adjacent, hs, ite_true, hup, InterlacesSame]
  constructor
  · intro h
    constructor
    · intro i
      have hh := (h i.val i.isLt).1
      rw [padRow_apply y i, padRow_apply x i] at hh
      exact hh
    · intro i j hij
      have hji : i.val+1 < k := hij ▸ j.isLt
      have hh := (h i.val i.isLt).2 hji
      rw [hij, padRow_apply x i, padRow_apply y j] at hh
      exact hh
  · intro h i hi
    constructor
    · rw [padRow_apply y ⟨i,hi⟩, padRow_apply x ⟨i,hi⟩]
      exact h.1 ⟨i,hi⟩
    · intro hj
      rw [padRow_apply x ⟨i,hi⟩, padRow_apply y ⟨i+1,hj⟩]
      exact h.2 ⟨i,hi⟩ ⟨i+1,hj⟩ rfl

def Rows (L : Lattice) (A : Layout) (d : ℕ) :=
  (l : Fin d) → Chamber L (A.size l.val)

def AdjacentRows {L : Lattice} {A : Layout} {d : ℕ} (r : Rows L A d) : Prop :=
  ∀ l (hl : 0 < l) (hd : l < d),
    Adjacent A l (padRow (r ⟨l-1, by omega⟩)) (padRow (r ⟨l,hd⟩))

def gridOfRows {L : Lattice} {A : Layout} {d : ℕ} (r : Rows L A d) : Grid d :=
  fun l i => padRow (r l) i.val

private theorem atCoord_gridOfRows {L : Lattice} {A : Layout} {d : ℕ}
    (r : Rows L A d) {l : ℕ} (hl : l < d) :
    atCoord (gridOfRows r) l = padRow (r ⟨l,hl⟩) := by
  funext i
  by_cases hi : i < d
  · simp [atCoord, gridOfRows, hl, hi]
  · simp [atCoord, hl, hi, padRow, Nat.not_lt.mpr ((size_le_depth A hl).trans (Nat.le_of_not_lt hi))]

theorem gridOfRows_valid {L : Lattice} {A : Layout} {d : ℕ}
    (r : Rows L A d) (h : AdjacentRows r) : Valid L A (gridOfRows r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l i hi
    simp [gridOfRows, padRow, Nat.not_lt.mpr hi]
  · intro l i hi
    rw [atCoord_gridOfRows r l.isLt, padRow_apply (r l) (⟨i,hi⟩ : Fin (A.size l.val))]
    exact (r l).val ⟨i,hi⟩ |>.prop
  · intro l i j hij hj
    rw [atCoord_gridOfRows r l.isLt,
      padRow_apply (r l) (⟨i,hij.trans hj⟩ : Fin (A.size l.val)),
      padRow_apply (r l) (⟨j,hj⟩ : Fin (A.size l.val))]
    exact (r l).prop hij
  · intro l hl hd
    rw [atCoord_gridOfRows r hd, atCoord_gridOfRows r (show l-1 < d by omega)]
    exact h l hl hd

def rowsOfGrid {L : Lattice} {A : Layout} {d : ℕ} (a : LegalState L A d) :
    Rows L A d := fun l =>
  ⟨fun i => ⟨atCoord a.val l.val i.val, a.prop.2.1 l i.val i.isLt⟩,
    fun i j h => a.prop.2.2.1 l i.val j.val h j.isLt⟩

private theorem padRow_rowsOfGrid {L : Lattice} {A : Layout} {d : ℕ}
    (a : LegalState L A d) (l : Fin d) : padRow (rowsOfGrid a l) = atCoord a.val l.val := by
  funext i
  by_cases hi : i < A.size l.val
  · simp [padRow, rowsOfGrid, hi]
  · simp only [padRow, dite_eq_right hi]
    by_cases hd : i < d
    · exact (a.prop.1 l ⟨i,hd⟩ (Nat.le_of_not_lt hi)).symm.trans
        (atCoord_apply a.val l ⟨i,hd⟩).symm
    · simp [atCoord, hd]

theorem rowsOfGrid_adjacent {L : Lattice} {A : Layout} {d : ℕ}
    (a : LegalState L A d) : AdjacentRows (rowsOfGrid a) := by
  intro l hl hd
  simp only [padRow_rowsOfGrid]
  exact a.prop.2.2.2 l hl hd

def legalStateEquivRows (L : Lattice) (A : Layout) (d : ℕ) :
    {r : Rows L A d // AdjacentRows r} ≃ LegalState L A d where
  toFun r := ⟨gridOfRows r.val, gridOfRows_valid r.val r.prop⟩
  invFun a := ⟨rowsOfGrid a, rowsOfGrid_adjacent a⟩
  left_inv r := by
    apply Subtype.ext
    funext l
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change atCoord (gridOfRows r.val) l.val i.val = ((r.val l).val i).val
    rw [atCoord_gridOfRows r.val l.isLt, padRow_apply]
  right_inv a := by
    apply Subtype.ext
    funext l i
    change padRow (rowsOfGrid a l) i.val = a.val l i
    rw [padRow_rowsOfGrid, atCoord_apply]

theorem increasing_adjacent_iff {L : Lattice} {n : ℕ}
    (r : Rows L .increasing (n+1)) :
    AdjacentRows r ↔ ∀ i : Fin n, InterlacesUp (r i.castSucc) (r i.succ) := by
  constructor
  · intro h i
    have hh := h (i.val+1) (by omega) (by have := i.isLt; omega)
    exact (adjacent_up_iff (A := .increasing) (l := i.val+1) rfl (by simp [Layout.size])
      (r i.castSucc) (r i.succ)).1 hh
  · intro h l hl hd
    let i : Fin n := ⟨l-1, by omega⟩
    have he : i.val+1 = l := by dsimp [i]; omega
    have h₁ : (⟨l-1, by omega⟩ : Fin (n+1)) = i.castSucc := Fin.ext rfl
    have h₂ : (⟨l, hd⟩ : Fin (n+1)) = i.succ := Fin.ext he.symm
    change Adjacent .increasing l ((fun j => padRow (r j)) ⟨l-1, by omega⟩)
      ((fun j => padRow (r j)) ⟨l, hd⟩)
    rw [h₁, h₂, ← he]
    exact (adjacent_up_iff (A := .increasing) (l := i.val+1) rfl (by simp [Layout.size])
      (r i.castSucc) (r i.succ)).2 (h i)

def increasingRowEquiv (L : Lattice) (n : ℕ) :
    IncreasingState L n ≃ {r : Rows L .increasing (n+1) // AdjacentRows r} where
  toFun a := ⟨a.row, (increasing_adjacent_iff a.row).2 a.interlaces⟩
  invFun r := ⟨r.val, (increasing_adjacent_iff r.val).1 r.prop⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- The strictly increasing Gibbs array and the actual legal clock state. -/
def increasingStateEquiv (L : Lattice) (n : ℕ) :
    IncreasingState L n ≃ LegalState L .increasing (n+1) :=
  (increasingRowEquiv L n).trans (legalStateEquivRows L .increasing (n+1))


/-- Height of an original row in the alternating array. -/
def originalHeight {n : ℕ} (i : Fin (n+1)) : Fin (2*n+1) :=
  ⟨2*i.val, by have := i.isLt; omega⟩

/-- Height of a dual row in the alternating array. -/
def dualHeight {n : ℕ} (i : Fin n) : Fin (2*n+1) :=
  ⟨2*i.val+1, by have := i.isLt; omega⟩

theorem originalHeight_size {n : ℕ} (i : Fin (n+1)) :
    Layout.alternating.size (originalHeight i).val = i.val+1 := by
  simp only [Layout.size, rowSize, originalHeight]
  omega

theorem dualHeight_size {n : ℕ} (i : Fin n) :
    Layout.alternating.size (dualHeight i).val = i.val+1 := by
  simp only [Layout.size, rowSize, dualHeight]
  omega

def reindexChamber {L : Lattice} {k m : ℕ} (h : k = m) (r : Chamber L k) :
    Chamber L m := h ▸ r

private theorem padRow_reindexChamber {L : Lattice} {k m : ℕ} (h : k = m)
    (r : Chamber L k) : padRow (reindexChamber h r) = padRow r := by
  subst m
  rfl

private theorem padRow_injective {L : Lattice} {k : ℕ} :
    Function.Injective (@padRow L k) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hi := congrFun h i.val
  rw [padRow_apply, padRow_apply] at hi
  exact hi

def alternatingRows {L : Lattice} {n : ℕ} (a : AlternatingState L n) :
    Rows L .alternating (2*n+1) := fun l =>
  if h : l.val % 2 = 0 then a.odd ⟨l.val / 2, by have := l.isLt; omega⟩
  else a.even ⟨l.val / 2, by have := l.isLt; omega⟩

private theorem padRow_alternatingRows_original {L : Lattice} {n : ℕ}
    (a : AlternatingState L n) (i : Fin (n+1)) :
    padRow (alternatingRows a (originalHeight i)) = padRow (a.odd i) := by
  have h₀ : (originalHeight i).val % 2 = 0 := by simp [originalHeight]
  have h₁ : (⟨(2*i.val)/2, by have := i.isLt; omega⟩ : Fin (n+1)) = i :=
    Fin.ext (by simp)
  unfold alternatingRows
  erw [dite_eq_left h₀]
  exact congrArg (fun i => padRow (a.odd i)) h₁

private theorem padRow_alternatingRows_dual {L : Lattice} {n : ℕ}
    (a : AlternatingState L n) (i : Fin n) :
    padRow (alternatingRows a (dualHeight i)) = padRow (a.even i) := by
  have h₀ : (dualHeight i).val % 2 ≠ 0 := by simp [dualHeight]
  have h₁ : (⟨(2*i.val+1)/2, by have := i.isLt; omega⟩ : Fin n) = i :=
    Fin.ext (by change (2*i.val+1)/2 = i.val; omega)
  unfold alternatingRows
  erw [dite_eq_right h₀]
  exact congrArg (fun i => padRow (a.even i)) h₁

private theorem adjacentRows_at_heights {L : Lattice} {n : ℕ}
    (r : Rows L .alternating (2*n+1)) :
    AdjacentRows r ↔
      (∀ i : Fin n, Adjacent .alternating (dualHeight i).val
        (padRow (r (originalHeight i.castSucc))) (padRow (r (dualHeight i)))) ∧
      (∀ i : Fin n, Adjacent .alternating (originalHeight i.succ).val
        (padRow (r (dualHeight i))) (padRow (r (originalHeight i.succ)))) := by
  let f (l : Fin (2*n+1)) := padRow (r l)
  constructor
  · intro h
    constructor
    · intro i
      have hpos : 0 < (dualHeight i).val := by simp [dualHeight]
      have he : (⟨(dualHeight i).val-1, by have := (dualHeight i).isLt; omega⟩ :
          Fin (2*n+1)) = originalHeight i.castSucc := by
        apply Fin.ext
        simp [dualHeight, originalHeight]
      have hh := h (dualHeight i).val hpos (dualHeight i).isLt
      change Adjacent .alternating (dualHeight i).val (f _) (f (dualHeight i)) at hh
      rw [he] at hh
      exact hh
    · intro i
      have hpos : 0 < (originalHeight i.succ).val := by simp [originalHeight]
      have he : (⟨(originalHeight i.succ).val-1, by have := (originalHeight i.succ).isLt; omega⟩ :
          Fin (2*n+1)) = dualHeight i := by
        apply Fin.ext
        simp [dualHeight, originalHeight]
        omega
      have hh := h (originalHeight i.succ).val hpos (originalHeight i.succ).isLt
      change Adjacent .alternating (originalHeight i.succ).val
        (f _) (f (originalHeight i.succ)) at hh
      rw [he] at hh
      exact hh
  · rintro ⟨hs,hu⟩ l hl hd
    change Adjacent .alternating l (f ⟨l-1,by omega⟩) (f ⟨l,hd⟩)
    by_cases h : l % 2 = 0
    · let i : Fin n := ⟨l / 2 - 1, by omega⟩
      have e₁ : (⟨l-1,by omega⟩ : Fin (2*n+1)) = dualHeight i := by
        apply Fin.ext
        simp only [dualHeight, i]
        omega
      have e₂ : (⟨l,hd⟩ : Fin (2*n+1)) = originalHeight i.succ := by
        apply Fin.ext
        simp only [originalHeight, i, Fin.val_succ]
        omega
      rw [e₁, e₂, show l = (originalHeight i.succ).val from congrArg Fin.val e₂]
      exact hu i
    · let i : Fin n := ⟨l / 2, by omega⟩
      have e₁ : (⟨l-1,by omega⟩ : Fin (2*n+1)) = originalHeight i.castSucc := by
        apply Fin.ext
        simp only [originalHeight, i, Fin.val_castSucc]
        omega
      have e₂ : (⟨l,hd⟩ : Fin (2*n+1)) = dualHeight i := by
        apply Fin.ext
        simp only [dualHeight, i]
        omega
      rw [e₁, e₂, show l = (dualHeight i).val from congrArg Fin.val e₂]
      exact hs i

private theorem adjacent_at_dual_iff {L : Lattice} {n : ℕ} (i : Fin n)
    (y x : Chamber L (i.val+1)) :
    Adjacent .alternating (dualHeight i).val (padRow y) (padRow x) ↔ InterlacesSame y x :=
  adjacent_same_iff (by simp [dualHeight, Layout.sameAbove]) (dualHeight_size i) y x

private theorem adjacent_at_original_iff {L : Lattice} {n : ℕ} (i : Fin n)
    (y : Chamber L (i.val+1)) (x : Chamber L (i.val+2)) :
    Adjacent .alternating (originalHeight i.succ).val (padRow y) (padRow x) ↔ InterlacesUp y x := by
  apply adjacent_up_iff
  · simp [Layout.sameAbove, originalHeight]
  · simp only [Layout.size, rowSize, originalHeight, Fin.val_succ]
    omega

theorem alternatingRows_adjacent {L : Lattice} {n : ℕ} (a : AlternatingState L n) :
    AdjacentRows (alternatingRows a) := by
  rw [adjacentRows_at_heights]
  constructor
  · intro i
    rw [padRow_alternatingRows_original, padRow_alternatingRows_dual, adjacent_at_dual_iff]
    exact a.sameInterlaces i
  · intro i
    rw [padRow_alternatingRows_original, padRow_alternatingRows_dual, adjacent_at_original_iff]
    exact a.upInterlaces i

def alternatingChambers {L : Lattice} {n : ℕ}
    (r : {r : Rows L .alternating (2*n+1) // AdjacentRows r}) : AlternatingState L n where
  odd i := reindexChamber (originalHeight_size i) (r.val (originalHeight i))
  even i := reindexChamber (dualHeight_size i) (r.val (dualHeight i))
  sameInterlaces i := by
    rw [← adjacent_at_dual_iff i, padRow_reindexChamber, padRow_reindexChamber]
    exact ((adjacentRows_at_heights r.val).1 r.prop).1 i
  upInterlaces i := by
    rw [← adjacent_at_original_iff i, padRow_reindexChamber, padRow_reindexChamber]
    exact ((adjacentRows_at_heights r.val).1 r.prop).2 i

def alternatingRowEquiv (L : Lattice) (n : ℕ) :
    AlternatingState L n ≃ {r : Rows L .alternating (2*n+1) // AdjacentRows r} where
  toFun a := ⟨alternatingRows a, alternatingRows_adjacent a⟩
  invFun := alternatingChambers
  left_inv a := by
    have h₁ : (alternatingChambers ⟨alternatingRows a, alternatingRows_adjacent a⟩).odd = a.odd := by
      funext i
      apply padRow_injective
      change padRow (reindexChamber (originalHeight_size i) (alternatingRows a (originalHeight i))) = _
      rw [padRow_reindexChamber, padRow_alternatingRows_original]
    have h₂ : (alternatingChambers ⟨alternatingRows a, alternatingRows_adjacent a⟩).even = a.even := by
      funext i
      apply padRow_injective
      change padRow (reindexChamber (dualHeight_size i) (alternatingRows a (dualHeight i))) = _
      rw [padRow_reindexChamber, padRow_alternatingRows_dual]
    generalize alternatingChambers ⟨alternatingRows a, alternatingRows_adjacent a⟩ = b at h₁ h₂ ⊢
    cases b
    cases a
    cases h₁
    cases h₂
    rfl
  right_inv r := by
    apply Subtype.ext
    funext l
    apply padRow_injective
    change padRow (alternatingRows (alternatingChambers r) l) = padRow (r.val l)
    by_cases h : l.val % 2 = 0
    · let i : Fin (n+1) := ⟨l.val / 2, by have := l.isLt; omega⟩
      have he : l = originalHeight i := by
        apply Fin.ext
        simp only [originalHeight, i]
        omega
      rw [he, padRow_alternatingRows_original]
      exact padRow_reindexChamber _ _
    · let i : Fin n := ⟨l.val / 2, by have := l.isLt; omega⟩
      have he : l = dualHeight i := by
        apply Fin.ext
        simp only [dualHeight, i]
        omega
      rw [he, padRow_alternatingRows_dual]
      exact padRow_reindexChamber _ _

/-- The alternating Gibbs array and its actual legal clock state. -/
def alternatingStateEquiv (L : Lattice) (n : ℕ) :
    AlternatingState L n ≃ LegalState L .alternating (2*n+1) :=
  (alternatingRowEquiv L n).trans (legalStateEquivRows L .alternating (2*n+1))

end KM.GeneralGibbs
