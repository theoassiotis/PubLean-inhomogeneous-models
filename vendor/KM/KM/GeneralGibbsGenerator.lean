module

public import KM.GeneralGibbsInputs
public import KM.Dynamics
public import DetStructures.MarkovFunctions

                                                                   
                                                                           
                                                                 
                    

@[expose] public section

noncomputable section

open scoped BigOperators
open DetStructures (delta)

namespace KM.GeneralGibbs

inductive Layout where
  | increasing
  | alternating
  deriving DecidableEq

def Layout.size : Layout → ℕ → ℕ
  | .increasing, l => l + 1
  | .alternating, l => rowSize l

def Layout.sameAbove : Layout → ℕ → Bool
  | .increasing, _ => false
  | .alternating, l => l % 2 = 1

abbrev Grid (d : ℕ) := Fin d → Fin d → ℤ

def atCoord {d : ℕ} (a : Grid d) (l i : ℕ) : ℤ :=
  if hl : l < d then if hi : i < d then a ⟨l, hl⟩ ⟨i, hi⟩ else 0 else 0

def Adjacent (A : Layout) (l : ℕ) (lower upper : ℕ → ℤ) : Prop :=
  if A.sameAbove l then
    ∀ i, i < A.size l → lower i ≤ upper i ∧
      (i + 1 < A.size l → upper i < lower (i + 1))
  else
    ∀ i, i < A.size (l - 1) → upper i ≤ lower i ∧ lower i < upper (i + 1)

/-- Legal rows of the padded array with the exact lattice and link bounds. -/
def Valid (L : Lattice) (A : Layout) {d : ℕ} (a : Grid d) : Prop :=
  (∀ l i : Fin d, A.size l.val ≤ i.val → a l i = 0) ∧
  (∀ l : Fin d, ∀ i < A.size l.val, InLattice L (atCoord a l.val i)) ∧
  (∀ l : Fin d, ∀ i j : ℕ, i < j → j < A.size l.val →
    atCoord a l.val i < atCoord a l.val j) ∧
  (∀ l, 0 < l → l < d → Adjacent A l (atCoord a (l - 1)) (atCoord a l))

def attempted {d : ℕ} (a : Grid d) (l i : ℕ) (dir : Direction) : ℕ → ℤ :=
  Function.update (atCoord a l) i (match dir with
    | .right => atCoord a l i + 1
    | .left => atCoord a l i - 1)

def Enabled (L : Lattice) (A : Layout) {d : ℕ} (a : Grid d)
    (l i : Fin d) (dir : Direction) : Prop :=
  i.val < A.size l.val ∧ InLattice L (attempted a l.val i.val dir i.val) ∧
    (∀ j k, j < k → k < A.size l.val →
      attempted a l.val i.val dir j < attempted a l.val i.val dir k) ∧
    (0 < l.val → Adjacent A l.val (atCoord a (l.val - 1)) (attempted a l.val i.val dir))

/-- Move each upper entry to its allowed interval after a lower jump.
A missing left bound leaves the old coordinate on the bilateral lattice. -/
def repair (A : Layout) (l : ℕ) (lower old : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < A.size l then
    if A.sameAbove l then
      max (lower i) (if i+1 < A.size l then min (old i) (lower (i+1)-1) else old i)
    else
      let x := if i < A.size (l-1) then min (old i) (lower i) else old i
      if i = 0 then x else max (lower (i-1)+1) x
  else 0

/-- A right push at an equal-size interface changes the touching upper
entry at index i, including the final index of the row. -/
theorem repair_same_right_contact (A : Layout) {l i : ℕ}
    (iLive : i < A.size l) (hs : A.sameAbove l = true) (lower old : ℕ → ℤ)
    (hcontact : lower i = old i + 1) :
    repair A l lower old i = old i + 1 := by
  unfold repair
  simp only [iLive, hs, ↓reduceIte]
  rw [hcontact, max_eq_left]
  split_ifs
  · exact (min_le_left _ _).trans (by omega)
  · omega

def propagated (A : Layout) {d : ℕ} (a : Grid d) (source index : ℕ) (dir : Direction) :
    ℕ → ℕ → ℤ
  | 0 => if source = 0 then attempted a 0 index dir else atCoord a 0
  | l + 1 => if l+1 < source then atCoord a (l+1)
    else if l+1 = source then attempted a (l+1) index dir
    else repair A (l+1) (propagated A a source index dir l) (atCoord a (l+1))

def clockMove (L : Lattice) (A : Layout) {d : ℕ} (a : Grid d) (c : Clock d) : Grid d := by
  classical
  exact if Enabled L A a c.1 c.2.1 c.2.2 then
    fun l i => if i.val < A.size l.val then propagated A a c.1.val c.2.1.val c.2.2 l.val i.val else 0
  else a

/-- The rate at the initiating particle, even when the attempt is blocked.
The signed increment below cancels blocked attempts. -/
def clockRate (A : Layout) {d : ℕ} (rates : Fin d → Rates) (a : Grid d) (c : Clock d) : ℝ :=
  if c.2.1.val < A.size c.1.val then
    match c.2.2 with
    | .right => (rates c.1).birth (a c.1 c.2.1)
    | .left => (rates c.1).death (a c.1 c.2.1)
  else 0

/-- The conservative clock sum. A lower move contributes its rate once
to the destination and once with negative sign to the diagonal. -/
def clockGenerator (L : Lattice) (A : Layout) {d : ℕ} (rates : Fin d → Rates)
    (a b : Grid d) : ℝ := by
  classical
  exact ∑ c : Clock d, clockRate A rates a c * (delta (clockMove L A a c) b - delta a b)

theorem clockGenerator_hasSum (L : Lattice) (A : Layout) {d : ℕ} (rates : Fin d → Rates)
    (a : Grid d) : HasSum (clockGenerator L A rates a) 0 := by
  classical
  have h (c : Clock d) : HasSum (fun b : Grid d =>
      clockRate A rates a c * (delta (clockMove L A a c) b - delta a b)) 0 := by
    have hrow (b : Grid d) : HasSum (delta b) 1 := by
      have hp := DetStructures.delta_countingProbability b
      have hsum := hp.2.1.hasSum
      rwa [hp.2.2] at hsum
    simpa only [sub_self, mul_zero] using
      ((hrow (clockMove L A a c)).sub (hrow a)).mul_left (clockRate A rates a c)
  unfold clockGenerator
  simpa using (hasSum_sum fun c (_ : c ∈ (Finset.univ : Finset (Clock d))) => h c)

def Increasing.freeRates {L : Lattice} {n : ℕ} (D : Increasing L n)
    (l : Fin (n+1)) : Rates :=
  if h : l.val = 0 then D.bottom.rates else
    (D.up ⟨l.val - 1, by omega⟩).base.rates

def Alternating.freeRates {L : Lattice} {n : ℕ} (D : Alternating L n)
    (l : Fin (2*n+1)) : Rates :=
  if h : l.val = 0 then D.bottom.rates else
    if hs : l.val % 2 = 1 then
      (D.same ⟨l.val / 2, by omega⟩).freeUpperRates
    else (D.up ⟨l.val / 2 - 1, by omega⟩).base.rates

end KM.GeneralGibbs
