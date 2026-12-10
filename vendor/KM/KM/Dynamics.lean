module

public import KM.Semigroups
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Alternating two-sided push-block dynamics with wall, §§1.3, 3.2--3.3.
Square storage has fixed zero dummy entries; actual row lengths are 1,1,2,2,...
Finite generators define the dynamics independently of any correlation kernel. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Matrix.Norms.Operator
open MeasureTheory
namespace KM

abbrev State (d : ℕ) := Fin d → Fin d → ℕ
abbrev InfiniteState := ℕ → ℕ → ℕ

def entry {d : ℕ} (a : State d) (l i : ℕ) : ℕ :=
  if hl : l < d then if hi : i < d then a ⟨l, hl⟩ ⟨i, hi⟩ else 0 else 0

/-- Interlacing of level l with its predecessor, both orientations included. -/
def Adjacent (l : ℕ) (lower upper : ℕ → ℕ) : Prop :=
  if l % 2 = 1 then
    ∀ i, i < rowSize l → lower i ≤ upper i ∧
      (i + 1 < rowSize l → upper i < lower (i + 1))
  else
    ∀ i, i < rowSize (l - 1) → upper i ≤ lower i ∧ lower i < upper (i + 1)

def Admissible {d : ℕ} (a : State d) : Prop :=
  (∀ l i : Fin d, rowSize l.val ≤ i.val → a l i = 0) ∧
  (∀ l : Fin d, ∀ i j : ℕ, i < j → j < rowSize l.val →
    entry a l.val i < entry a l.val j) ∧
  (∀ l, 0 < l → l < d → Adjacent l (entry a (l - 1)) (entry a l))

def packed (d : ℕ) : State d :=
  fun l i => if i.val < rowSize l.val then i.val else 0

inductive Direction where
  | right | left
  deriving DecidableEq

instance : Fintype Direction where
  elems := {.right, .left}
  complete d := by cases d <;> simp

def movedPosition (dir : Direction) (x : ℕ) : ℕ :=
  match dir with | .right => x + 1 | .left => x - 1

def attemptedRow {d : ℕ} (a : State d) (l i : ℕ) (dir : Direction) : ℕ → ℕ :=
  Function.update (entry a l) i (movedPosition dir (entry a l i))

def Enabled {d : ℕ} (a : State d) (l i : ℕ) (dir : Direction) : Prop :=
  l < d ∧ i < rowSize l ∧
  (dir = .left → 0 < entry a l i) ∧
  (0 < l → Adjacent l (entry a (l - 1)) (attemptedRow a l i dir))

/-- The minimal adjustment to the row above a moved lower row.
Odd levels satisfy lower_i ≤ upper_i < lower_(i+1);
even levels satisfy upper_i ≤ lower_i < upper_(i+1).
At the wall the left bound is zero. No absorption is allowed in an array. -/
def repairRow (l : ℕ) (lower old : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < rowSize l then
    if l % 2 = 1 then
      max (lower i) (if i + 1 < rowSize l then min (old i) (lower (i + 1) - 1)
        else old i)
    else
      max (if i = 0 then 0 else lower (i - 1) + 1)
        (if i < rowSize (l - 1) then min (old i) (lower i) else old i)
  else 0

/-- Propagate the initiating jump upward, repairing one row at a time. -/
def propagatedRows {d : ℕ} (a : State d) (source index : ℕ) (dir : Direction) :
    ℕ → ℕ → ℕ
  | 0 => if source = 0 then attemptedRow a 0 index dir else entry a 0
  | l + 1 => if l + 1 < source then entry a (l + 1)
    else if l + 1 = source then attemptedRow a (l + 1) index dir
    else repairRow (l + 1) (propagatedRows a source index dir l) (entry a (l + 1))

def clockMove {d : ℕ} (a : State d) (l i : Fin d) (dir : Direction) : State d := by
  classical
  exact if Enabled a l.val i.val dir then
    fun m j => if j.val < rowSize m.val then
      propagatedRows a l.val i.val dir m.val j.val else 0
  else a

abbrev Clock (d : ℕ) := Fin d × Fin d × Direction

def clockRate (R : Rates) {d : ℕ} (a : State d) (c : Clock d) : ℝ :=
  if c.2.1.val < rowSize c.1.val then
    let S := activeRates R (Level.ofHeight c.1.val).isDual
    match c.2.2 with
    | .right => S.birth (a c.1 c.2.1)
    | .left => S.death (a c.1 c.2.1)
  else 0

/-- Blocked clocks do not contribute to the exit rate. -/
def arrayGenerator (R : Rates) (d : ℕ) (a b : State d) : ℝ := by
  classical
  exact if Admissible a ∧ Admissible b then
    if a = b then
      -∑ c : Clock d, if clockMove a c.1 c.2.1 c.2.2 ≠ a then clockRate R a c else 0
    else ∑ c : Clock d,
      if clockMove a c.1 c.2.1 c.2.2 = b then clockRate R a c else 0
  else 0

abbrev ArrayBox (d B : ℕ) := Fin d → Fin d → Fin (B + 1)
def unboxArray {d B : ℕ} (a : ArrayBox d B) : State d := fun l i => (a l i).val
def finiteArrayGenerator (R : Rates) (d B : ℕ) :
    Matrix (ArrayBox d B) (ArrayBox d B) ℝ :=
  fun a b => arrayGenerator R d (unboxArray a) (unboxArray b)

def finitePushBlock (R : Rates) {d : ℕ} (B : ℕ) (t : ℝ) (a b : State d) : ℝ := by
  classical
  exact ∑ x : ArrayBox d B, ∑ y : ArrayBox d B,
    if unboxArray x = a ∧ unboxArray y = b then
      NormedSpace.exp (t • finiteArrayGenerator R d B) x y else 0

def pushBlockMass (R : Rates) {d : ℕ} (t : ℝ) (a b : State d) : ℝ≥0∞ :=
  ⨆ B : ℕ, ENNReal.ofReal (finitePushBlock R B t a b)

def restrictArray (d : ℕ) (a : InfiniteState) : State d := fun l i => a l.val i.val
def InfiniteAdmissible (a : InfiniteState) : Prop :=
  ∀ d, Admissible (restrictArray d a)
def Occupied (a : InfiniteState) (z : Point) : Prop :=
  ∃ i, i < z.1.second ∧ a z.1.height i = z.2

/-- Property specifying the packed law through actual dynamics, not through
its correlation functions. Existence and uniqueness remain separate targets. -/
def PackedLaw (R : Rates) (t : ℝ) (μ : Measure InfiniteState) : Prop :=
  IsProbabilityMeasure μ ∧ μ {a | ¬ InfiniteAdmissible a} = 0 ∧
  ∀ d (a : State d), μ {b | restrictArray d b = a} =
    pushBlockMass R t (packed d) a

def Correlations (μ : Measure InfiniteState) (K : Point → Point → ℂ) : Prop :=
  ∀ (k : ℕ) (z : Fin k → Point), Function.Injective z →
    (μ.real {a | ∀ i, Occupied a (z i)} : ℂ) =
      Matrix.det (fun i j => K (z i) (z j))

end KM
