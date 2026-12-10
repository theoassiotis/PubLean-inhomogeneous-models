module

public import KM.Rates

@[expose] public section
noncomputable section
open scoped BigOperators
namespace KM
abbrev Row (L : Lattice) (n : ℕ) := Fin n → Site L
abbrev Chamber (L : Lattice) (n : ℕ) := {x : Row L n // StrictMono x}

/-- y ≺ x in W^{n,n+1}: x_i ≤ y_i < x_{i+1}. -/
def InterlacesUp {L : Lattice} {n : ℕ} (y : Chamber L n)
    (x : Chamber L (n + 1)) : Prop :=
  ∀ i : Fin n, x.val i.castSucc ≤ y.val i ∧ y.val i < x.val i.succ

/-- y ≺ x in W^{n,n}: y_i ≤ x_i < y_{i+1}, with no upper
bound on x's final coordinate. This is the other link direction. -/
def InterlacesSame {L : Lattice} {n : ℕ} (y x : Chamber L n) : Prop :=
  (∀ i, y.val i ≤ x.val i) ∧
  (∀ i j : Fin n, i.val + 1 = j.val → x.val i < y.val j)

def linkUp (R : Rates) {n : ℕ} (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) : ℝ := by
  classical
  exact if InterlacesUp y x then ∏ i, dualWeight R (y.val i).val else 0

def linkSame (R : Rates) {n : ℕ} (x y : Chamber R.lattice n) : ℝ := by
  classical
  exact if InterlacesSame y x then ∏ i, weight R (y.val i).val else 0

/-- Levels (n,n+1), n≥0 and (n,n), n≥1, in their vertical order. -/
inductive Level where
  | original (n : ℕ)
  | dual (n : ℕ) -- this constructor denotes (n+1,n+1)
  deriving DecidableEq

def Level.first : Level → ℕ
  | .original n => n | .dual n => n + 1
def Level.second : Level → ℕ
  | .original n => n + 1 | .dual n => n + 1
def Level.height : Level → ℕ
  | .original n => 2 * n | .dual n => 2 * n + 1
def Level.isDual : Level → Bool
  | .original _ => false | .dual _ => true
def Level.ofHeight (l : ℕ) : Level :=
  if l % 2 = 0 then .original (l / 2) else .dual (l / 2)
def rowSize (l : ℕ) : ℕ := l / 2 + 1
abbrev Point := Level × ℕ

end KM
