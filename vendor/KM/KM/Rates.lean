module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Source: arXiv:1709.10444v2, §2.1, (8)--(13).
These are definitions, not assertions of existence of a Markov chain. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace KM

inductive Lattice where
  | halfLine | bilateral
  deriving DecidableEq

def InLattice (L : Lattice) (x : ℤ) : Prop := L = .bilateral ∨ 0 ≤ x
abbrev Site (L : Lattice) := {x : ℤ // InLattice L x}

structure Rates where
  lattice : Lattice
  birth : ℤ → ℝ
  death : ℤ → ℝ

/-- §2.1: the dual has birth μ(x+1), death λ(x). On the half-line,
the positive death rate at zero is killing, not reflection. -/
def dualRates (R : Rates) : Rates :=
  ⟨R.lattice, fun x => R.death (x + 1), R.birth⟩

def activeRates (R : Rates) (dual : Bool) : Rates := if dual then dualRates R else R

/-- Symmetrizing weights, with π(0)=1, including the bilateral negative tail. -/
def weight (R : Rates) (x : ℤ) : ℝ :=
  if 0 ≤ x then
    ∏ i ∈ Finset.range x.toNat, R.birth (i : ℤ) / R.death ((i : ℤ) + 1)
  else
    ∏ i ∈ Finset.range (-x).toNat,
      R.death (x + (i : ℤ) + 1) / R.birth (x + (i : ℤ))

def dualWeight (R : Rates) : ℤ → ℝ := weight (dualRates R)

def PositiveRates (R : Rates) : Prop :=
  (∀ x, InLattice R.lattice x → 0 < R.birth x) ∧
  (∀ x, InLattice R.lattice x → (R.lattice = .bilateral ∨ x ≠ 0) →
    0 < R.death x) ∧
  (R.lattice = .halfLine → R.death 0 = 0)

/-- Literal divergent positive series (8), (9); ENNReal retains infinite tails. -/
def NaturalHalfLine (R : Rates) : Prop :=
  (∑' j : ℕ, ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
    ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal (weight R i)) = ∞ ∧
  (∑' j : ℕ, ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
    ∑' i : ℕ, if j < i then ENNReal.ofReal (weight R i) else 0) = ∞

/-- Literal bilateral natural-boundary conditions (10)--(13).
The outer positive and negative integers are enumerated by n+1 and -(n+1). -/
def NaturalBilateral (R : Rates) : Prop :=
  (∑' n : ℕ, let j : ℤ := n + 1
    ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
      ∑ i ∈ Finset.Icc (1 : ℤ) j, ENNReal.ofReal (weight R i)) = ∞ ∧
  (∑' n : ℕ, let j : ℤ := n + 1
    ENNReal.ofReal (weight R j) *
      ∑ i ∈ Finset.Icc (1 : ℤ) (j - 1),
        ENNReal.ofReal ((R.birth i * weight R i)⁻¹)) = ∞ ∧
  (∑' n : ℕ, let j : ℤ := -((n : ℤ) + 1)
    ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
      ∑ i ∈ Finset.Icc (j + 1) (-1 : ℤ), ENNReal.ofReal (weight R i)) = ∞ ∧
  (∑' n : ℕ, let j : ℤ := -((n : ℤ) + 1)
    ENNReal.ofReal (weight R j) *
      ∑ i ∈ Finset.Icc j (-1 : ℤ),
        ENNReal.ofReal ((R.birth i * weight R i)⁻¹)) = ∞

def AdmissibleRates (R : Rates) : Prop :=
  PositiveRates R ∧ match R.lattice with
    | .halfLine => NaturalHalfLine R
    | .bilateral => NaturalBilateral R

end KM
