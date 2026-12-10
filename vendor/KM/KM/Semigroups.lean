module

public import KM.Geometry
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

                                                                           
                                                                          
                                                                             
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Matrix.Norms.Operator
namespace KM

/-- The diagonal retains all outgoing rates, including loss at the box edge
and, for the half-line dual, loss from zero to -1. -/
def generator (R : Rates) (dual : Bool) (x y : ℤ) : ℝ := by
  classical
  let S := activeRates R dual
  exact if InLattice R.lattice x ∧ InLattice R.lattice y then
    if y = x then -(S.birth x + S.death x)
    else if y = x + 1 then S.birth x
    else if y = x - 1 then S.death x else 0
  else 0

def boxSite (B : ℕ) (i : Fin (2 * B + 1)) : ℤ := (i.val : ℤ) - B
def boxGenerator (R : Rates) (dual : Bool) (B : ℕ) :
    Matrix (Fin (2 * B + 1)) (Fin (2 * B + 1)) ℝ :=
  fun i j => generator R dual (boxSite B i) (boxSite B j)

def finiteTransition (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ) (x y : ℤ) : ℝ := by
  classical
  exact ∑ i : Fin (2 * B + 1), ∑ j : Fin (2 * B + 1),
    if boxSite B i = x ∧ boxSite B j = y then
      NormedSpace.exp (t • boxGenerator R dual B) i j else 0

                                                                             
                                                                         
                                                                      
def transitionMass (R : Rates) (dual : Bool) (t : ℝ) (x y : Site R.lattice) : ℝ≥0∞ :=
  ⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B t x.val y.val)

def transition (R : Rates) (dual : Bool) (t : ℝ) (x y : Site R.lattice) : ℝ :=
  (transitionMass R dual t x y).toReal

/-- Literal Karlin--McGregor determinant; NOT an assumed killed-path law. -/
def kmDet (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ)
    (x y : Chamber R.lattice n) : ℝ :=
  Matrix.det (fun i j => transition R dual t (x.val i) (y.val j))

abbrev BoxConfig (n B : ℕ) := Fin n → Fin (2 * B + 1)
def boxConfig {n B : ℕ} (a : BoxConfig n B) : Fin n → ℤ := fun i => boxSite B (a i)
def validConfig (R : Rates) {n : ℕ} (x : Fin n → ℤ) : Prop :=
  StrictMono x ∧ ∀ i, InLattice R.lattice (x i)

/-- Generator of independently jumping coordinates killed at the first
collision, boundary absorption, or exit from the finite box. -/
def killedGenerator (R : Rates) (dual : Bool) (n B : ℕ) :
    Matrix (BoxConfig n B) (BoxConfig n B) ℝ := by
  classical
  let S := activeRates R dual
  exact fun a b =>
    if validConfig R (boxConfig a) ∧ validConfig R (boxConfig b) then
      if a = b then -∑ i, (S.birth (boxConfig a i) + S.death (boxConfig a i))
      else ∑ i, ((if boxConfig b = Function.update (boxConfig a) i (boxConfig a i + 1)
          then S.birth (boxConfig a i) else 0) +
        (if boxConfig b = Function.update (boxConfig a) i (boxConfig a i - 1)
          then S.death (boxConfig a i) else 0))
    else 0

def finiteKilled (R : Rates) (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ)
    (x y : Chamber R.lattice n) : ℝ := by
  classical
  exact ∑ a : BoxConfig n B, ∑ b : BoxConfig n B,
    if (∀ i, boxConfig a i = (x.val i).val) ∧ (∀ i, boxConfig b i = (y.val i).val)
    then NormedSpace.exp (t • killedGenerator R dual n B) a b else 0

def killedMass (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ)
    (x y : Chamber R.lattice n) : ℝ≥0∞ :=
  ⨆ B : ℕ, ENNReal.ofReal (finiteKilled R dual B t x y)

/-- Positive-kernel composition, allowing both sides to be infinite on Z
(Remark 2.17). No unjustified real tsum is used in Theorem 1.1. -/
def compose {α β γ : Type*} (K : α → β → ℝ≥0∞) (L : β → γ → ℝ≥0∞)
    (x : α) (z : γ) : ℝ≥0∞ := ∑' y, K x y * L y z

end KM
