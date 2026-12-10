module

public import InhomogeneousModels.BernoulliCouplingBlock
public import Mathlib.LinearAlgebra.Multilinear.Pi

/-! The independent-coordinate backward recursion (70), by row multilinearity
of the exact Q block determinant. Boundary corrections are supplied separately
by BernoulliCouplingBlock, as in the proof of Proposition 5.10. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

def sourceValue {n : ℕ} (x : Row n) (y : Row (n + 1)) : Index n → ℕ := Sum.elim y x

def sourceRow (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x' : Row n) (y' : Row (n + 1)) : Index n → ℕ → Index n → ℝ :=
  Sum.elim
    (fun i u => Sum.elim (fun j => K u (y' j))
      (fun j => bEntry a K u (x' j) (if i.val ≤ j.val then 1 else 0)))
    (fun _ u => Sum.elim (fun j => cEntry a K u (y' j)) (fun j => K u (x' j)))

theorem blockMatrix_eq_sourceRows (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) :
    blockMatrix a K x x' y y' = fun c => sourceRow a K x' y' c (sourceValue x y c) := by
  funext c d
  cases c <;> cases d <;> rfl

theorem sourceRow_prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x' : Row n) (y' : Row (n + 1)) (c : Index n) (u : ℕ) :
    sourceRow a (prepend a α K) x' y' c u =
      (1 - α * a.atSite u) • sourceRow a K x' y' c u +
        (α * a.atSite u) • sourceRow a K x' y' c (u + 1) := by
  funext d
  cases c <;> cases d <;>
    simp only [sourceRow, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      bEntry_prepend, cEntry_prepend, prepend_apply]

def drawnLower {n : ℕ} (x : Row n) (draw : Index n → Bool) : Row n :=
  fun i => x i + if draw (Sum.inr i) then 1 else 0

def drawnUpper {n : ℕ} (y : Row (n + 1)) (draw : Index n → Bool) : Row (n + 1) :=
  fun i => y i + if draw (Sum.inl i) then 1 else 0

def drawWeight (a : Rates) (α : ℝ) {n : ℕ} (x : Row n) (y : Row (n + 1))
    (draw : Index n → Bool) : ℝ :=
  ∏ c : Index n, if draw c then α * a.atSite (sourceValue x y c)
    else 1 - α * a.atSite (sourceValue x y c)

/-- Row multilinearity gives exactly the independent Bernoulli update formula
in (70), before imposing (71)--(73). No stochastic or determinant semigroup
identity is assumed. -/
theorem blockKernel_prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) :
    blockKernel a (prepend a α K) x x' y y' =
      ∑ draw : Index n → Bool, drawWeight a α x y draw *
        blockKernel a K (drawnLower x draw) x' (drawnUpper y draw) y' := by
  let L := (Matrix.detRowAlternating : (Index n → ℝ) [⋀^Index n]→ₗ[ℝ] ℝ).toMultilinearMap
  let v (c : Index n) (b : Bool) : Index n → ℝ :=
    (if b then α * a.atSite (sourceValue x y c) else 1 - α * a.atSite (sourceValue x y c)) •
      sourceRow a K x' y' c (sourceValue x y c + if b then 1 else 0)
  have hrows : blockMatrix a (prepend a α K) x x' y y' = fun c => ∑ b : Bool, v c b := by
    rw [blockMatrix_eq_sourceRows]
    funext c
    rw [sourceRow_prepend]
    simp [v, add_comm]
  rw [blockKernel, hrows]
  change L (fun c => ∑ b : Bool, v c b) = _
  rw [L.map_sum]
  apply Finset.sum_congr rfl
  intro draw _
  rw [show (fun c => v c (draw c)) = (fun c =>
      (if draw c then α * a.atSite (sourceValue x y c) else 1 - α * a.atSite (sourceValue x y c)) •
        sourceRow a K x' y' c (sourceValue x y c + if draw c then 1 else 0)) from rfl,
    L.map_smul_univ]
  change drawWeight a α x y draw *
    Matrix.det (fun c => sourceRow a K x' y' c (sourceValue x y c + if draw c then 1 else 0)) = _
  congr 1
  congr 1
  rw [blockMatrix_eq_sourceRows]
  funext c d
  cases c <;> rfl

theorem Q_cons (a : Rates) (α : ℝ) (steps : List ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) :
    Q a (α :: steps) x x' y y' =
      ∑ draw : Index n → Bool, drawWeight a α x y draw *
        Q a steps (drawnLower x draw) x' (drawnUpper y draw) y' :=
  blockKernel_prepend a α (scalarKernel a steps) x x' y y'

theorem bernoulliMass_draw (a : Rates) (α : ℝ) (u : ℕ) (b : Bool) :
    bernoulliMass a α u (u + if b then 1 else 0) =
      if b then α * a.atSite u else 1 - α * a.atSite u := by
  cases b <;> simp [bernoulliMass]

/-- The draw weight in (70) is the product of the literal independent
Bernoulli masses for the two rows. -/
theorem drawWeight_eq_independent (a : Rates) (α : ℝ) {n : ℕ}
    (x : Row n) (y : Row (n + 1)) (draw : Index n → Bool) :
    drawWeight a α x y draw =
      (∏ i, bernoulliMass a α (x i) (drawnLower x draw i)) *
        ∏ j, bernoulliMass a α (y j) (drawnUpper y draw j) := by
  simp only [drawWeight, Fintype.prod_sum_type, sourceValue, Sum.elim_inl, Sum.elim_inr,
    drawnLower, drawnUpper, bernoulliMass_draw]
  ring

end BernoulliCoupling
end InhomogeneousModels
