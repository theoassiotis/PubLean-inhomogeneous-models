module

public import InhomogeneousModels.BernoulliCouplingScalar
public import InhomogeneousModels.ContinuousArrayAdapter
public import DetStructures.TwoLevel.InitialDeterminant

   
                                                                   
                                                                         
                                                                   
                                                                                              
                                                                               
                                                          
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

abbrev Row (n : ℕ) := Fin n → ℕ
abbrev Index (n : ℕ) := Fin (n + 1) ⊕ Fin n

def rowJump {n : ℕ} (x : Row n) (i : Fin n) : Row n := Function.update x i (x i + 1)

/-- Definition 5.3, with upper rows first and lower rows second. -/
def blockMatrix (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) : Matrix (Index n) (Index n) ℝ :=
  Matrix.fromBlocks
    (fun i j => K (y i) (y' j))
    (fun i j => bEntry a K (y i) (x' j) (if i.val ≤ j.val then 1 else 0))
    (fun i j => cEntry a K (x i) (y' j))
    (fun i j => K (x i) (x' j))

def blockKernel (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) : ℝ := (blockMatrix a K x x' y y').det

def Q (a : Rates) (steps : List ℝ) {n : ℕ} (x x' : Row n) (y y' : Row (n + 1)) : ℝ :=
  blockKernel a (scalarKernel a steps) x x' y y'

/-- Equations (71),(72): at equality with a lower particle, incrementing an
upper source coordinate adds a multiple of that lower row to the determinant. -/
theorem blockKernel_upper_boundary {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    {n : ℕ} (x x' : Row n) (y y' : Row (n + 1)) (i : Fin n) (j : Fin (n + 1))
    (hxy : y j = x i) :
    blockKernel a K x x' (rowJump y j) y' = blockKernel a K x x' y y' := by
  let M := blockMatrix a K x x' y y'
  have hM : blockMatrix a K x x' (rowJump y j) y' =
      M.updateRow (Sum.inl j) (M (Sum.inl j) + (-(a.atSite (x i))⁻¹) • M (Sum.inr i)) := by
    ext r c
    cases r with
    | inl k =>
      by_cases hk : k = j
      · subst k
        cases c with
        | inl l =>
          simp only [blockMatrix, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
            Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            rowJump, Function.update_self, hxy, cEntry]
          have hx : a.atSite (x i) ≠ 0 := (a.atSite_pos _).ne'
          field_simp
          ring
        | inr l =>
          simp only [blockMatrix, M, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
            Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            rowJump, Function.update_self, hxy]
          have hh := bEntry_difference hK (x i) (x' l) (if j.val ≤ l.val then 1 else 0)
          linear_combination hh
      · cases c <;> simp [blockMatrix, M, Matrix.updateRow, Function.update_apply, rowJump, hk]
    | inr k => cases c <;> simp [blockMatrix, M, Matrix.updateRow]
  rw [blockKernel, hM, Matrix.det_updateRow_add_smul_self M (by simp)]
  rfl

/-- Equation (73): a lower collision repeats two C/D rows and kills the determinant. -/
theorem blockKernel_lower_collision (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) (i j : Fin n) (hij : i ≠ j) (hx : x i = x j) :
    blockKernel a K x x' y y' = 0 := by
  unfold blockKernel
  apply Matrix.det_zero_of_row_eq (show (Sum.inr i : Index n) ≠ Sum.inr j from
    fun h => hij (Sum.inr_injective h))
  funext c
  cases c <;> simp [blockMatrix, hx]

theorem Q_upper_boundary (a : Rates) (steps : List ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) (i : Fin n) (j : Fin (n + 1))
    (hxy : y j = x i) : Q a steps x x' (rowJump y j) y' = Q a steps x x' y y' :=
  blockKernel_upper_boundary (scalarKernel_prefixDual a steps) x x' y y' i j hxy

theorem Q_lower_collision (a : Rates) (steps : List ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) (i j : Fin n) (hij : i ≠ j) (hx : x i = x j) :
    Q a steps x x' y y' = 0 :=
  blockKernel_lower_collision a (scalarKernel a steps) x x' y y' i j hij hx

                                                                                  
                                                                            
theorem blockMatrix_delta_eq_det_initial (a : Rates) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) :
    blockMatrix a (delta : ℕ → ℕ → ℝ) x x' y y' =
      DetStructures.TwoDynamics.twoMatrix a.toDetEnvironment n 0 x x' y y' := by
  have hd (u v : ℕ) : DetStructures.birth a.toDetEnvironment 0 u v = (delta u v : ℝ) := by
    rw [DetStructures.birth_zero]
    by_cases h : u = v <;> simp [DetStructures.delta, delta, h]
  ext i j
  cases i <;> cases j <;>
    simp only [blockMatrix, bEntry, cEntry, DetStructures.TwoDynamics.twoMatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, DetStructures.cumulative, cumulative, hd] <;> rfl

/-- The terminal condition in the backward induction of Proposition 5.10. -/
theorem Q_nil (a : Rates) {n : ℕ} (x x' : W n) (y y' : W (n + 1))
    (hxy : Interlaces x.val y.val) (hxy' : Interlaces x'.val y'.val) :
    Q a [] x.val x'.val y.val y'.val = (delta x x' : ℝ) * delta y y' := by
  let q : DetStructures.TwoLevel n := ⟨(x, y), hxy⟩
  let r : DetStructures.TwoLevel n := ⟨(x', y'), hxy'⟩
  have h := DetStructures.twoKernel_zero a.toDetEnvironment n q r
  change (DetStructures.TwoDynamics.twoMatrix a.toDetEnvironment n 0 x.val x'.val y.val y'.val).det =
    DetStructures.delta q r at h
  change (blockMatrix a (delta : ℕ → ℕ → ℝ) x.val x'.val y.val y'.val).det = _
  rw [blockMatrix_delta_eq_det_initial, h]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    simp [DetStructures.delta, delta, q, r, hx, hy]

end BernoulliCoupling
end InhomogeneousModels
