module
public import DetStructures.EynardMehta.FiniteBiorthogonal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Multiaffine principal-minor expansion of the finite generating determinant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

/-- The actual principal determinant indexed by a finite set of sites. -/
def principalMinor {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  (K.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

/-- Every coefficient in a finite Fredholm determinant is its principal minor. -/
theorem det_generating_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (f : ι → ℝ) :
    (1 + Matrix.diagonal f * K).det =
      ∑ s : Finset ι, (∏ i ∈ s, f i) * principalMinor K s := by
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  have hm : (1 + Matrix.diagonal f * K) =
      (fun i => f i • K i) + (fun i => (1 : Matrix ι ι ℝ) i) := by
    ext i j
    simp [add_comm]
  rw [hm]
  change D ((fun i => f i • K i) + (fun i => (1 : Matrix ι ι ℝ) i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.piecewise (fun i => f i • K i) (fun i => (1 : Matrix ι ι ℝ) i) =
      (fun i => (if i ∈ s then f i else 1) •
        s.piecewise K (1 : Matrix ι ι ℝ) i) := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [hs, D.map_smul_univ]
  have hp : (∏ i : ι, if i ∈ s then f i else 1) = ∏ i ∈ s, f i := by
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hp]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det K s

end DetStructures.EynardMehta
