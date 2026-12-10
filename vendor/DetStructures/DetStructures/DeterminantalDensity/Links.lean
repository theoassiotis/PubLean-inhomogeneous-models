module
public import DetStructures.Intertwining.Indicators
public import DetStructures.Convolutions.Core
public import Mathlib.GroupTheory.Perm.Fin

/-! The source virtual-last phi determinant is exactly the actual interlacing
link. Both the real-source minus sign and the virtual-row position matter. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity

/-- `none` is the source virtual particle; real particles use the literal phi. -/
def virtualPhi (E : Environment) : Option ℕ → ℕ → ℝ
  | none => fun _ => 1
  | some y => CV.phi E y

/-- Real lower particles first, and the virtual particle in the last row. -/
def linkMatrix (E : Environment) {n : ℕ} (y : Row n) (x : Row (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases (virtualPhi E none (x j))
    (fun k => virtualPhi E (some (y k)) (x j)) i

def virtualFirstMatrix (E : Environment) {n : ℕ} (y : Row n) (x : Row (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases 1 (fun k => CV.phi E (y k) (x i)) j

theorem phi_difference (E : Environment) (y a b : ℕ) (hab : a < b) :
    CV.phi E y b - CV.phi E y a =
      -(E.rate y)⁻¹ * (if a ≤ y ∧ y < b then 1 else 0) := by
  by_cases ha : a ≤ y
  · by_cases hb : y < b
    · have hna : ¬ y < a := by omega
      simp [CV.phi, ha, hb, hna]
    · have hna : ¬ y < a := by omega
      simp [CV.phi, ha, hb, hna]
  · have hya : y < a := by omega
    have hyb : y < b := by omega
    simp [CV.phi, ha, hya, hyb]

theorem virtualFirstMatrix_det (E : Environment) {n : ℕ}
    (y : W n) (x : W (n + 1)) :
    (virtualFirstMatrix E y.val x.val).det = (-1 : ℝ) ^ n * link E x.val y.val := by
  rw [determinant_row_differences _ (fun _ => rfl)]
  have he : (fun i j : Fin n =>
      virtualFirstMatrix E y.val x.val i.succ j.succ -
        virtualFirstMatrix E y.val x.val i.castSucc j.succ) =
      Matrix.of (fun i j => -(E.rate (y.val j))⁻¹ * IT.gapIndicator x.val i (y.val j)) := by
    ext i j
    simp only [virtualFirstMatrix, Fin.cases_succ, IT.gapIndicator]
    exact phi_difference E _ _ _ (x.property Fin.castSucc_lt_succ)
  rw [he, Matrix.det_mul_row, IT.gapIndicator_det x.val x.property y.val y.property]
  have hp : (∏ i : Fin n, -(E.rate (y.val i))⁻¹) =
      (-1 : ℝ) ^ n * ∏ i : Fin n, (E.rate (y.val i))⁻¹ := by
    simpa using Finset.prod_neg (s := Finset.univ) (f := fun i : Fin n => (E.rate (y.val i))⁻¹)
  rw [hp]
  by_cases hi : Interlaces y.val x.val <;> simp [link, hi]

theorem linkMatrix_rotate (E : Environment) {n : ℕ} (y : Row n) (x : Row (n + 1)) :
    linkMatrix E y x = ((virtualFirstMatrix E y x).transpose).submatrix (finRotate (n + 1)) id := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [linkMatrix, virtualPhi, virtualFirstMatrix, Matrix.submatrix, Matrix.transpose_apply]
  · simp [linkMatrix, virtualPhi, virtualFirstMatrix, Matrix.submatrix, Matrix.transpose_apply]

                                                                            
                                                              
theorem linkMatrix_det (E : Environment) {n : ℕ} (y : W n) (x : W (n + 1)) :
    (linkMatrix E y.val x.val).det = link E x.val y.val := by
  rw [linkMatrix_rotate, Matrix.det_permute, Matrix.det_transpose, virtualFirstMatrix_det]
  have hs : ((Equiv.Perm.sign (finRotate (n + 1)) : ℤˣ) : ℝ) = (-1 : ℝ) ^ n := by
    simp [sign_finRotate]
  rw [hs, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

end DetStructures.DeterminantalDensity
