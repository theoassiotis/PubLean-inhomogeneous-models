module

public import KM.Graphical.BlockFlowDifferencesEvents
public import KM.Graphical.AdmissibleBlockEntries
public import KM.Graphical.BlockFlowProbabilityHomogeneous

/-! Actual joint clock interpretations of both literal block determinants in
arXiv:1709.10444v2, §2.2, displays (15)–(19). The row and column changes are
the source's integer differences. Their diagonal entries use the checked
one-particle cumulative steps and weighted Siegmund reversibility. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockFlowDifferences

open BlockKernels BlockFlowProbability
open BlockFlowDifferencesAlgebra BlockFlowDifferencesRows BlockFlowDifferencesEvents

def startNeighbor (dual : Bool) (y : ℤ) : ℤ := if dual then y-1 else y+1

def cutoffNeighbor (dual : Bool) (x : ℤ) : ℤ := if dual then x+1 else x-1

theorem differenceMatrix_x_x (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i j : Fin p) :
    differenceMatrix R dual t rank x x' y y' (.inl i) (.inl j) =
      cumulativeInt R dual dual t (x i) (x' j) -
        cumulativeInt R dual dual t (x i) (cutoffNeighbor dual (x' j)) := by
  cases dual <;>
    simp [differenceMatrix, BlockFlowDifferencesEvents.entry, shiftWeight, rowSwitch, colSwitch,
      selectedStart, selectedCutoff, inc, cutoffNeighbor]

theorem differenceMatrix_x_y (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i : Fin p) (j : Fin q) :
    differenceMatrix R dual t rank x x' y y' (.inl i) (.inr j) =
      cumulativeInt R dual dual t (x i) (y' j) -
        truth (if dual then rank (.inr j) < rank (.inl i) else rank (.inl i) < rank (.inr j)) := by
  simp [differenceMatrix, BlockFlowDifferencesEvents.entry, shiftWeight, rowSwitch, colSwitch,
    selectedStart, selectedCutoff]

theorem differenceMatrix_y_x (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i : Fin q) (j : Fin p) :
    differenceMatrix R dual t rank x x' y y' (.inr i) (.inl j) =
      cumulativeInt R dual dual t (y i) (x' j) -
      cumulativeInt R dual dual t (y i) (cutoffNeighbor dual (x' j)) -
      cumulativeInt R dual dual t (startNeighbor dual (y i)) (x' j) +
      cumulativeInt R dual dual t (startNeighbor dual (y i)) (cutoffNeighbor dual (x' j)) := by
  cases dual <;>
    simp [differenceMatrix, BlockFlowDifferencesEvents.entry, shiftWeight, rowSwitch, colSwitch,
      selectedStart, selectedCutoff, inc, startNeighbor, cutoffNeighbor] <;> ring

theorem differenceMatrix_y_y (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i j : Fin q) :
    differenceMatrix R dual t rank x x' y y' (.inr i) (.inr j) =
      cumulativeInt R dual dual t (y i) (y' j) -
        cumulativeInt R dual dual t (startNeighbor dual (y i)) (y' j) := by
  cases dual <;>
    simp [differenceMatrix, BlockFlowDifferencesEvents.entry, shiftWeight, rowSwitch, colSwitch,
      selectedStart, selectedCutoff, inc, startNeighbor]

/-- The inverse source weight of the backward row is a row factor. -/
def rowScale {p q : ℕ} (w : ℤ → ℝ) (y : Fin q → ℤ) : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun _ => 1) (fun i => (w (y i))⁻¹)

/-- The target weight of the backward row is a column factor. -/
def colScale {p q : ℕ} (w : ℤ → ℝ) (y : Fin q → ℤ) : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun _ => 1) (fun j => w (y j))

theorem prod_rowScale {p q : ℕ} (w : ℤ → ℝ) (y : Fin q → ℤ) :
    (∏ i : Fin p ⊕ Fin q, rowScale w y i) = (∏ j, w (y j))⁻¹ := by
  simp [Fintype.prod_sum_type, rowScale, Finset.prod_inv_distrib]

theorem prod_colScale {p q : ℕ} (w : ℤ → ℝ) (y : Fin q → ℤ) :
    (∏ i : Fin p ⊕ Fin q, colScale w y i) = ∏ j, w (y j) := by
  simp [Fintype.prod_sum_type, colScale]

theorem upMatrix_eq_scaled_difference (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : UpState R n) :
    upMatrix R t a b = Matrix.of fun i j =>
      rowScale (dualWeight R) (rowInt a.y) i * colScale (dualWeight R) (rowInt b.y) j *
        differenceMatrix R false t (upRank n) (rowInt a.x) (rowInt b.x)
          (rowInt a.y) (rowInt b.y) i j := by
  ext i j
  cases i <;> cases j
  · rename_i i j
    rw [Matrix.of_apply, differenceMatrix_x_x]
    simp only [upMatrix, rowScale, colScale, Sum.elim_inl, one_mul, cutoffNeighbor,
      Bool.false_eq_true, ↓reduceIte, rowInt]
    have he := AdmissibleBlockEntries.lower_step R hA false t t.property
      (a.x.val i).val (b.x.val j).val
    rw [transitionInt_live] at he
    linarith
  · rename_i i j
    have hlt : upRank n (.inl i) < upRank n (.inr j) ↔ i.val ≤ j.val := by
      simp only [Fin.lt_def, upRank_inl, upRank_inr]
      omega
    rw [Matrix.of_apply, differenceMatrix_x_y]
    simp [upMatrix, rowScale, colScale, truth, hlt, rowInt]
  · rw [Matrix.of_apply, differenceMatrix_y_x]
    simp only [upMatrix, rowScale, colScale, Sum.elim_inl, Sum.elim_inr, mul_one,
      forwardDifference, backwardDifference, startNeighbor, cutoffNeighbor, Bool.false_eq_true,
      ↓reduceIte, rowInt]
    ring
  · rename_i i j
    rw [Matrix.of_apply, differenceMatrix_y_y]
    simp only [upMatrix, rowScale, colScale, Sum.elim_inr, startNeighbor,
      Bool.false_eq_true, ↓reduceIte, rowInt]
    rw [AdmissibleBlockEntries.up_D_cumulative R hA t t.property (a.y.val i) (b.y.val j)]
    simp only [div_eq_mul_inv]
    ring

theorem sameMatrix_eq_scaled_difference (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : SameState R n) :
    sameMatrix R t a b = Matrix.of fun i j =>
      rowScale (weight R) (rowInt a.y) i * colScale (weight R) (rowInt b.y) j *
        differenceMatrix R true t (sameRank n) (rowInt a.x) (rowInt b.x)
          (rowInt a.y) (rowInt b.y) i j := by
  ext i j
  cases i <;> cases j
  · rename_i i j
    rw [Matrix.of_apply, differenceMatrix_x_x]
    simp only [sameMatrix, rowScale, colScale, Sum.elim_inl, one_mul, cutoffNeighbor,
      ↓reduceIte, rowInt]
    have he := AdmissibleBlockEntries.upper_step R hA true t t.property
      (a.x.val i).val (b.x.val j).val
    rw [transitionInt_live] at he
    linarith
  · rename_i i j
    have hlt : sameRank n (.inr j) < sameRank n (.inl i) ↔ j.val ≤ i.val := by
      simp only [Fin.lt_def, sameRank_inl, sameRank_inr]
      omega
    rw [Matrix.of_apply, differenceMatrix_x_y]
    simp [sameMatrix, rowScale, colScale, truth, hlt, rowInt]
  · rw [Matrix.of_apply, differenceMatrix_y_x]
    simp only [sameMatrix, rowScale, colScale, Sum.elim_inl, Sum.elim_inr, mul_one,
      forwardDifference, backwardDifference, startNeighbor, cutoffNeighbor, ↓reduceIte, rowInt]
    ring
  · rename_i i j
    rw [Matrix.of_apply, differenceMatrix_y_y]
    simp only [sameMatrix, rowScale, colScale, Sum.elim_inr, startNeighbor, ↓reduceIte, rowInt]
    rw [AdmissibleBlockEntries.same_D_cumulative R hA t t.property (a.y.val i) (b.y.val j)]
    simp only [div_eq_mul_inv]
    ring

/-- The literal determinant (16) is the rate-weighted common clock probability
(15), including the endpoint wall and the zero-particle backward row. -/
theorem upKernel_eq_upJointKernel (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : UpState R n) :
    upKernel R t a b = upJointKernel R 0 t a b := by
  rw [upKernel, upMatrix_eq_scaled_difference R hA, det_scale_both,
    prod_rowScale, prod_colScale, ← upEvent_eq_det R hA]
  simp only [upJointKernel, upWeight, div_eq_mul_inv, measureReal_def]
  ring

/-- The literal determinant (19) is the rate-weighted common clock probability
(18), with the direct dual flow and its actual left wall. -/
theorem sameKernel_eq_sameJointKernel (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : SameState R n) :
    sameKernel R t a b = sameJointKernel R 0 t a b := by
  rw [sameKernel, sameMatrix_eq_scaled_difference R hA, det_scale_both,
    prod_rowScale, prod_colScale, ← sameEvent_eq_det R hA]
  simp only [sameJointKernel, sameWeight, div_eq_mul_inv, measureReal_def]
  ring

theorem upKernel_nonneg (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : UpState R n) : 0 ≤ upKernel R t a b := by
  rw [upKernel_eq_upJointKernel R hA]
  exact upJointKernel_nonnegative R hA.1 0 t a b

theorem sameKernel_nonneg (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : SameState R n) : 0 ≤ sameKernel R t a b := by
  rw [sameKernel_eq_sameJointKernel R hA]
  exact sameJointKernel_nonnegative R hA.1 0 t a b

theorem ofReal_upKernel_eq_upJointMass (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : UpState R n) :
    ENNReal.ofReal (upKernel R t a b) = upJointMass R 0 t a b := by
  rw [upKernel_eq_upJointKernel R hA, upJointMass_ofReal R hA.1]

theorem ofReal_sameKernel_eq_sameJointMass (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (t : ℝ≥0) (a b : SameState R n) :
    ENNReal.ofReal (sameKernel R t a b) = sameJointMass R 0 t a b := by
  rw [sameKernel_eq_sameJointKernel R hA, sameJointMass_ofReal R hA.1]

/-- The literal upward determinant has convergent Chapman–Kolmogorov sums. -/
theorem upKernel_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : UpState R n) :
    HasSum (fun c => upKernel R s a c * upKernel R t c b) (upKernel R (s+t : ℝ≥0) a b) := by
  simpa only [upKernel_eq_upJointKernel R hA] using upJointKernel_add R hA s t a b

/-- The literal same-level determinant has convergent Chapman–Kolmogorov sums. -/
theorem sameKernel_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : SameState R n) :
    HasSum (fun c => sameKernel R s a c * sameKernel R t c b) (sameKernel R (s+t : ℝ≥0) a b) := by
  simpa only [sameKernel_eq_sameJointKernel R hA] using sameJointKernel_add R hA s t a b

theorem upKernel_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a b : UpState R n) :
    upKernel R 0 a b = if a = b then 1 else 0 := by
  rw [← NNReal.coe_zero, upKernel_eq_upJointKernel R hA, NNReal.coe_zero]
  exact upJointKernel_zero R hA a b

theorem sameKernel_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a b : SameState R n) :
    sameKernel R 0 a b = if a = b then 1 else 0 := by
  rw [← NNReal.coe_zero, sameKernel_eq_sameJointKernel R hA, NNReal.coe_zero]
  exact sameJointKernel_zero R hA a b

#print axioms upKernel_eq_upJointKernel
#print axioms sameKernel_eq_sameJointKernel
#print axioms upKernel_nonneg
#print axioms sameKernel_nonneg
#print axioms upKernel_add
#print axioms sameKernel_add
#print axioms upKernel_zero
#print axioms sameKernel_zero

end KM.Graphical.BlockFlowDifferences
