module

public import KM.LinkIntertwining
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin

/-! Determinant indicators used in the joint graphical flow laws of §2.2.
The lower-CDF correction is strictly above the diagonal. The upper-tail
correction is strictly below it. The endpoints may have coalesced. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace KM.Graphical.CoalescingCDFAlgebra

/-- The cumulative indicator for one endpoint and one threshold. -/
def tailIndicator (upper : Bool) (z y : ℤ) : ℝ :=
  if (if upper then y ≤ z else z ≤ y) then 1 else 0

/-- The source's strict triangular correction. -/
def correction (upper : Bool) {n : ℕ} (i j : Fin n) : ℝ :=
  if (if upper then j < i else i < j) then 1 else 0

def indicatorMatrix (upper : Bool) {n : ℕ} (z y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => tailIndicator upper (z i) (y j)

def correctedMatrix (upper : Bool) {n : ℕ} (z y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => indicatorMatrix upper z y i j - correction upper i j

theorem det_corrected_lower {n : ℕ} (z y : Fin n → ℤ)
    (hz : Monotone z) (hy : Monotone y) :
    (correctedMatrix false z y).det = if ∀ i, z i ≤ y i then 1 else 0 := by
  classical
  by_cases h : ∀ i, z i ≤ y i
  · have htri : (correctedMatrix false z y).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      have hle := (h i).trans (hy hij'.le)
      simp [correctedMatrix, indicatorMatrix, tailIndicator, correction, hle, hij']
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp [h, correctedMatrix, indicatorMatrix, tailIndicator, correction]
  · obtain ⟨k, hk⟩ := not_forall.mp h
    have hzero : ∀ i, k ≤ i → ∀ j, j ≤ k → correctedMatrix false z y i j = 0 := by
      intro i hi j hj
      have h1 : ¬ z i ≤ y j := fun hle => hk ((hz hi).trans (hle.trans (hy hj)))
      have h2 : ¬ i < j := not_lt_of_ge (hj.trans hi)
      simp [correctedMatrix, indicatorMatrix, tailIndicator, correction, h1, h2]
    rw [ite_eq_right h, Matrix.twoBlockTriangular_det _ (fun i => i ≤ k)]
    · have hzblock := Matrix.det_eq_zero_of_row_eq_zero
        (A := (correctedMatrix false z y).toSquareBlockProp fun i => i ≤ k)
        (⟨k, le_rfl⟩ : {i : Fin n // i ≤ k})
        (fun j => hzero k le_rfl j.val j.property)
      rw [hzblock, zero_mul]
    · intro i hi j hj
      exact hzero i (le_of_lt (lt_of_not_ge hi)) j hj

/-- Mirroring the order and negating the labels exchanges the two tails. -/
theorem det_corrected_upper {n : ℕ} (z y : Fin n → ℤ)
    (hz : Monotone z) (hy : Monotone y) :
    (correctedMatrix true z y).det = if ∀ i, y i ≤ z i then 1 else 0 := by
  classical
  let Z : Fin n → ℤ := fun i => -z i.rev
  let Y : Fin n → ℤ := fun i => -y i.rev
  have hZ : Monotone Z := fun _ _ hij => neg_le_neg (hz (Fin.rev_le_rev.mpr hij))
  have hY : Monotone Y := fun _ _ hij => neg_le_neg (hy (Fin.rev_le_rev.mpr hij))
  have hm : correctedMatrix false Z Y =
      (correctedMatrix true z y).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp [correctedMatrix, indicatorMatrix, tailIndicator, correction, Z, Y, Fin.rev_lt_rev]
  have he : (∀ i, Z i ≤ Y i) ↔ ∀ i, y i ≤ z i := by
    constructor
    · intro h i
      simpa [Z, Y] using h i.rev
    · intro h i
      exact neg_le_neg (h i.rev)
  have hd := det_corrected_lower Z Y hZ hY
  simpa only [hm, Matrix.det_submatrix_equiv_self, he] using hd

theorem indicator_det_nonneg (upper : Bool) {n : ℕ} (z y : Fin n → ℤ)
    (hz : StrictMono z) (hy : StrictMono y) :
    0 ≤ (indicatorMatrix upper z y).det := by
  cases upper
  · change 0 ≤ ((LinkIntertwining.stepMatrix y z).transpose).det
    rw [Matrix.det_transpose, LinkIntertwining.stepMatrix_det_eq_gap _ _ hy,
      LinkIntertwining.gapMatrix_det _ _ hz]
    split_ifs <;> norm_num
  · change 0 ≤ (LinkIntertwining.stepMatrix z y).det
    rw [LinkIntertwining.stepMatrix_det_eq_gap _ _ hz,
      LinkIntertwining.gapMatrix_det _ _ hy]
    split_ifs <;> norm_num

theorem indicator_det_zero_of_coalesced (upper : Bool) {n : ℕ} (z y : Fin n → ℤ)
    (hz : Monotone z) (hs : ¬ StrictMono z) :
    (indicatorMatrix upper z y).det = 0 := by
  classical
  have h : ¬ Function.Injective z := fun hi => hs (hz.strictMono_of_injective hi)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [indicatorMatrix, hij])

end KM.Graphical.CoalescingCDFAlgebra
