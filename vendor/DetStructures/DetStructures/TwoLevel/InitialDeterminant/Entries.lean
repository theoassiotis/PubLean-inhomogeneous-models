module
public import DetStructures.TwoLevel.InitialDeterminant.Geometry

/-! Actual zero-time entries and endpoint bounds; no transition-kernel assumptions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures.InitialDeterminant

@[simp] theorem cumulative_zero (E : Environment) (x y : ℕ) :
    cumulative E 0 x y = if x ≤ y then 1 else 0 := by
  simpa only [cumulative, birth_zero, birthCumulative, matrixPower] using
    birthCumulative_zero E x y

theorem upper_le_last {n : ℕ} (q : TwoLevel n) (i : Fin (n+1)) :
    upperRow q i ≤ upperRow q (Fin.last n) :=
  q.val.2.property.monotone (Fin.le_last i)

theorem lower_lt_upper_last {n : ℕ} (q : TwoLevel n) (i : Fin n) :
    lowerRow q i < upperRow q (Fin.last n) :=
  (q.property i).2.trans_le (upper_le_last q i.succ)

theorem upper_le_lower_last {n : ℕ} (q : TwoLevel (n+1)) (i : Fin (n+1)) :
    upperRow q i.castSucc ≤ lowerRow q (Fin.last n) := by
  exact (q.val.2.property.monotone (show i.castSucc ≤ (Fin.last n).castSucc from
    Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))).trans (q.property (Fin.last n)).1

theorem lower_le_last {n : ℕ} (q : TwoLevel (n+1)) (i : Fin (n+1)) :
    lowerRow q i ≤ lowerRow q (Fin.last n) :=
  q.val.1.property.monotone (Fin.le_last i)

abbrev initialMatrix (E : Environment) {n : ℕ} (q r : TwoLevel n) :=
  TwoDynamics.twoMatrix E n 0 (lowerRow q) (lowerRow r) (upperRow q) (upperRow r)

/-- The square matrix after deletion of the largest upper row and column. -/
def upperReduced (E : Environment) {n : ℕ} (q r : TwoLevel n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (initialMatrix E q r).submatrix (fun i => upperPeel n (.inl i))
    (fun i => upperPeel n (.inl i))

@[simp] theorem upperReduced_uu (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (i j : Fin n) :
    upperReduced E q r (.inl i) (.inl j) =
      delta (upperRow q i.castSucc) (upperRow r j.castSucc) := by
  simp [upperReduced, initialMatrix, TwoDynamics.twoMatrix]
@[simp] theorem upperReduced_ul (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (i j : Fin n) :
    upperReduced E q r (.inl i) (.inr j) =
      (E.rate (lowerRow r j))⁻¹ *
        ((if upperRow q i.castSucc ≤ lowerRow r j then 1 else 0) -
          if i.val ≤ j.val then 1 else 0) := by
  simp [upperReduced, initialMatrix, TwoDynamics.twoMatrix]
@[simp] theorem upperReduced_lu (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (i j : Fin n) :
    upperReduced E q r (.inr i) (.inl j) =
      -E.rate (lowerRow q i) *
        (delta (lowerRow q i+1) (upperRow r j.castSucc) -
          delta (lowerRow q i) (upperRow r j.castSucc)) := by
  simp [upperReduced, initialMatrix, TwoDynamics.twoMatrix]
@[simp] theorem upperReduced_ll (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (i j : Fin n) :
    upperReduced E q r (.inr i) (.inr j) = delta (lowerRow q i) (lowerRow r j) := by
  simp [upperReduced, initialMatrix, TwoDynamics.twoMatrix]

                                                                          
theorem reduced_shorten (E : Environment) {n : ℕ} (q r : TwoLevel (n+1)) :
    (upperReduced E q r).submatrix (fun i => lowerPeel n (.inl i))
      (fun i => lowerPeel n (.inl i)) = initialMatrix E (shorten q) (shorten r) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [initialMatrix, TwoDynamics.twoMatrix]

end DetStructures.InitialDeterminant
