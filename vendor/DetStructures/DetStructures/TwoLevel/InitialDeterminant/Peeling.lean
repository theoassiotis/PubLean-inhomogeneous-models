module
public import DetStructures.TwoLevel.InitialDeterminant.Entries

/-! The two endpoint deletions in the zero-time determinant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DetStructures.InitialDeterminant

/-- A larger source upper endpoint gives an identically zero row. -/
theorem initial_upper_gt (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (h : upperRow r (Fin.last n) < upperRow q (Fin.last n)) :
    (initialMatrix E q r).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (.inl (Fin.last n))
  intro j
  rcases j with j | j
  · have hj := (upper_le_last r j).trans_lt h
    simp [initialMatrix, TwoDynamics.twoMatrix, delta, Nat.ne_of_gt hj]
  · have hj := (lower_lt_upper_last r j).trans h
    have hi : ¬ n ≤ j.val := by omega
    simp [initialMatrix, TwoDynamics.twoMatrix, Nat.not_le_of_gt hj, hi]

/-- A larger target upper endpoint gives an identically zero column. -/
theorem initial_upper_lt (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (h : upperRow q (Fin.last n) < upperRow r (Fin.last n)) :
    (initialMatrix E q r).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (.inl (Fin.last n))
  intro i
  rcases i with i | i
  · have hi := (upper_le_last q i).trans_lt h
    simp [initialMatrix, TwoDynamics.twoMatrix, delta, Nat.ne_of_lt hi]
  · have hi := (lower_lt_upper_last q i)
    have hi1 : lowerRow q i + 1 < upperRow r (Fin.last n) := by omega
    have hi0 : lowerRow q i < upperRow r (Fin.last n) := by omega
    simp [initialMatrix, TwoDynamics.twoMatrix, delta, Nat.ne_of_lt hi1, Nat.ne_of_lt hi0]

/-- At equal upper endpoints the last upper row has its unit diagonal only. -/
theorem initial_upper_eq (E : Environment) {n : ℕ} (q r : TwoLevel n)
    (h : upperRow q (Fin.last n) = upperRow r (Fin.last n)) :
    (initialMatrix E q r).det = (upperReduced E q r).det := by
  apply det_peel_row (upperPeel n)
  · intro j
    rcases j with j | j
    · have hj : upperRow r j.castSucc < upperRow q (Fin.last n) := by
        rw [h]
        exact r.val.2.property (Fin.castSucc_lt_last j)
      simp [initialMatrix, TwoDynamics.twoMatrix, delta, Nat.ne_of_gt hj]
    · have hj : lowerRow r j < upperRow q (Fin.last n) := by
        rw [h]
        exact lower_lt_upper_last r j
      have hi : ¬ n ≤ j.val := by omega
      simp [initialMatrix, TwoDynamics.twoMatrix, Nat.not_le_of_gt hj, hi]
  · simp [initialMatrix, TwoDynamics.twoMatrix, delta, h]

/-- After the upper deletion, a larger source lower endpoint gives a zero row. -/
theorem reduced_lower_gt (E : Environment) {n : ℕ} (q r : TwoLevel (n+1))
    (h : lowerRow r (Fin.last n) < lowerRow q (Fin.last n)) :
    (upperReduced E q r).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (.inr (Fin.last n))
  intro j
  rcases j with j | j
  · have hj := (upper_le_lower_last r j).trans_lt h
    have hj1 : upperRow r j.castSucc < lowerRow q (Fin.last n) + 1 := by omega
    simp [delta, Nat.ne_of_gt hj, Nat.ne_of_gt hj1]
  · have hj := (lower_le_last r j).trans_lt h
    simp [delta, Nat.ne_of_gt hj]

/-- A larger target lower endpoint gives a zero column of the reduced matrix. -/
theorem reduced_lower_lt (E : Environment) {n : ℕ} (q r : TwoLevel (n+1))
    (h : lowerRow q (Fin.last n) < lowerRow r (Fin.last n)) :
    (upperReduced E q r).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (.inr (Fin.last n))
  intro i
  rcases i with i | i
  · have hi : upperRow q i.castSucc ≤ lowerRow r (Fin.last n) :=
      (upper_le_lower_last q i).trans h.le
    have hi' : i.val ≤ n := by omega
    simp [hi, hi']
  · have hi := (lower_le_last q i).trans_lt h
    simp [delta, Nat.ne_of_lt hi]

/-- At equal lower endpoints the last lower column has its unit diagonal only. -/
theorem reduced_lower_eq (E : Environment) {n : ℕ} (q r : TwoLevel (n+1))
    (h : lowerRow q (Fin.last n) = lowerRow r (Fin.last n)) :
    (upperReduced E q r).det = (initialMatrix E (shorten q) (shorten r)).det := by
  rw [← reduced_shorten E q r]
  apply det_peel_column (lowerPeel n)
  · intro i
    rcases i with i | i
    · have hi : upperRow q i.castSucc ≤ lowerRow r (Fin.last n) := by
        rw [← h]
        exact upper_le_lower_last q i
      have hi' : i.val ≤ n := by omega
      simp [hi, hi']
    · have hi : lowerRow q i.castSucc < lowerRow r (Fin.last n) := by
        rw [← h]
        exact q.val.1.property (Fin.castSucc_lt_last i)
      simp [delta, Nat.ne_of_lt hi]
  · simp [delta, h]

end DetStructures.InitialDeterminant
