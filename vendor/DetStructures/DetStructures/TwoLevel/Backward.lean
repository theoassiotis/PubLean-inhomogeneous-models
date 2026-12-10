module

public import DetStructures.TwoLevel.CumulativeDerivative
public import DetStructures.TwoLevel.Dynamics.Boundary
public import DetStructures.TwoLevel.Dynamics.Model
public import DetStructures.KarlinMcGregor.MinorSemigroup

/-! Backward differentiation of the actual block determinant. The proof uses
only scalar birth derivatives, row multilinearity, and the checked determinant
boundary identities. No determinant semigroup or positivity is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TwoDynamics.Backward

/-- The determinant as a continuous multilinear function of arbitrary finitely
indexed rows. This is the finite-index version of `KM.MinorSemigroup.detRows`. -/
def detRows (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Row differentiation without any invertibility hypothesis. -/
theorem det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ) (t : ℝ)
    (h : HasDerivAt A D t) :
    HasDerivAt (fun u => (A u).det)
      (∑ i, Matrix.det (Function.update (A t) i (D i))) t := by
  have hd := ((detRows ι).hasFDerivAt (A t)).comp_hasDerivAt t h
  convert! hd using 1
  simp only [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- A source-coordinate jump before blocking or pushing is imposed. -/
def independentMove {n : ℕ} (q : Raw n) : Clock n → Raw n :=
  Sum.elim (fun j => (q.1, KM.rowJump q.2 j))
    (fun i => (KM.rowJump q.1 i, q.2))

/-- Only the row corresponding to the jumping source coordinate changes. -/
theorem twoMatrix_independentMove (E : Environment) (n : ℕ) (t : ℝ)
    (q r : Raw n) (c : Clock n) :
    twoMatrix E n t (independentMove q c).1 r.1 (independentMove q c).2 r.2 =
      (twoMatrix E n t q.1 r.1 q.2 r.2).updateRow c
        (twoMatrix E n t (independentMove q c).1 r.1 (independentMove q c).2 r.2 c) := by
  ext a b
  cases c with
  | inl j =>
    cases a with
    | inl k =>
      by_cases h : k = j
      · subst k; simp [Matrix.updateRow]
      · cases b <;> simp [twoMatrix, independentMove, KM.rowJump,
          Function.update_apply, Matrix.updateRow, h]
    | inr k => cases b <;> simp [twoMatrix, independentMove, Matrix.updateRow]
  | inr i =>
    cases a with
    | inl k => cases b <;> simp [twoMatrix, independentMove, Matrix.updateRow]
    | inr k =>
      by_cases h : k = i
      · subst k; simp [Matrix.updateRow]
      · cases b <;> simp [twoMatrix, independentMove, KM.rowJump,
          Function.update_apply, Matrix.updateRow, h]

/-- Each block entry has the scalar backward derivative of its source row. -/
theorem twoMatrix_entry_hasDerivAt (E : Environment) (n : ℕ) (t : ℝ)
    (q r : Raw n) (a b : Clock n) :
    HasDerivAt (fun s => twoMatrix E n s q.1 r.1 q.2 r.2 a b)
      (rate E q a *
        (twoMatrix E n t (independentMove q a).1 r.1 (independentMove q a).2 r.2 a b -
          twoMatrix E n t q.1 r.1 q.2 r.2 a b)) t := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simpa [twoMatrix, independentMove, rate, KM.rowJump] using birth_hasDerivAt E t (q.2 i) (r.2 j)
    | inr j =>
      have hd := ((cumulative_hasDerivAt E t (q.2 i) (r.1 j)).sub_const
        (if i.val ≤ j.val then 1 else 0)).const_mul (E.rate (r.1 j))⁻¹
      convert hd using 1 <;> simp only [twoMatrix, independentMove, rate, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₂, KM.rowJump, Function.update_self]
      ring
  | inr i =>
    cases b with
    | inl j =>
      simpa [twoMatrix, independentMove, rate, KM.rowJump, Nat.add_assoc] using
        birth_forward_difference_hasDerivAt E t (q.1 i) (r.2 j)
    | inr j =>
      simpa [twoMatrix, independentMove, rate, KM.rowJump] using birth_hasDerivAt E t (q.1 i) (r.1 j)

/-- Row multilinearity converts an entrywise spatial difference to the
corresponding difference of determinants. -/
theorem det_updateRow_smul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (i : ι) (a : ℝ) :
    (M.updateRow i (a • (N i - M i))).det =
      a * ((M.updateRow i (N i)).det - M.det) := by
  rw [Matrix.det_updateRow_smul]
  congr 1
  have hs := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).map_update_sub M i (N i) (M i)
  change (M.updateRow i (N i - M i)).det =
    (M.updateRow i (N i)).det - (M.updateRow i (M i)).det at hs
  simpa using hs

/-- The raw block determinant satisfies the independent-coordinate backward
formula at every real time, before boundary identities are imposed. -/
theorem twoKernel_independent_hasDerivAt (E : Environment) (n : ℕ) (t : ℝ)
    (q r : Raw n) :
    HasDerivAt (fun s => twoKernel E n s q.1 r.1 q.2 r.2)
      (∑ c : Clock n, rate E q c *
        (twoKernel E n t (independentMove q c).1 r.1 (independentMove q c).2 r.2 -
          twoKernel E n t q.1 r.1 q.2 r.2)) t := by
  let A (s : ℝ) := twoMatrix E n s q.1 r.1 q.2 r.2
  let D : Matrix (Clock n) (Clock n) ℝ := fun a b => rate E q a *
    (twoMatrix E n t (independentMove q a).1 r.1 (independentMove q a).2 r.2 a b - A t a b)
  have hd : HasDerivAt A D t := by
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    exact twoMatrix_entry_hasDerivAt E n t q r a b
  convert! det_hasDerivAt A D t hd using 1
  apply Finset.sum_congr rfl
  intro c _
  change _ = ((A t).updateRow c (rate E q c •
    (twoMatrix E n t (independentMove q c).1 r.1 (independentMove q c).2 r.2 c - A t c))).det
  rw [det_updateRow_smul_sub]
  rw [← twoMatrix_independentMove]
  rfl

/-- Blocking and pushing turn the independent-coordinate determinant into
exactly the determinant at the actual raw clock move. -/
theorem twoKernel_independentMove_eq_move (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q r : Raw n) (c : Clock n) :
    twoKernel E n t (independentMove q c).1 r.1 (independentMove q c).2 r.2 =
      twoKernel E n t (move q c).1 r.1 (move q c).2 r.2 := by
  cases c with
  | inl j =>
    by_cases hb : upperBlocked q j
    · obtain ⟨i, hij, he⟩ := hb
      simpa only [independentMove, move, Sum.elim_inl, upperBirth,
        ite_eq_left (show upperBlocked q j from ⟨i, hij, he⟩)] using
        twoKernel_upper_blocked E n t ht q.1 r.1 q.2 r.2 i j he
    · simp [independentMove, move, upperBirth, hb]
  | inr i =>
    by_cases hp : q.2 i.succ = q.1 i + 1
    · simpa only [independentMove, move, Sum.elim_inr, lowerBirth, ite_eq_left hp] using
        (twoKernel_lower_push_boundary E n t ht q.1 r.1 q.2 r.2 i hp).symm
    · simp [independentMove, move, lowerBirth, hp]

/-- Full backward equation for the literal raw clock action, with all upper
blocks and lower pushes supplied by determinant boundary identities. -/
theorem twoKernel_hasDerivAt (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q r : Raw n) :
    HasDerivAt (fun s => twoKernel E n s q.1 r.1 q.2 r.2)
      (∑ c : Clock n, rate E q c *
        (twoKernel E n t (move q c).1 r.1 (move q c).2 r.2 -
          twoKernel E n t q.1 r.1 q.2 r.2)) t := by
  simpa only [twoKernel_independentMove_eq_move E n t ht q r] using
    twoKernel_independent_hasDerivAt E n t q r

/-- The determinant is zero at a killed lower collision. Upper clock moves
are always legal and thus cannot create a killed term. -/
theorem twoKernel_move_eq_zero_of_illegal (E : Environment) (n : ℕ) (t : ℝ)
    (q r : Raw n) (hq : Legal q) (c : Clock n) (hc : ¬ Legal (move q c)) :
    twoKernel E n t (move q c).1 r.1 (move q c).2 r.2 = 0 := by
  cases c with
  | inl j => exact (hc (upperBirth_legal q hq j)).elim
  | inr i =>
    obtain ⟨j, k, hjk, he⟩ := (lowerBirth_illegal_iff_collision q hq i).mp hc
    exact twoKernel_lower_collision E n t _ _ _ _ j k hjk he

/-- Source-state backward equation with killed terms explicitly set to zero.
The source and target are genuine interlacing states; no positivity or
semigroup assumption about the block determinant occurs. -/
theorem twoKernel_killed_hasDerivAt (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q r : TwoLevel n) :
    HasDerivAt (fun s => twoKernel E n s (lowerRow q) (lowerRow r) (upperRow q) (upperRow r))
      (∑ c : Clock n, rate E (rawState q) c *
        ((if Legal (move (rawState q) c) then
            twoKernel E n t (move (rawState q) c).1 (lowerRow r)
              (move (rawState q) c).2 (upperRow r) else 0) -
          twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r))) t := by
  have hd := twoKernel_hasDerivAt E n t ht (rawState q) (rawState r)
  convert! hd using 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : Legal (move (rawState q) c)
  · simp only [hc, ite_eq_left]
    rfl
  · rw [ite_eq_right hc, twoKernel_move_eq_zero_of_illegal E n t (rawState q) (rawState r)
      (rawState_legal q) c hc]
    rfl

end DetStructures.TwoDynamics.Backward
