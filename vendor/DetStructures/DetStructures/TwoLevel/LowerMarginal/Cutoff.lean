module
public import DetStructures.TwoLevel.LowerMarginal.Columns
public import DetStructures.TwoLevel.LowerMarginal.Boundaries

/-! Exact finite cutoffs and their cumulative-column determinant limit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators Topology
namespace DetStructures.TL.LowerMarginal

def partialColumn (E : Environment) (t : ℝ) {n : ℕ}
    (y : Row n) (x : Row (n + 1)) (B : ℕ) : (Fin (n + 1) ⊕ Fin n) → ℝ :=
  ∑ k ∈ Finset.range B, upperColumn E t y x k

@[simp] theorem partialColumn_zero (E : Environment) (t : ℝ) {n : ℕ}
    (y : Row n) (x : Row (n + 1)) : partialColumn E t y x 0 = 0 := by
  simp [partialColumn]

def cutoffColumns (E : Environment) (t : ℝ) {n : ℕ}
    (y v : Row n) (x : Row (n + 1)) (B : ℕ) :
    Fin (n + 1) → (Fin (n + 1) ⊕ Fin n) → ℝ :=
  Fin.lastCases (partialColumn E t y x B) (fun j => partialColumn E t y x (v j + 1))

def finalColumns (E : Environment) (t : ℝ) {n : ℕ}
    (y v : Row n) (x : Row (n + 1)) : Fin (n + 1) → (Fin (n + 1) ⊕ Fin n) → ℝ :=
  Fin.lastCases (Sum.elim (fun _ => 1) (fun _ => 0))
    (fun j => partialColumn E t y x (v j + 1))

def cutoffDet (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x : Row (n + 1)) (B : ℕ) : ℝ :=
  fixedColumnDet (lowerColumns E n t y v x) (cutoffColumns E t y v x B)

theorem finite_upper_cutoff_sum (E : Environment) (n : ℕ) (t : ℝ)
    (y : Row n) (v : W n) (x : Row (n + 1)) (B : ℕ)
    (hB : ∀ i, v.val i + 1 ≤ B) :
    (∑ z ∈ KM.CountableCauchyBinet.box (n + 1) B,
      if Interlaces v.val z.val then twoKernel E n t y v.val x z.val else 0) =
        cutoffDet E n t y v.val x B := by
  rw [finite_upper_box_sum, finite_upper_sum]
  have hinterval : (fun i : Fin (n + 1) =>
      ∑ k ∈ Finset.Ico (boundary v.val B i.castSucc) (boundary v.val B i.succ),
        upperColumn E t y x k) =
      (fun i => partialColumn E t y x (boundary v.val B i.succ) -
        partialColumn E t y x (boundary v.val B i.castSucc)) := by
    funext i
    exact Finset.sum_Ico_eq_sub (fun k => upperColumn E t y x k) (boundary_adjacent_le v B hB i)
  rw [hinterval, fixedColumnDet_cumulative]
  have hc : (fun j : Fin (n + 1) => ∑ k : Fin (n + 1), if k ≤ j then
      partialColumn E t y x (boundary v.val B k.succ) -
        partialColumn E t y x (boundary v.val B k.castSucc) else 0) =
      (fun j => partialColumn E t y x (boundary v.val B j.succ)) := by
    funext j
    exact cumulative_differences (fun i => partialColumn E t y x (boundary v.val B i))
      (by simp) j
  rw [hc]
  change fixedColumnDet (lowerColumns E n t y v.val x) _ =
    fixedColumnDet (lowerColumns E n t y v.val x) (cutoffColumns E t y v.val x B)
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [cutoffColumns, Fin.succ_last]
  · simp [cutoffColumns]

theorem cutoffColumns_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x : Row (n + 1)) :
    Tendsto (cutoffColumns E t y v x) atTop (𝓝 (finalColumns E t y v x)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [cutoffColumns, finalColumns, Fin.lastCases_last, partialColumn] using
      (upperColumn_hasSum E t ht y x).tendsto_sum_nat
  · simpa only [cutoffColumns, finalColumns, Fin.lastCases_castSucc] using
      tendsto_const_nhds (x := partialColumn E t y x (v j + 1))

theorem fixedColumnDet_final (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x : Row (n + 1)) :
    fixedColumnDet (lowerColumns E n t y v x) (finalColumns E t y v x) =
      karlinMcGregor E n t y v := by
  rw [fixedColumnDet_apply]
  have he : (fun i j => Sum.elim (fun j => finalColumns E t y v x j i)
      (lowerColumns E n t y v x i) j) =
      Matrix.fromBlocks (cumulativeUpperBlock E t x v) (rightBlock E t x v)
        (cumulativeLowerBlock E t y v) (fun i j => birth E t (y i) (v j)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [finalColumns, cumulativeUpperBlock]
        · simp [finalColumns, partialColumn, upperColumn_cumulative E t ht y x, cumulativeUpperBlock]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [finalColumns, cumulativeLowerBlock]
        · simp [finalColumns, partialColumn, upperColumn_cumulative E t ht y x, cumulativeLowerBlock]
      | inr j => rfl
  rw [he, cumulative_twoKernel_det]

theorem cutoffDet_tendsto (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x : Row (n + 1)) :
    Tendsto (cutoffDet E n t y v x) atTop (𝓝 (karlinMcGregor E n t y v)) := by
  have hc := cutoffColumns_tendsto E n t ht y v x
  let B := lowerColumns E n t y v x
  let M (k : ℕ) : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
    fun i j => Sum.elim (fun j => cutoffColumns E t y v x k j i) (B i) j
  let F : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
    fun i j => Sum.elim (fun j => finalColumns E t y v x j i) (B i) j
  have hM : Tendsto M atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases j with
    | inl j => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc j) i
    | inr j => exact tendsto_const_nhds
  have hd := (continuous_id.matrix_det.continuousAt).tendsto.comp hM
  convert hd using 1
  · funext k
    exact fixedColumnDet_apply B (cutoffColumns E t y v x k)
  · apply congrArg (fun a : ℝ => 𝓝 a)
    exact (fixedColumnDet_final E n t ht y v x).symm.trans (fixedColumnDet_apply B _)

end DetStructures.TL.LowerMarginal
