module
public import DetStructures.TwoLevel.Marginals.BlockAlgebra

/-! Finite row-multilinearity and telescoping for Proposition 2.16. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

def lowerDet (E : Environment) (t : ℝ) {n : ℕ} (x z : Row (n + 1)) (v : Row n) :
    MultilinearMap ℝ (fun _ : Fin n => (Fin (n + 1) ⊕ Fin n) → ℝ) ℝ :=
  (Matrix.detRowAlternating.toMultilinearMap.currySum)
    (fun i => Sum.elim (upperBlock E t x z i) (rightBlock E t x v i))

theorem integrated_lowerRow (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (z : Row (n + 1)) (v : Row n) (i : Fin n) :
    (∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
      (E.rate k)⁻¹ • lowerRowBlock E t z v k) =
      Sum.elim ((adjacentDifference n * upperBlock E t x.val z) i)
        (integratedRight E t x.val v i) := by
  funext j
  have hab := x.property.monotone (Fin.castSucc_le_succ i)
  cases j with
  | inl j =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lowerRowBlock, Sum.elim_inl]
    rw [adjacentDifference_mul]
    have hstep (k : ℕ) :
        (E.rate k)⁻¹ * (-E.rate k * (birth E t (k + 1) (z j) - birth E t k (z j))) =
          -(birth E t (k + 1) (z j) - birth E t k (z j)) := by
      have hk : E.rate k ≠ 0 := (rate_pos E k).ne'
      field_simp
    simp_rw [hstep]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (fun k => birth E t k (z j)) hab]
    dsimp only [upperBlock]
    ring
  | inr j =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lowerRowBlock, Sum.elim_inr,
      integratedRight]
    exact IT.birth_interval_sum E t ht _ _ _ hab

theorem link_twoKernel_finite_sum (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (z : Row (n + 1)) (v : Row n) :
    (∑ y ∈ interlacingRows x.val, (∏ i, (E.rate (y i))⁻¹) * twoKernel E n t y v x.val z) =
      karlinMcGregor E (n + 1) t x.val z * (∏ j, (E.rate (v j))⁻¹) := by
  let L := lowerDet E t x.val z v
  have hexpand : L (fun i => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
      (E.rate k)⁻¹ • lowerRowBlock E t z v k) =
      ∑ y ∈ interlacingRows x.val, (∏ i, (E.rate (y i))⁻¹) * twoKernel E n t y v x.val z := by
    rw [L.map_sum_finset]
    apply Finset.sum_congr rfl
    intro y _
    rw [L.map_smul_univ]
    rfl
  rw [← hexpand]
  have hrows : (fun i => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
      (E.rate k)⁻¹ • lowerRowBlock E t z v k) =
      (fun i => Sum.elim ((adjacentDifference n * upperBlock E t x.val z) i)
        (integratedRight E t x.val v i)) := by
    funext i
    exact integrated_lowerRow E t ht x z v i
  rw [hrows]
  change (Matrix.fromBlocks (upperBlock E t x.val z) (rightBlock E t x.val v)
    (adjacentDifference n * upperBlock E t x.val z) (integratedRight E t x.val v)).det = _
  rw [integratedRight_eq, det_fromBlocks_shear, Matrix.det_diagonal]
  rfl

end DetStructures.TL
