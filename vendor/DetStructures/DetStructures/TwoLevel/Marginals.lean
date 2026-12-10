module
public import DetStructures.TwoLevel.Marginals.FiniteSum

/-! Proposition 2.16, equation (17): the upper marginal link intertwining. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

theorem link_weighted_hasSum (E : Environment) {n : ℕ} (x : W (n + 1)) (f : Row n → ℝ) :
    HasSum (fun y : W n => link E x.val y.val * f y.val)
      (∑ y ∈ interlacingRows x.val, (∏ i, (E.rate (y i))⁻¹) * f y) := by
  have hsraw : Summable (fun y : Row n => link E x.val y * f y) := by
    apply summable_of_ne_finset_zero (s := interlacingRows x.val)
    intro y hy
    have hy' := (mem_interlacingRows x.val y).not.mp hy
    simp [link, hy']
  have hs : Summable (fun y : W n => link E x.val y.val * f y.val) := hsraw.subtype _
  apply hs.hasSum_iff.mpr
  have he : (∑' y : W n, link E x.val y.val * f y.val) =
      ∑' y : Row n, if StrictMono y then link E x.val y * f y else 0 := by
    simpa only [W, Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
      tsum_subtype {y : Row n | StrictMono y} (fun y => link E x.val y * f y)
  rw [he, tsum_eq_sum (s := interlacingRows x.val)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hy' := (mem_interlacingRows x.val y).mp hy
    simp [interlaces_strictMono x.property hy', link, hy']
  · intro y hy
    have hy' := (mem_interlacingRows x.val y).not.mp hy
    simp [link, hy']

/-- The actual two-level determinant, with a justified finite initial-row sum. -/
theorem link_twoKernel_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (q' : TwoLevel n) :
    HasSum (fun y : W n => link E x.val y.val *
      twoKernel E n t y.val (lowerRow q') x.val (upperRow q'))
      (karlinMcGregor E (n + 1) t x.val (upperRow q') *
        link E (upperRow q') (lowerRow q')) := by
  have h := link_weighted_hasSum E x
    (fun y => twoKernel E n t y (lowerRow q') x.val (upperRow q'))
  rw [link_twoKernel_finite_sum E t ht] at h
  have hlink : link E (upperRow q') (lowerRow q') = ∏ i, (E.rate (lowerRow q' i))⁻¹ := by
    simp only [link, show Interlaces (lowerRow q') (upperRow q') from q'.property, ↓reduceIte]
  rw [hlink]
  exact h

theorem link_twoKernel (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (q' : TwoLevel n) :
    (∑' y : W n, link E x.val y.val *
      twoKernel E n t y.val (lowerRow q') x.val (upperRow q')) =
      karlinMcGregor E (n + 1) t x.val (upperRow q') *
        link E (upperRow q') (lowerRow q') := (link_twoKernel_hasSum E t ht x q').tsum_eq

end DetStructures.TL
