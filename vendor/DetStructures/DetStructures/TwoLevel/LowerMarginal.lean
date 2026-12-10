module
public import DetStructures.TwoLevel.LowerMarginal.Cutoff

/-! Proposition 2.15, equation (16): integrating the upper endpoints of the
actual two-level determinant gives the lower Karlin--McGregor kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators Topology
namespace DetStructures.TL

/-- The signed determinant sum converges absolutely; no positivity or
semigroup representation of the two-level kernel is assumed. -/
theorem lower_marginal_hasSum_raw (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (y : Row n) (v : W n) (x : Row (n + 1)) :
    HasSum (fun z : W (n + 1) =>
      if Interlaces v.val z.val then twoKernel E n t y v.val x z.val else 0)
      (karlinMcGregor E n t y v.val) := by
  let f : W (n + 1) → ℝ := fun z =>
    if Interlaces v.val z.val then twoKernel E n t y v.val x z.val else 0
  have hs : Summable f := twoKernel_upper_fibre_summable E n t ht y v.val x
  have hlarge : ∀ᶠ B : ℕ in atTop, ∀ i : Fin n, v.val i + 1 ≤ B := by
    filter_upwards [eventually_ge_atTop (Finset.univ.sup (fun i : Fin n => v.val i + 1))]
      with B hB i
    exact (Finset.le_sup (Finset.mem_univ i)).trans hB
  have heq : (fun B : ℕ => ∑ z ∈ KM.CountableCauchyBinet.box (n + 1) B, f z) =ᶠ[atTop]
      LowerMarginal.cutoffDet E n t y v.val x := by
    filter_upwards [hlarge] with B hB
    exact LowerMarginal.finite_upper_cutoff_sum E n t y v x B hB
  have hd := Filter.Tendsto.congr' heq.symm
    (LowerMarginal.cutoffDet_tendsto E n t ht y v.val x)
  have hvalue : (∑' z, f z) = karlinMcGregor E n t y v.val :=
    tendsto_nhds_unique (hs.hasSum.comp (KM.CountableCauchyBinet.box_tendsto (n + 1))) hd
  exact hs.hasSum_iff.mpr hvalue

theorem lower_marginal_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (q : TwoLevel n) (v : W n) :
    HasSum (fun z : W (n + 1) => if Interlaces v.val z.val then
      twoKernel E n t (lowerRow q) v.val (upperRow q) z.val else 0)
      (karlinMcGregor E n t (lowerRow q) v.val) :=
  lower_marginal_hasSum_raw E t ht (lowerRow q) v (upperRow q)

theorem lower_marginal (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (q : TwoLevel n) (v : W n) :
    (∑' z : W (n + 1), if Interlaces v.val z.val then
      twoKernel E n t (lowerRow q) v.val (upperRow q) z.val else 0) =
      karlinMcGregor E n t (lowerRow q) v.val := (lower_marginal_hasSum E t ht q v).tsum_eq

end DetStructures.TL
