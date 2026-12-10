module

public import KM.CompactCorrelationLimits

/-! The countable correlation limit at the literal source `Point` carrier.
Every finite source observation list fits in an actual finite prefix. This
module does not identify the cutoff kernels with the source contour kernel.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology
namespace KM.SourceCorrelationLimits
open CountableGibbsCorrelations

@[simp] theorem ofHeight_level_height (l : Level) : Level.ofHeight l.height = l := by
  cases l with
  | original n =>
    simp only [Level.height, Level.ofHeight, ite_eq_left (by omega : (2 * n) % 2 = 0),
      show 2 * n / 2 = n by omega]
  | dual n =>
    simp only [Level.height, Level.ofHeight, ite_eq_right (by omega : (2 * n + 1) % 2 ≠ 0),
      show (2 * n + 1) / 2 = n by omega]

def finitePoint {d : ℕ} (z : Point) (hz : z.1.height < d) : Fin d × ℕ :=
  (⟨z.1.height, hz⟩, z.2)

@[simp] theorem sourcePoint_finitePoint {d : ℕ} (z : Point) (hz : z.1.height < d) :
    sourcePoint (finitePoint z hz) = z := by
  simp only [sourcePoint, finitePoint, ofHeight_level_height, Prod.mk.eta]

theorem finitePointList_injective {d k : ℕ} (z : Fin k → Point)
    (hz : Function.Injective z) (hd : ∀ i, (z i).1.height < d) :
    Function.Injective (fun i => finitePoint (z i) (hd i)) := by
  intro i j he
  apply hz
  simpa only [sourcePoint_finitePoint] using congrArg sourcePoint he

theorem exists_original_depth {k : ℕ} (z : Fin k → Point) :
    ∃ n : ℕ, ∀ i, (z i).1.height < 2 * n + 1 := by
  refine ⟨Finset.univ.sup (fun i => (z i).1.height) + 1, ?_⟩
  intro i
  have hi := Finset.le_sup (s := Finset.univ) (f := fun i => (z i).1.height) (Finset.mem_univ i)
  omega

/-- Every distinct finite source observation list has its actual packed-law
correlation recovered as a finite-window inverse-Gram determinant limit.
The compactness hypothesis supplies the rate bound; no bounded-rate premise
or preferred choice of the packed probability law is added. -/
theorem correlations_limit {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {μ : Measure InfiniteState} (hμ : PackedLaw R t μ)
    {k : ℕ} (z : Fin k → Point) (hz : Function.Injective z)
    (n : ℕ) (hd : ∀ i, (z i).1.height < 2 * n + 1)
    (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      originalCutoffKernel (CompactPaths.environment hR hL hw hc) t B Q n
        (finitePoint (z i) (hd i)) (finitePoint (z j) (hd j))).det) atTop
      (𝓝 (μ.real {a | ∀ i, Occupied a (z i)})) := by
  have h := CompactCorrelationLimits.original_correlations_limit hR hL hw hc n t ht hμ Q hQ
    (fun i => finitePoint (z i) (hd i)) (finitePointList_injective z hz hd)
  simpa only [infiniteInclusionEvent, sourcePoint_finitePoint] using h

end KM.SourceCorrelationLimits
