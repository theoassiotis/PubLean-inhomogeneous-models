module

public import KM.MultilevelGibbsTransfer
public import KM.CanonicalGibbsLaw
public import KM.InfiniteAlternating

/-! The actual bounded alternating push-block laws are the constructed
canonical Gibbs laws, at every finite depth and nonnegative time. The
infinite process has these canonical finite-depth fixed-time marginals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM.MultilevelCanonicalGibbs

@[simp] theorem packed_chamber_eq (E : BoundedPaths.Environment) (k : ℕ) :
    PackedSpectralLaw.packed E k = GibbsPacked.packedRow E.rates E.halfLine k := rfl

/-- The spectral-density presentation is the actual original Doob row PMF. -/
theorem originalTopPMF_eq_top (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    GibbsEvolution.originalTopPMF E n t ht (GibbsPacked.packedRow E.rates E.halfLine (n + 1)) =
      CanonicalGibbsLaw.top E false n t ht := by
  apply PMF.ext
  intro y
  rw [GibbsEvolution.originalTopPMF_apply, CanonicalGibbsLaw.top_apply]
  rfl

/-- The spectral-density presentation is the actual killed-dual Doob row PMF. -/
theorem dualTopPMF_eq_top (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    TwoRowGibbsEvolution.dualTopPMF E n t ht (GibbsPacked.packedRow E.rates E.halfLine (n + 1)) =
      CanonicalGibbsLaw.top E true n t ht := by
  apply PMF.ext
  intro y
  rw [TwoRowGibbsEvolution.dualTopPMF_apply, CanonicalGibbsLaw.top_apply]
  rfl

/-- Actual packed alternating evolution equals the actual canonical original
Gibbs law, without a Gibbs-preservation assumption. -/
theorem original_kernel (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 1)) :
    BoundedAlternating.kernel E (2 * n + 1) t (packed (2 * n + 1)) a =
      (CanonicalGibbsLaw.original E n t ht a).toReal := by
  rw [MultilevelGibbsTransfer.packed_original_evolution, originalTopPMF_eq_top]
  rfl

/-- Actual packed alternating evolution equals the actual canonical dual
Gibbs law, with the array's reflecting wall and dual top h-transform retained. -/
theorem dual_kernel (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 2)) :
    BoundedAlternating.kernel E (2 * n + 2) t (packed (2 * n + 2)) a =
      (CanonicalGibbsLaw.dual E n t ht a).toReal := by
  rw [MultilevelGibbsTransfer.packed_dual_evolution, dualTopPMF_eq_top]
  rfl

theorem original_mass (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 1)) :
    ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 1) t (packed (2 * n + 1)) a) =
      CanonicalGibbsLaw.original E n t ht a := by
  rw [original_kernel, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

theorem dual_mass (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 2)) :
    ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 2) t (packed (2 * n + 2)) a) =
      CanonicalGibbsLaw.dual E n t ht a := by
  rw [dual_kernel, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- The constructed infinite array's odd-depth marginal is the actual
canonical Gibbs probability at each nonnegative time. -/
theorem infinite_original_marginal (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 1)) :
    InfiniteAlternating.fixedTimeLaw E t {b | restrictArray (2 * n + 1) b = a} =
      CanonicalGibbsLaw.original E n t ht a := by
  rw [InfiniteAlternating.fixedTimeLaw_finite E t ht,
    ← AlternatingBoxComparison.kernel_eq_pushBlockMass E t ht, original_mass]

/-- The constructed infinite array's even-depth marginal is the actual
canonical dual Gibbs probability. -/
theorem infinite_dual_marginal (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 2)) :
    InfiniteAlternating.fixedTimeLaw E t {b | restrictArray (2 * n + 2) b = a} =
      CanonicalGibbsLaw.dual E n t ht a := by
  rw [InfiniteAlternating.fixedTimeLaw_finite E t ht,
    ← AlternatingBoxComparison.kernel_eq_pushBlockMass E t ht, dual_mass]

#print axioms originalTopPMF_eq_top
#print axioms dualTopPMF_eq_top
#print axioms original_kernel
#print axioms dual_kernel
#print axioms infinite_original_marginal
#print axioms infinite_dual_marginal

end KM.MultilevelCanonicalGibbs
