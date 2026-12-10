module

public import InhomogeneousModels.MixedPackedLaw
public import InhomogeneousModels.DiscreteRowCorrelationsHistory
public import InhomogeneousModels.Edges

/-! Literal finite occupation events for the actual mixed packed array law
of Theorem 2.9, arXiv:2310.18055v2. The countable-atom identity uses only the
checked cylinder law. No determinant, Gibbs or correlation formula is used.
The only imported correlation-module helper is the generic measure-theoretic
`observation_test_hasSum`, valid for any finite measure and countable observation. -/
@[expose] public section
open MeasureTheory Set
open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace MixedPackedLaw

/-- Convert zero-based finite row storage to the source's positive level. -/
def arraySiteOfFiniteSite {N : ℕ} (q : FiniteArraySite N) : ArraySite :=
  (⟨q.1.val+1, by omega⟩,q.2)

/-- Restrict a source site to any depth that contains its positive level. -/
def finiteSiteAtDepth {N : ℕ} (q : ArraySite) (hq : q.1.val ≤ N) : FiniteArraySite N :=
  (⟨q.1.val-1, by have := q.1.property; omega⟩,q.2)

@[simp] theorem arraySiteOfFiniteSite_atDepth {N : ℕ} (q : ArraySite) (hq : q.1.val ≤ N) :
    arraySiteOfFiniteSite (finiteSiteAtDepth q hq) = q := by
  apply Prod.ext
  · apply Subtype.ext
    dsimp [arraySiteOfFiniteSite, finiteSiteAtDepth]
    have := q.1.property
    omega
  · rfl

theorem arraySiteOfFiniteSite_injective (N : ℕ) : Function.Injective (@arraySiteOfFiniteSite N) := by
  intro q r h
  apply Prod.ext
  · apply Fin.ext
    have he := congrArg (fun p : ArraySite => p.1.val) h
    dsimp [arraySiteOfFiniteSite] at he
    omega
  · exact congrArg (fun p : ArraySite => p.2) h

/-- Every physical coordinate and its pointwise occupation are preserved.
The source level is one more than the zero-based finite row index. -/
theorem arrayOccupies_finiteSite_iff (y : InfiniteArray) {N : ℕ} (q : FiniteArraySite N) :
    arrayOccupies y (arraySiteOfFiniteSite q) ↔ finiteArrayOccupies (y.truncate N) q := by
  simp [arrayOccupies, arraySiteOfFiniteSite, finiteArrayOccupies, InfiniteArray.truncate, truncateRaw]

theorem arrayOccupies_truncate_iff (y : InfiniteArray) {N : ℕ} (q : ArraySite) (hq : q.1.val ≤ N) :
    arrayOccupies y q ↔ finiteArrayOccupies (y.truncate N) (finiteSiteAtDepth q hq) := by
  simpa only [arraySiteOfFiniteSite_atDepth] using
    arrayOccupies_finiteSite_iff y (finiteSiteAtDepth q hq)

/-- Any test on the actual depth-N array is the sum of its literal cylinder
masses. The finite-depth law has total mass one and no conditioning is used. -/
theorem packedMixedMeasure_test_hasSum (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    (N : ℕ) (test : Array N → Prop) :
    HasSum (fun z : Array N => if test z then packedTerminalMass a α β t z else 0)
      (((packedMixedMeasure a α β t hα hβ) {y | test (y.truncate N)}).toReal) := by
  simpa only [packedMixedMeasure_cylinder] using
    observation_test_hasSum (packedMixedMeasure a α β t hα hβ)
      (fun y => y.truncate N) (ArrayTower.truncate_measurable N) test

/-- Finite families may contain repeated tests: the literal conjunction is
idempotent and no injectivity hypothesis is needed for this probability identity. -/
theorem packedMixedMeasure_finiteOccupation_hasSum (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    {N k : ℕ} (sites : Fin k → FiniteArraySite N) :
    HasSum (fun z : Array N => if ∀ i, finiteArrayOccupies z (sites i) then
      packedTerminalMass a α β t z else 0)
      (((packedMixedMeasure a α β t hα hβ)
        {y | ∀ i, arrayOccupies y (arraySiteOfFiniteSite (sites i))}).toReal) := by
  have he : {y : InfiniteArray | ∀ i, arrayOccupies y (arraySiteOfFiniteSite (sites i))} =
      {y | ∀ i, finiteArrayOccupies (y.truncate N) (sites i)} := by
    ext y
    simp only [mem_ofPred_eq, arrayOccupies_finiteSite_iff]
  rw [he]
  convert packedMixedMeasure_test_hasSum a α β t hα hβ N (fun z => ∀ i, finiteArrayOccupies z (sites i)) using 1
  funext z
  by_cases hz : ∀ i, finiteArrayOccupies z (sites i) <;> simp [hz]

                                                                          
theorem packedMixedMeasure_finiteSet_hasSum (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    {N : ℕ} (sites : Finset (FiniteArraySite N)) :
    HasSum (fun z : Array N => if ∀ q ∈ sites, finiteArrayOccupies z q then
      packedTerminalMass a α β t z else 0)
      (((packedMixedMeasure a α β t hα hβ)
        {y | ∀ q ∈ sites, arrayOccupies y (arraySiteOfFiniteSite q)}).toReal) := by
  have he : {y : InfiniteArray | ∀ q ∈ sites, arrayOccupies y (arraySiteOfFiniteSite q)} =
      {y | ∀ q ∈ sites, finiteArrayOccupies (y.truncate N) q} := by
    ext y
    simp only [mem_ofPred_eq, arrayOccupies_finiteSite_iff]
  rw [he]
  convert packedMixedMeasure_test_hasSum a α β t hα hβ N (fun z => ∀ q ∈ sites, finiteArrayOccupies z q) using 1
  funext z
  simp

/-- Replacing a family by its finite image removes duplicates without changing
any occupation event, exactly as the finite virtual-row point process requires. -/
theorem occupation_image_iff {N k : ℕ} (sites : Fin k → FiniteArraySite N) (z : Array N) :
    (∀ q ∈ Finset.univ.image sites, finiteArrayOccupies z q) ↔ ∀ i, finiteArrayOccupies z (sites i) := by
  simp

theorem infinite_occupation_image_iff {k : ℕ} (sites : Fin k → ArraySite) (y : InfiniteArray) :
    (∀ q ∈ Finset.univ.image sites, arrayOccupies y q) ↔ ∀ i, arrayOccupies y (sites i) := by
  simp

/-- The actual inclusion event can be evaluated at every depth containing all
its tested positive levels, without any injectivity requirement. -/
theorem packedMixedMeasure_occupation_hasSum_at_depth (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    {k : ℕ} (sites : Fin k → ArraySite) (N : ℕ) (hdepth : ∀ i, (sites i).1.val ≤ N) :
    HasSum (fun z : Array N => if ∀ i, finiteArrayOccupies z (finiteSiteAtDepth (sites i) (hdepth i)) then
      packedTerminalMass a α β t z else 0)
      (((packedMixedMeasure a α β t hα hβ) {y | ∀ i, arrayOccupies y (sites i)}).toReal) := by
  simpa only [arraySiteOfFiniteSite_atDepth] using
    packedMixedMeasure_finiteOccupation_hasSum a α β t hα hβ
      (fun i => finiteSiteAtDepth (sites i) (hdepth i))

/-- A canonical depth that contains every member of a finite test family. -/
def occupationDepth {k : ℕ} (sites : Fin k → ArraySite) : ℕ :=
  Finset.univ.sup (fun i => (sites i).1.val)

theorem le_occupationDepth {k : ℕ} (sites : Fin k → ArraySite) (i : Fin k) :
    (sites i).1.val ≤ occupationDepth sites := by
  exact Finset.le_sup (f := fun i => (sites i).1.val) (Finset.mem_univ i)

theorem occupationDepth_pos {k : ℕ} (sites : Fin (k+1) → ArraySite) :
    0 < occupationDepth sites := (sites 0).1.property.trans_le (le_occupationDepth sites 0)

theorem packedMixedMeasure_occupation_tsum (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    {k : ℕ} (sites : Fin k → ArraySite) :
    (((packedMixedMeasure a α β t hα hβ) {y | ∀ i, arrayOccupies y (sites i)}).toReal) =
      ∑' z : Array (occupationDepth sites),
        if ∀ i, finiteArrayOccupies z (finiteSiteAtDepth (sites i) (le_occupationDepth sites i)) then
          packedTerminalMass a α β t z else 0 :=
  (packedMixedMeasure_occupation_hasSum_at_depth a α β t hα hβ sites _ (le_occupationDepth sites)).tsum_eq.symm

theorem finiteSitesAtDepth_injective {k N : ℕ} (sites : Fin k → ArraySite)
    (hdepth : ∀ i, (sites i).1.val ≤ N) (hinj : Function.Injective sites) :
    Function.Injective (fun i => finiteSiteAtDepth (sites i) (hdepth i)) := by
  intro i j hij
  apply hinj
  simpa only [arraySiteOfFiniteSite_atDepth] using congrArg arraySiteOfFiniteSite hij

end MixedPackedLaw
end InhomogeneousModels
