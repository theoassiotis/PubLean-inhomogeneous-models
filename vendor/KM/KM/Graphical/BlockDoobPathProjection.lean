module

public import KM.Graphical.BlockDoobPathMarkov
public import KM.Graphical.BlockDoobProjectionFDD
public import KM.AdmissibleDoobPathLaw

/-! The upper coordinate of the actual normalized two-level paths, started
from the source link, has the law of the actual single-level Doob process.
The conditional link is a statement about values of those path laws. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open DetStructures (CountingProbability StochasticSemigroup fdd delta)
open AdmissibleDoobHorizon (Eigenfunction)
open AdmissibleKilledProcess (chamberLive liveChamber)
open DoobUnitPathChain (restrictPath restrictPath_measurable LiveThrough)
open DoobUnitPathChainFiniteHistory (measurableSet_cylinder)

section Mixture

variable {α : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]

def initialMixture (ν : α → ℝ) (μ : α → Measure (Segment α)) : Measure (Segment α) :=
  Measure.sum (fun a => ENNReal.ofReal (ν a) • μ a)

theorem initialMixture_apply (ν : α → ℝ) (μ : α → Measure (Segment α))
    (D : Set (Segment α)) (hD : MeasurableSet D) :
    initialMixture ν μ D = ∑' a, ENNReal.ofReal (ν a) * μ a D := by
  rw [initialMixture, Measure.sum_apply _ hD]
  rfl

theorem initialMixture_probability (ν : α → ℝ) (hν : CountingProbability ν)
    (μ : α → Measure (Segment α)) (hμ : ∀ a, IsProbabilityMeasure (μ a)) :
    IsProbabilityMeasure (initialMixture ν μ) := by
  refine ⟨?_⟩
  rw [initialMixture_apply ν μ univ MeasurableSet.univ]
  simp_rw [(hμ _).measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hν.1 hν.2.1, hν.2.2, ENNReal.ofReal_one]

theorem ae_initialMixture [Countable α] (ν : α → ℝ) (μ : α → Measure (Segment α))
    {P : Segment α → Prop} (hP : ∀ a, ∀ᵐ f ∂μ a, P f) :
    ∀ᵐ f ∂initialMixture ν μ, P f := by
  rw [initialMixture, Measure.ae_sum_iff]
  intro a
  exact Measure.ae_smul_measure (hP a) (ENNReal.ofReal (ν a))

theorem initialMixture_fdd [MeasurableSingletonClass (Option α)]
    (ν : α → ℝ) (hν : CountingProbability ν) (μ : α → Measure (Segment α))
    (K : ℝ → α → α → ℝ) (hK : StochasticSemigroup K)
    (hfdd : ∀ a (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times → ∀ z,
      μ a (DoobUnitPathChainFiniteHistory.cylinder times z) =
        ENNReal.ofReal (fdd K (delta a) (fun i => (times i : ℝ)) z))
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (z : Fin (m+1) → α) :
    initialMixture ν μ (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ENNReal.ofReal (fdd K ν (fun i => (times i : ℝ)) z) := by
  rw [initialMixture_apply ν μ _ (measurableSet_cylinder _ _)]
  simp_rw [hfdd _ m times ht z, DetStructures.Path.fdd_delta,
    ← ENNReal.ofReal_mul (hν.1 _), ← mul_assoc]
  let q := ∏ j : Fin m, K ((times j.succ : ℝ) - times j.castSucc) (z j.castSucc) (z j.succ)
  have hq : 0 ≤ q := Finset.prod_nonneg fun j _ => hK.1 _
    (sub_nonneg.mpr (show (times j.castSucc : ℝ) ≤ times j.succ from ht j.castSucc_le_succ)) _ _
  have hn (a : α) : 0 ≤ ν a * K (times 0) a (z 0) :=
    mul_nonneg (hν.1 a) (hK.1 _ (times 0).2 _ _)
  have hs₀ : Summable (fun a => ν a * K (times 0) a (z 0)) := by
    apply Summable.of_nonneg_of_le hn _ hν.2.1
    intro a
    have hle : K (times 0) a (z 0) ≤ 1 := by
      rw [← (hK.2.1 _ (times 0).2 a).2]
      exact (hK.2.1 _ (times 0).2 a).1.le_tsum _ (fun y _ => hK.1 _ (times 0).2 a y)
    exact mul_le_of_le_one_right (hν.1 a) hle
  change (∑' a, ENNReal.ofReal ((ν a * K (times 0) a (z 0)) * q)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hn a) hq) (hs₀.mul_right q),
    tsum_mul_right, fdd]

end Mixture

section Projection

variable {α β : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [TopologicalSpace (Option β)] [MeasurableSpace (Option β)] [DiscreteTopology (Option α)]
  [MeasurableSingletonClass (Option α)] [MeasurableSingletonClass (Option β)] [Countable α]

def projectPath (p : α → β) (f : Segment α) : Segment β :=
  ⟨fun t => (PathSpace.eval t f).map p, f.2.continuous_comp (continuous_of_discreteTopology (f := Option.map p))⟩

omit [MeasurableSpace (Option α)] [MeasurableSpace (Option β)]
    [MeasurableSingletonClass (Option α)] [MeasurableSingletonClass (Option β)] [Countable α] in
@[simp] theorem projectPath_eval (p : α → β) (t : ℝ) (f : Segment α) :
    PathSpace.eval t (projectPath p f) = (PathSpace.eval t f).map p := rfl

omit [MeasurableSingletonClass (Option β)] in
theorem projectPath_measurable (p : α → β) : Measurable (projectPath p) :=
  (Measurable.of_eval fun t => (measurable_of_countable (Option.map p)).comp
    (PathSpace.measurable_eval t)).subtype_mk

theorem projected_cylinder_mass (p : α → β) (μ : Measure (Segment α))
    (hlive : ∀ᵐ f ∂μ, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → β) :
    (μ.map (projectPath p)) (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ∑' y : Fin (m+1) → α, if (fun i => p (y i)) = z then
        μ (DoobUnitPathChainFiniteHistory.cylinder times y) else 0 := by
  classical
  let A (y : Fin (m+1) → α) : Set (Segment α) := if (fun i => p (y i)) = z then
    DoobUnitPathChainFiniteHistory.cylinder times y else ∅
  have hm (y : Fin (m+1) → α) : MeasurableSet (A y) := by
    unfold A
    split_ifs
    · exact measurableSet_cylinder _ _
    · exact MeasurableSet.empty
  have hdisj : Pairwise (fun y w => Disjoint (A y) (A w)) := by
    intro y w hyw
    apply disjoint_left.2
    intro f hy hw
    by_cases hp : (fun i => p (y i)) = z
    · by_cases hp' : (fun i => p (w i)) = z
      · simp only [A, hp, hp', ↓reduceIte] at hy hw
        exact hyw (funext fun i => Option.some.inj ((hy i).symm.trans (hw i)))
      · simp [A, hp'] at hw
    · simp [A, hp] at hy
  rw [Measure.map_apply (projectPath_measurable p) (measurableSet_cylinder _ _)]
  have he : (projectPath p ⁻¹' DoobUnitPathChainFiniteHistory.cylinder times z) =ᵐ[μ]
      (⋃ y, A y) := by
    filter_upwards [hlive] with f hf
    apply propext
    constructor
    · intro h
      let observe (i : Fin (m+1)) := PathSpace.eval (times i) f
      have hsome (i : Fin (m+1)) : ∃ y : α, observe i = some y :=
        Option.ne_none_iff_exists'.mp (hf (times i) (times i).2)
      choose y hy using hsome
      have hproj : (fun i => p (y i)) = z := by
        funext i
        apply Option.some.inj
        have hi : (observe i).map p = some (z i) := h i
        rwa [hy i] at hi
      apply mem_iUnion.mpr
      refine ⟨y, ?_⟩
      simpa only [A, hproj, ↓reduceIte, DoobUnitPathChainFiniteHistory.cylinder, mem_ofPred_eq] using hy
    · intro h
      obtain ⟨y,hy⟩ := mem_iUnion.mp h
      by_cases hproj : (fun i => p (y i)) = z
      · simp only [A, hproj, ↓reduceIte] at hy
        intro i
        change (PathSpace.eval (times i) f).map p = some (z i)
        rw [hy i, Option.map_some, congrFun hproj i]
      · simp [A, hproj] at hy
  rw [measure_congr he, measure_iUnion hdisj hm]
  apply tsum_congr
  intro y
  by_cases hp : (fun i => p (y i)) = z <;> simp [A, hp]

/-- Passing the source's genuine summable projected FDD to the actual
projected mixture of path measures. The tag allows the source chamber to
be represented as the live state type of an existing path space. -/
theorem initialMixture_projected_fdd {X : Type*} [DecidableEq X] (p : α → X) (tag : X → β)
    (htag : Function.Injective tag)
    (ν : α → ℝ) (hν : CountingProbability ν) (μ : α → Measure (Segment α))
    (hlive : ∀ a, ∀ᵐ f ∂μ a, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    (K : ℝ → α → α → ℝ) (hK : StochasticSemigroup K)
    (hfdd : ∀ a (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times → ∀ z,
      μ a (DoobUnitPathChainFiniteHistory.cylinder times z) =
        ENNReal.ofReal (fdd K (delta a) (fun i => (times i : ℝ)) z))
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (z : Fin (m+1) → X)
    (q : ℝ) (hs : HasSum (fun y : Fin (m+1) → α => if (fun i => p (y i)) = z then
      fdd K ν (fun i => (times i : ℝ)) y else 0) q) :
    ((initialMixture ν μ).map (projectPath (tag ∘ p)))
      (DoobUnitPathChainFiniteHistory.cylinder times (tag ∘ z)) = ENNReal.ofReal q := by
  rw [projected_cylinder_mass _ _ (ae_initialMixture ν μ hlive)]
  simp_rw [initialMixture_fdd ν hν μ K hK hfdd times ht]
  have htag' (y : Fin (m+1) → α) : (fun i => (tag ∘ p) (y i)) = tag ∘ z ↔ (fun i => p (y i)) = z :=
    ⟨fun h => funext (fun i => htag (congrFun h i)), fun h => funext (fun i => congrArg tag (congrFun h i))⟩
  simp_rw [htag']
  have hn := DetStructures.MarkovFunctions.fdd_countingProbability K
    (BlockDoobProjectionFDD.stochastic_row K hK) hν m (fun i => (times i : ℝ))
    (fun i => (times i).2) (fun _ _ hij => ht hij)
  have he (y : Fin (m+1) → α) : (if (fun i => p (y i)) = z then
      ENNReal.ofReal (fdd K ν (fun i => (times i : ℝ)) y) else 0) =
        ENNReal.ofReal (if (fun i => p (y i)) = z then fdd K ν (fun i => (times i : ℝ)) y else 0) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ hs.summable, hs.tsum_eq]
  intro y
  split_ifs
  · exact hn.1 y
  · rfl

end Projection

/-- Joint upward process with the source's normalized upper-fibre initial law. -/
def upLinkedPathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) : Measure (Segment (UpState R n)) :=
  initialMixture (upLink R h x) (upPathLaw R hA he)

/-- Joint equal-size process with the source's normalized initial fibre. -/
def sameLinkedPathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (x : Chamber R.lattice n) : Measure (Segment (SameState R n)) :=
  initialMixture (sameLink R h x) (samePathLaw R hA he)

instance upLinkedPathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) : IsProbabilityMeasure (upLinkedPathLaw R hA he x) :=
  initialMixture_probability _ (upLink_probability R hA.1 h he.1 x) _ (fun _ => inferInstance)

theorem sameLinkedPathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) : IsProbabilityMeasure (sameLinkedPathLaw R hA he x) :=
  initialMixture_probability _ (sameLink_probability R hA.1 h he.1 hf x) _ (fun _ => inferInstance)

private theorem chamberLive_injective (R : Rates) (n : ℕ) : Function.Injective (@chamberLive R n) :=
  fun _ _ he => by simpa only [AdmissibleKilledProcess.liveChamber_chamberLive] using congrArg liveChamber he

theorem upLinkedPathLaw_projected_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → Chamber R.lattice (n+1)) :
    ((upLinkedPathLaw R hA he x).map (projectPath (chamberLive ∘ UpState.x)))
      (AdmissibleDoobFDD.cylinder times z) =
      ENNReal.ofReal (fdd (upTopKernel R h c) (delta x) (fun i => (times i : ℝ)) z) :=
  initialMixture_projected_fdd UpState.x chamberLive (chamberLive_injective R (n+1))
    (upLink R h x) (upLink_probability R hA.1 h he.1 x) (upPathLaw R hA he)
    (ae_upPathLaw_live R hA he) (upKernelH R h c) (upKernelH_stochasticSemigroup R hA he)
    (fun a _ => upPathLaw_fdd R hA he a) times ht z _
    (BlockDoobProjectionFDD.proposition215_fdd R hA he x times ht z)

theorem sameLinkedPathLaw_projected_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (ht : Monotone times) (z : Fin (m+1) → Chamber R.lattice n) :
    ((sameLinkedPathLaw R hA he x).map (projectPath (chamberLive ∘ SameState.x)))
      (AdmissibleDoobFDD.cylinder times z) =
      ENNReal.ofReal (fdd (sameTopKernel R h c) (delta x) (fun i => (times i : ℝ)) z) :=
  initialMixture_projected_fdd SameState.x chamberLive (chamberLive_injective R n)
    (sameLink R h x) (sameLink_probability R hA.1 h he.1 hf x) (samePathLaw R hA he)
    (ae_samePathLaw_live R hA he) (sameKernelH R h c) (sameKernelH_stochasticSemigroup R hA he)
    (fun a _ => samePathLaw_fdd R hA he a) times ht z _
    (BlockDoobProjectionFDD.theorem216_fdd R hA he hf x times ht z)

#print axioms upLinkedPathLaw_projected_fdd
#print axioms sameLinkedPathLaw_projected_fdd

end KM.Graphical.BlockDoobPathHistory
