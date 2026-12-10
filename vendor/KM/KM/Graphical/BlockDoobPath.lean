module

public import KM.Graphical.BlockDoobPathFDD

/-! The normalized two-level Markov path laws on the whole time axis. The
closed unit paths are sampled from the actual clock mixtures and explicitly
glued at their matching endpoints. Each whole closed restriction agrees
with its terminal-tilted graphical construction. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open AdmissibleDoobHorizon (Eigenfunction)
open DoobUnitPathChain (restrictPath)

def upPathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n) :
    Measure (Segment (UpState R n)) :=
  DoobUnitPathChain.pathLaw (upHorizonLaw R hA h c 1) (upHorizonLaw_probability R hA he 1) a

def samePathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n) :
    Measure (Segment (SameState R n)) :=
  DoobUnitPathChain.pathLaw (sameHorizonLaw R hA h c 1) (sameHorizonLaw_probability R hA he 1) a

instance upPathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n) :
    IsProbabilityMeasure (upPathLaw R hA he a) := by unfold upPathLaw; infer_instance

instance samePathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n) :
    IsProbabilityMeasure (samePathLaw R hA he a) := by unfold samePathLaw; infer_instance

theorem ae_upPathLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n) :
    ∀ᵐ f ∂upPathLaw R hA he a, PathSpace.eval 0 f = some a :=
  DoobUnitPathChain.ae_path_initial _ _ (upHorizonLaw_initial R hA h c 1) a

theorem ae_samePathLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n) :
    ∀ᵐ f ∂samePathLaw R hA he a, PathSpace.eval 0 f = some a :=
  DoobUnitPathChain.ae_path_initial _ _ (sameHorizonLaw_initial R hA h c 1) a

theorem ae_upPathLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n) :
    ∀ᵐ f ∂upPathLaw R hA he a, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none :=
  DoobUnitPathChain.ae_path_live _ _ (upHorizonLaw_initial R hA h c 1)
    (upHorizonLaw_live R hA h c 1) a

theorem ae_samePathLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n) :
    ∀ᵐ f ∂samePathLaw R hA he a, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none :=
  DoobUnitPathChain.ae_path_live _ _ (sameHorizonLaw_initial R hA h c 1)
    (sameHorizonLaw_live R hA h c 1) a

/-- The whole normalized upward path has the actual finite-dimensional
laws of the literal Doob-transformed block determinant. -/
theorem upPathLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (z : Fin (m+1) → UpState R n) :
    upPathLaw R hA he a (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ENNReal.ofReal (DetStructures.fdd (upKernelH R h c) (DetStructures.delta a)
        (fun i => (times i : ℝ)) z) :=
  DoobUnitPathChainFiniteHistory.pathLaw_fdd (upHorizonLaw R hA h c) (upHorizonLaw_probability R hA he)
    (upHorizonLaw_initial R hA h c 1) (upHorizonLaw_live R hA h c) (upKernelH R h c)
    (upKernelH_stochasticSemigroup R hA he).1 (fun T a _ => upHorizonLaw_fdd R hA he T a)
    a times ht z

theorem samePathLaw_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (z : Fin (m+1) → SameState R n) :
    samePathLaw R hA he a (DoobUnitPathChainFiniteHistory.cylinder times z) =
      ENNReal.ofReal (DetStructures.fdd (sameKernelH R h c) (DetStructures.delta a)
        (fun i => (times i : ℝ)) z) :=
  DoobUnitPathChainFiniteHistory.pathLaw_fdd (sameHorizonLaw R hA h c) (sameHorizonLaw_probability R hA he)
    (sameHorizonLaw_initial R hA h c 1) (sameHorizonLaw_live R hA h c) (sameKernelH R h c)
    (sameKernelH_stochasticSemigroup R hA he).1 (fun T a _ => sameHorizonLaw_fdd R hA he T a)
    a times ht z

/-- Agreement on all closed-horizon evaluations, including both endpoints. -/
theorem upPathLaw_restriction_eq_horizon (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n)
    (T : ℝ≥0) :
    (upPathLaw R hA he a).map (restrictPath T) = (upHorizonLaw R hA h c T a).map (restrictPath T) :=
  DoobUnitPathChainFiniteHistory.pathLaw_restriction_eq_horizon
    (upHorizonLaw R hA h c) (upHorizonLaw_probability R hA he)
    (upHorizonLaw_initial R hA h c 1) (upHorizonLaw_live R hA h c) (upKernelH R h c)
    (upKernelH_stochasticSemigroup R hA he).1 (fun T a _ => upHorizonLaw_fdd R hA he T a) a T

theorem samePathLaw_restriction_eq_horizon (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n)
    (T : ℝ≥0) :
    (samePathLaw R hA he a).map (restrictPath T) = (sameHorizonLaw R hA h c T a).map (restrictPath T) :=
  DoobUnitPathChainFiniteHistory.pathLaw_restriction_eq_horizon
    (sameHorizonLaw R hA h c) (sameHorizonLaw_probability R hA he)
    (sameHorizonLaw_initial R hA h c 1) (sameHorizonLaw_live R hA h c) (sameKernelH R h c)
    (sameKernelH_stochasticSemigroup R hA he).1 (fun T a _ => sameHorizonLaw_fdd R hA he T a) a T

private theorem restrictPath_map_of_le {α : Type*} [TopologicalSpace (Option α)]
    [MeasurableSpace (Option α)] {μ ν : Measure (Segment α)} {s T : ℝ≥0} (hs : s ≤ T)
    (he : μ.map (restrictPath T) = ν.map (restrictPath T)) :
    μ.map (restrictPath s) = ν.map (restrictPath s) := by
  let cut : (Set.Icc (0 : ℝ) (T : ℝ) → Option α) → Set.Icc (0 : ℝ) (s : ℝ) → Option α :=
    fun f t => f ⟨t.val,t.property.1,t.property.2.trans (show (s : ℝ) ≤ T from hs)⟩
  have hm : Measurable cut := Measurable.of_eval fun _ => measurable_pi_apply _
  have hh := congrArg (fun m : Measure (Set.Icc (0 : ℝ) (T : ℝ) → Option α) => m.map cut) he
  rw [Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T),
    Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T)] at hh
  exact hh

theorem upHorizonLaw_projective (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n)
    {s T : ℝ≥0} (hs : s ≤ T) :
    (upHorizonLaw R hA h c T a).map (restrictPath s) = (upHorizonLaw R hA h c s a).map (restrictPath s) :=
  (restrictPath_map_of_le hs (upPathLaw_restriction_eq_horizon R hA he a T)).symm.trans
    (upPathLaw_restriction_eq_horizon R hA he a s)

theorem sameHorizonLaw_projective (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n)
    {s T : ℝ≥0} (hs : s ≤ T) :
    (sameHorizonLaw R hA h c T a).map (restrictPath s) = (sameHorizonLaw R hA h c s a).map (restrictPath s) :=
  (restrictPath_map_of_le hs (samePathLaw_restriction_eq_horizon R hA he a T)).symm.trans
    (samePathLaw_restriction_eq_horizon R hA he a s)

#print axioms upPathLaw_fdd
#print axioms samePathLaw_fdd
#print axioms upPathLaw_restriction_eq_horizon
#print axioms samePathLaw_restriction_eq_horizon
#print axioms upHorizonLaw_projective
#print axioms sameHorizonLaw_projective

end KM.Graphical.BlockDoobPathHistory
