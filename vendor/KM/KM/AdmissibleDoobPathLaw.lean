module

public import KM.AdmissibleDoobFDD
public import KM.DoobUnitPathChainFiniteHistory

/-! The actual global càdlàg Doob law of an admissible birth–death system
and a strictly positive semigroup eigenfunction. The law samples and glues
the normalized finite-horizon paths, rather than selecting from FDDs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KM.AdmissibleDoobPathLaw
open Graphical AdmissibleKilledProcess AdmissibleKilledMarkov
open AdmissibleDoobHorizon (Eigenfunction Sample)

def horizon (R : Rates) (dual : Bool) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ)
    (T : ℝ≥0) (w : Live R n) : Measure (Sample R n) :=
  AdmissibleDoobHorizon.law R dual h c T (liveChamber w)

theorem horizon_probability (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (T : ℝ≥0) (w : Live R n) : IsProbabilityMeasure (horizon R dual h c T w) :=
  AdmissibleDoobHorizon.law_probability R hA dual he T T.2 (liveChamber w)

theorem horizon_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (w : Live R n) :
    ∀ᵐ f ∂horizon R dual h c 1 w, PathSpace.eval 0 f = some w := by
  simpa only [horizon, NNReal.coe_one, chamberLive_liveChamber] using
    AdmissibleDoobHorizon.ae_initial R hA dual h c 1 (liveChamber w)

theorem horizon_live (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (T : ℝ≥0) (w : Live R n) :
    ∀ᵐ f ∂horizon R dual h c T w, DoobUnitPathChain.LiveThrough T f :=
  AdmissibleDoobHorizon.ae_horizonLive R dual h c T T.2 (liveChamber w)

def liveKernel (R : Rates) (dual : Bool) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ)
    (t : ℝ) (x y : Live R n) : ℝ :=
  AdmissibleDoobHorizon.kernel R dual h c t (liveChamber x) (liveChamber y)

theorem liveKernel_nonneg (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (ht : 0 ≤ t) (x y : Live R n) :
    0 ≤ liveKernel R dual h c t x y :=
  AdmissibleDoobHorizon.kernel_nonneg R hA dual he t ht _ _

theorem horizon_fdd (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (T : ℝ≥0) (x : Live R n) (m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (hmono : Monotone times) (hT : times (Fin.last m) ≤ T) (a : Fin (m+1) → Live R n) :
    horizon R dual h c T x (DoobUnitPathChainFiniteHistory.cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd (liveKernel R dual h c)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  have heq : DoobUnitPathChainFiniteHistory.cylinder times a =
      AdmissibleDoobFDD.cylinder times (fun j => liveChamber (a j)) := by
    simp [DoobUnitPathChainFiniteHistory.cylinder, AdmissibleDoobFDD.cylinder]
  rw [heq, horizon, AdmissibleDoobFDD.law_fdd_live R hA dual he (liveChamber x)
    m times hmono _ T hT, DetStructures.Path.fdd_delta, DetStructures.Path.fdd_delta]
  rfl

/-- An actual probability on complete càdlàg paths, given by the unit-path
trajectory measure and explicit concatenation. -/
def pathLaw (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) : Measure (Sample R n) :=
  DoobUnitPathChain.pathLaw (horizon R dual h c 1) (horizon_probability R hA dual he 1)
    (chamberLive x)

instance pathLaw_probability (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) : IsProbabilityMeasure (pathLaw R hA dual he x) := by
  unfold pathLaw
  infer_instance

theorem ae_pathLaw_live (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) :
    ∀ᵐ f ∂pathLaw R hA dual he x, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none :=
  DoobUnitPathChain.ae_path_live _ _ (horizon_initial R hA dual h c)
    (horizon_live R dual h c 1) _

theorem ae_pathLaw_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) :
    ∀ᵐ f ∂pathLaw R hA dual he x, PathSpace.eval 0 f = some (chamberLive x) :=
  DoobUnitPathChain.ae_path_initial _ _ (horizon_initial R hA dual h c) _

theorem pathLaw_fdd (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n m : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice n) :
    pathLaw R hA dual he x (AdmissibleDoobFDD.cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd (AdmissibleDoobHorizon.kernel R dual h c)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  have heq : AdmissibleDoobFDD.cylinder times a =
      DoobUnitPathChainFiniteHistory.cylinder times (fun j => chamberLive (a j)) := rfl
  rw [heq]
  have hf := DoobUnitPathChainFiniteHistory.pathLaw_fdd
    (horizon R dual h c) (horizon_probability R hA dual he) (horizon_initial R hA dual h c)
    (horizon_live R dual h c) (liveKernel R dual h c) (liveKernel_nonneg R hA dual he)
    (horizon_fdd R hA dual he) (chamberLive x) times hmono (fun j => chamberLive (a j))
  simpa only [pathLaw, DetStructures.Path.fdd_delta, liveKernel, liveChamber_chamberLive] using hf

theorem pathLaw_restriction_eq_horizon (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (T : ℝ≥0) :
    (pathLaw R hA dual he x).map (DoobUnitPathChain.restrictPath T) =
      (AdmissibleDoobHorizon.law R dual h c T x).map (DoobUnitPathChain.restrictPath T) := by
  simpa only [pathLaw, horizon, liveChamber_chamberLive] using
    DoobUnitPathChainFiniteHistory.pathLaw_restriction_eq_horizon
      (horizon R dual h c) (horizon_probability R hA dual he) (horizon_initial R hA dual h c)
      (horizon_live R dual h c) (liveKernel R dual h c) (liveKernel_nonneg R hA dual he)
      (horizon_fdd R hA dual he) (chamberLive x) T

/-- Canonical dual global paths, including the chamber with no particles. -/
def canonicalDualLaw (R : Rates) (hA : AdmissibleRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice n) : Measure (Sample R n) :=
  pathLaw R hA true (AdmissibleDoobHorizon.canonicalDual_eigenfunction R hA.1 hL
    (by simpa only [hL] using hA.2) n) x

theorem canonicalDual_kernel (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (t : ℝ) (x y : Chamber R.lattice n) :
    AdmissibleDoobHorizon.kernel R true (NormalizedLinks.lower R hL n) 0 t x y =
      DoobTransform.lower R hL n t x y := by
  simp only [AdmissibleDoobHorizon.kernel, AdmissibleDoobHorizon.coeff, neg_zero,
    zero_mul, Real.exp_zero, DoobTransform.lower, DoobTransform.scale]
  ring

theorem canonicalDual_fdd (R : Rates) (hA : AdmissibleRates R) (hL : R.lattice = .halfLine)
    {n m : ℕ} (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice n) :
    canonicalDualLaw R hA hL x (AdmissibleDoobFDD.cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.lower R hL n)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  rw [canonicalDualLaw, pathLaw_fdd R hA true _ x times hmono a]
  simp only [DetStructures.Path.fdd_delta, canonicalDual_kernel]

#print axioms pathLaw_fdd
#print axioms pathLaw_restriction_eq_horizon
#print axioms canonicalDual_fdd
end KM.AdmissibleDoobPathLaw
