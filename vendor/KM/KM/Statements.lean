module

public import KM.Dynamics
public import KM.Spectral

                                                                         
                                                                     
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KM

/-- The generators act identically on the
Siegmund indicator H(x,y)=1(x≤y). In the half-line application, at y=0
the dual death term evaluates H(x,-1)=0 for x≥0.
This raw integer identity has no positivity or boundedness assumption. -/
def GeneratorSiegmund (R : Rates) : Prop :=
  ∀ x y : ℤ,
    R.birth x * ((if x + 1 ≤ y then (1 : ℝ) else 0) -
      (if x ≤ y then 1 else 0)) +
    R.death x * ((if x - 1 ≤ y then (1 : ℝ) else 0) -
      (if x ≤ y then 1 else 0)) =
    R.death (y + 1) * ((if x ≤ y + 1 then (1 : ℝ) else 0) -
      (if x ≤ y then 1 else 0)) +
    R.birth y * ((if x ≤ y - 1 then (1 : ℝ) else 0) -
      (if x ≤ y then 1 else 0))

/-- Required before real-valued transition determinants may be identified
with the ENNReal minimal-kernel construction. -/
def TransitionFinite (R : Rates) : Prop :=
  ∀ (dual : Bool) (t : ℝ), 0 ≤ t → ∀ x y : Site R.lattice,
    transitionMass R dual t x y ≠ ∞

/-- Lemma 2.1 (14), including y=0 and x=0 on the half-line. -/
def SiegmundDuality (R : Rates) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x y : Site R.lattice,
    (∑' z : Site R.lattice, if z ≤ y then transitionMass R false t x z else 0) =
    (∑' z : Site R.lattice, if x ≤ z then transitionMass R true t y z else 0)

/-- The independent killed construction agrees with the KM determinant,
including absorption at -1 for the half-line dual. -/
def KilledKMIdentity (R : Rates) : Prop :=
  ∀ (dual : Bool) (n : ℕ) (t : ℝ), 0 ≤ t →
    ∀ x y : Chamber R.lattice n,
      0 ≤ kmDet R dual t x y ∧
      killedMass R dual t x y = ENNReal.ofReal (kmDet R dual t x y)

/-- Theorem 1.1 (1), §2.3 (24): P^{n+1} Λ_{n,n+1} = Λ_{n,n+1} Phat^n.
Positive-kernel equality is pointwise, in extended nonnegative reals. -/
def IntertwiningUp (R : Rates) : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
    ∀ (x : Chamber R.lattice (n + 1)) (y : Chamber R.lattice n),
      compose (fun a b => ENNReal.ofReal (kmDet R false t a b))
        (fun a b => ENNReal.ofReal (linkUp R a b)) x y =
      compose (fun a b => ENNReal.ofReal (linkUp R a b))
        (fun a b => ENNReal.ofReal (kmDet R true t a b)) x y

/-- Theorem 1.1 (2), §2.3 (25): Phat^n Λ_{n,n} = Λ_{n,n} P^n. -/
def IntertwiningSame (R : Rates) : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
    ∀ x y : Chamber R.lattice n,
      compose (fun a b => ENNReal.ofReal (kmDet R true t a b))
        (fun a b => ENNReal.ofReal (linkSame R a b)) x y =
      compose (fun a b => ENNReal.ofReal (linkSame R a b))
        (fun a b => ENNReal.ofReal (kmDet R false t a b)) x y

/-- Exact full-rate scope of Theorem 1.1; no duality or intertwining
identity is smuggled into the rate hypotheses. -/
def Theorem11 : Prop :=
  ∀ R : Rates, AdmissibleRates R → IntertwiningUp R ∧ IntertwiningSame R

/-- Required before depending on a measure specified by orthogonality.
§6 asserts existence and determinacy; no choice of an unverified measure. -/
def SpectralExistence : Prop :=
  ∀ R : Rates, R.lattice = .halfLine → AdmissibleRates R →
    ∃! w : Measure ℝ, SpectralMeasureSpec R w

/-- Existence and uniqueness of the point process specified by finite
packed dynamics. Required independently of the correlation calculation. -/
def PackedLawExistence (R : Rates) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃! μ : Measure InfiniteState, PackedLaw R t μ

/-- Theorem 1.3 (4)--(6). The spectral object is specified by its defining
property, with existence/uniqueness in SpectralExistence a prerequisite.
Compactness is explicit; no bounded-rate replacement is made. The law is
constructed from the dynamics, and its existence is part of the target. -/
def Theorem13 : Prop :=
  ∀ (R : Rates), R.lattice = .halfLine → AdmissibleRates R → DualDeterminate R →
    ∀ w : Measure ℝ, SpectralMeasureSpec R w → IsCompact w.support →
      PackedLawExistence R ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ (r : ℝ), GoodRadius w r →
        ∀ μ : Measure InfiniteState, PackedLaw R t μ →
          Correlations μ (kernel R w t r)

end KM
