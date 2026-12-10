module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

noncomputable section

namespace InhomogeneousModels

/-- The bounded positive rate field in (2). -/
structure Rates where
  atSite : ℕ → ℝ
  boundedBelow : BddBelow (Set.range atSite)
  boundedAbove : BddAbove (Set.range atSite)
  lowerPositive : 0 < sInf (Set.range atSite)

def Rates.lower (a : Rates) : ℝ := sInf (Set.range a.atSite)
def Rates.upper (a : Rates) : ℝ := sSup (Set.range a.atSite)

/-- The spread from (32). -/
def Rates.spread (a : Rates) : ℝ := a.upper - a.lower

def BernoulliBound (a : Rates) (α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ a.upper⁻¹

/-- The geometric bound in Theorems 2.9 and 2.14, with the vacuous
upper bound at spread zero (Remark 2.13). -/
def GeometricBound (a : Rates) (β : ℝ) : Prop :=
  0 ≤ β ∧ β * a.spread < 1

/-- Definition 2.1. -/
def p (a : Rates) (x : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range x, (1 - z / (a.atSite k : ℂ))

def twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def lineIntegral (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t

def winding (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (lineIntegral γ (fun w => (w - z)⁻¹)) / twoPiI

/-- A positively oriented, simple, piecewise C¹ contour, including the
partition that witnesses piecewise regularity. -/
structure Contour where
  curve : ℝ → ℂ
  closed : curve 0 = curve 1
  simple : Set.InjOn curve (Set.Ico 0 1)
  continuousOn : ContinuousOn curve (Set.Icc 0 1)
  segments : ℕ
  cuts : Fin (segments + 1) → ℝ
  cutsStrict : StrictMono cuts
  firstCut : cuts 0 = 0
  lastCut : cuts (Fin.last segments) = 1
  smooth : ∀ i : Fin segments,
    ContDiffOn ℝ 1 curve (Set.Icc (cuts i.castSucc) (cuts i.succ))
  positive : ∀ z ∉ curve '' Set.Icc 0 1, winding curve z = 0 ∨ winding curve z = 1
  enclosesPoint : ∃ z ∉ curve '' Set.Icc 0 1, winding curve z = 1

def Contour.trace (C : Contour) : Set ℂ := C.curve '' Set.Icc 0 1

def Contour.inside (C : Contour) : Set ℂ :=
  {z | z ∉ C.trace ∧ winding C.curve z = 1}

def Contour.outside (C : Contour) : Set ℂ :=
  {z | z ∉ C.trace ∧ winding C.curve z = 0}

def Contour.integral (C : Contour) (f : ℂ → ℂ) : ℂ :=
  lineIntegral C.curve f / twoPiI

def halfPlane (R : ℝ) : Set ℂ := {z | -R < z.re}

def RateContour (a : Rates) (R : ℝ) (C : Contour) : Prop :=
  C.trace ∪ C.inside ⊆ halfPlane R ∧ ∀ k, (a.atSite k : ℂ) ∈ C.inside

/-- Figure 4. Zero parameters contribute no finite pole or zero. -/
def CorrelationContours (a : Rates) (outer inner : Contour)
    (bernoulli geometric : Set ℝ) : Prop :=
  (∀ k, (a.atSite k : ℂ) ∈ outer.inside) ∧
  0 ∈ outer.inside ∧ 0 ∈ inner.inside ∧
  inner.trace ∪ inner.inside ⊆ outer.inside ∧
  (∀ β ∈ geometric, β ≠ 0 → (-(β : ℂ)⁻¹) ∈ outer.outside) ∧
  (∀ α ∈ bernoulli, α ≠ 0 → (α : ℂ)⁻¹ ∈ inner.outside)

/-- (3) and (30), with normalization included in `Contour.integral`. -/
def toeplitz (a : Rates) (C : Contour) (f : ℂ → ℂ) (x y : ℕ) : ℂ :=
  -(a.atSite y : ℂ)⁻¹ * C.integral (fun w => p a x w / p a (y + 1) w * f w)

def bernoulliSymbol (α : ℝ) (z : ℂ) : ℂ := 1 - (α : ℂ) * z
def geometricSymbol (β : ℝ) (z : ℂ) : ℂ := (1 + (β : ℂ) * z)⁻¹
def birthSymbol (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-(t : ℂ) * z)

def bernoulliMass (a : Rates) (α : ℝ) (x y : ℕ) : ℝ :=
  if y = x + 1 then α * a.atSite x else if y = x then 1 - α * a.atSite x else 0

def geometricTail (a : Rates) (β : ℝ) (x y : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico x y, β * a.atSite k / (1 + β * a.atSite k)

def geometricMass (a : Rates) (β : ℝ) (x y : ℕ) : ℝ :=
  if x ≤ y then geometricTail a β x y / (1 + β * a.atSite y) else 0

def compose {S R : Type*} [AddCommMonoid R] [TopologicalSpace R] [Mul R]
    (f g : S → S → R) (x y : S) : R :=
  ∑' z, f x z * g z y

def delta {S R : Type*} [DecidableEq S] [Zero R] [One R] (x y : S) : R :=
  if x = y then 1 else 0

def kernelPower {S R : Type*} [DecidableEq S] [AddCommMonoid R] [TopologicalSpace R]
    [Mul R] [One R] (f : S → S → R) : ℕ → S → S → R
  | 0 => delta
  | n + 1 => compose f (kernelPower f n)

/-- Poisson uniformization of bounded-rate jump clocks, including null moves. -/
def uniformized {S : Type*} [DecidableEq S] (q : S → S → ℝ)
    (clock time : ℝ) (x y : S) : ℝ :=
  ∑' k : ℕ, (Real.exp (-(clock * time)) * (clock * time) ^ k / (k.factorial : ℝ)) *
    kernelPower q k x y

def birthMass (a : Rates) (t : ℝ) : ℕ → ℕ → ℝ :=
  uniformized
    (fun x y => (a.atSite x / a.upper) * (delta (x + 1) y : ℝ) +
      (1 - a.atSite x / a.upper) * delta x y)
    a.upper t

                       
def Lemma34 : Prop :=
  ∀ (a : Rates) (R : ℝ) (C : Contour), a.spread < R → RateContour a R C →
    ∀ (f g : ℂ → ℂ), DifferentiableOn ℂ f (halfPlane R) →
      DifferentiableOn ℂ g (halfPlane R) →
      ∀ x y, compose (toeplitz a C f) (toeplitz a C g) x y =
        toeplitz a C (fun z => f z * g z) x y

                                                                              
def Lemma312 : Prop :=
  ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
    ∀ (α : ℝ) (x y : ℕ),
      toeplitz a C (bernoulliSymbol α) x y = (bernoulliMass a α x y : ℂ)

                                                                            
                                                                 
def Lemma313 : Prop :=
  ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
    ∀ (β : ℝ), 0 ≤ β → β * R ≤ 1 →
      ∀ x y, toeplitz a C (geometricSymbol β) x y = (geometricMass a β x y : ℂ)

                                                                              
def Lemma314 : Prop :=
  ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
    ∀ (t : ℝ≥0) (x y : ℕ), toeplitz a C (birthSymbol t) x y = (birthMass a t x y : ℂ)

end InhomogeneousModels
