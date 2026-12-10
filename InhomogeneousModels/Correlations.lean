module

public import InhomogeneousModels.Dynamics

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators NNReal

noncomputable section

namespace InhomogeneousModels

abbrev Level := {n : ℕ // 0 < n}
abbrev ArraySite := Level × ℕ

def arrayOccupies (x : InfiniteArray) (q : ArraySite) : Prop :=
  ∃ i : Fin (q.1.val - 1 + 1), x.data (q.1.val - 1) i = q.2

                                                                   
                                                                     
                    
def packedKernel (a : Rates) (outer inner : Contour) (f : ℂ → ℂ)
    (q r : ArraySite) : ℂ :=
  let n := q.1.val
  let m := r.1.val
  let x := q.2
  let y := r.2
  let propagation := if n < m then (a.atSite x : ℂ)⁻¹ *
    outer.integral (fun w => p a y w / (p a (x + 1) w * w ^ (m - n))) else 0
  propagation -
    (a.atSite x : ℂ)⁻¹ * outer.integral (fun w => inner.integral (fun u =>
      (p a y u * f w) / (p a (x + 1) w * f u) * (w ^ n / u ^ m) / (w - u)))

                                                                
                                                      
def Theorem29 : Prop :=
  ∀ (a : Rates) (α β : List ℝ) (t : ℝ≥0),
    (∀ r ∈ α, BernoulliBound a r) → (∀ r ∈ β, GeometricBound a r) →
    ∃ μ : Measure InfiniteArray,
      IsProbabilityMeasure μ ∧
      (∀ (N : ℕ) (z : Array N),
        (μ {y | y.truncate N = z}).toReal = packedTerminalMass a α β t z) ∧
      (∃ outer inner, CorrelationContours a outer inner {r | r ∈ α} {r | r ∈ β}) ∧
      ∀ (outer inner : Contour),
        CorrelationContours a outer inner {r | r ∈ α} {r | r ∈ β} →
        ∀ (m : ℕ) (sites : Fin (m + 1) → ArraySite), Function.Injective sites →
          ((μ {z | ∀ i, arrayOccupies z (sites i)}).toReal : ℂ) =
            Matrix.det (fun i j => packedKernel a outer inner (packedSymbol α β t)
              (sites i) (sites j))

/-- The derivative determinant in equation (12), using actual
derivatives at zero and the source's increasing order of columns. -/
def derivativeDet (a : Rates) {N : ℕ} (x : W N) : ℂ :=
  Matrix.det (fun i j : Fin N => iteratedDeriv i.val (p a (x.val j)) 0)

def rowMinor (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x y : W N) : ℂ :=
  Matrix.det (fun i j : Fin N => toeplitz a C f (x.val i) (y.val j))

/-- Equation (12), the normalized row kernel. -/
def rowTransition (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x y : W N) : ℂ :=
  derivativeDet a y / derivativeDet a x * rowMinor a C f x y

/-- Equation (13). The negative propagation term uses the earlier
site as its first argument, and the double integral uses the later
site for its prefactor. -/
def rowKernel {τ : Type*} [Zero τ] [LT τ] [DecidableLT τ]
    (a : Rates) (outer inner : Contour) (F : τ → τ → ℂ → ℂ)
    (N : ℕ) (q r : τ × ℕ) : ℂ :=
  let (s, x) := q
  let (t, y) := r
  let propagation := if s < t then toeplitz a outer (F s t) x y else 0
  Neg.neg propagation -
    (a.atSite y : ℂ)⁻¹ * outer.integral (fun w => inner.integral (fun u =>
      (p a x u * F 0 t w) / (p a (y + 1) w * F 0 s u) * (w ^ N / u ^ N) / (w - u)))

def finiteHistoryWeight {τ S R : Type*} [Zero τ] [CommMonoid R]
    (K : τ → τ → S → S → R) (initial : S) {m : ℕ}
    (times : Fin (m + 1) → τ) (states : Fin (m + 1) → S) : R :=
  K 0 (times 0) initial (states 0) *
    ∏ i : Fin m, K (times i.castSucc) (times i.succ) (states i.castSucc) (states i.succ)

def PackedArrayPathLaw {τ : Type*} [Zero τ] [LinearOrder τ]
    (K : (N : ℕ) → τ → τ → Array N → Array N → ℝ)
    (μ : Measure (τ → InfiniteArray)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (N m : ℕ) (times : Fin (m + 1) → τ) (states : Fin (m + 1) → Array N),
      StrictMono times → 0 ≤ times 0 →
        (μ {z | ∀ i, (z (times i)).truncate N = states i}).toReal =
          finiteHistoryWeight (K N) (packed N) times states

def Stochastic {S : Type*} (K : S → S → ℂ) : Prop :=
  ∀ x, (∀ y, K x y = (K x y).re ∧ 0 ≤ (K x y).re) ∧
    HasSum (fun y => (K x y).re) 1

/-- The row finite-dimensional laws and all inclusion probabilities on
a finite observation horizon. Having the product law for each
finite observation set expresses the Markov assertion in Theorem 2.14. -/
def RowConclusions {τ : Type*} [Zero τ] [LinearOrder τ]
    (a : Rates) (F : τ → τ → ℂ → ℂ) (μ : Measure (τ → InfiniteArray))
    (horizon : τ) (outer inner : Contour) : Prop :=
  ∀ N : ℕ,
    (∀ x : W (N + 1), derivativeDet a x ≠ 0) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ horizon → Stochastic (fun x y : W (N + 1) =>
      rowTransition a outer (F s t) x y)) ∧
    (∀ (m : ℕ) (times : Fin (m + 1) → τ) (states : Fin (m + 1) → W (N + 1)),
      StrictMono times → 0 ≤ times 0 → (∀ i, times i ≤ horizon) →
      ((μ {z | ∀ i, topRow ((z (times i)).truncate (N + 1)) = states i}).toReal : ℂ) =
        finiteHistoryWeight (fun s t => rowTransition a outer (F s t))
          (packedRow (N + 1)) times states) ∧
    ∀ (m : ℕ) (sites : Fin (m + 1) → τ × ℕ), Function.Injective sites →
      (∀ i, 0 ≤ (sites i).1 ∧ (sites i).1 ≤ horizon) →
      ((μ {z | ∀ i, ∃ j : Fin (N + 1), (z (sites i).1).data N j = (sites i).2}).toReal : ℂ) =
        Matrix.det (fun i j => rowKernel a outer inner F (N + 1) (sites i) (sites j))

def continuousSymbol (s t : ℝ≥0) : ℂ → ℂ := birthSymbol ((t : ℝ) - s)

def arrayContinuous (N : ℕ) (a : Rates) (s t : ℝ≥0) : Array N → Array N → ℝ :=
  arrayBirth a ((t : ℝ) - s)

                                                                  
                                                                         
def Theorem214Discrete : Prop :=
  ∀ (a : Rates) (steps : ℕ → DiscreteStep),
    (∀ k, (steps k).admissible a) →
    ∃ μ : Measure (ℕ → InfiniteArray),
      PackedArrayPathLaw (fun _ => arrayDiscrete a steps) μ ∧
      ∀ horizon : ℕ,
        let good := fun outer inner => CorrelationContours a outer inner
          (bernoulliParameters steps 0 horizon) (geometricParameters steps 0 horizon)
        (∃ outer inner, good outer inner) ∧
        ∀ outer inner, good outer inner →
          RowConclusions a (discreteSymbol steps) μ horizon outer inner

/-- Theorem 2.14 for continuous pure-birth push-block. See `theorem214Continuous`. -/
def Theorem214Continuous : Prop :=
  ∀ a : Rates, ∃ μ : Measure (ℝ≥0 → InfiniteArray),
    PackedArrayPathLaw (fun N => arrayContinuous N a) μ ∧
    (∃ outer inner, CorrelationContours a outer inner ∅ ∅) ∧
    ∀ (horizon : ℝ≥0) (outer inner : Contour),
      CorrelationContours a outer inner ∅ ∅ →
      RowConclusions a continuousSymbol μ horizon outer inner

                                                
def Theorem214 : Prop := Theorem214Discrete ∧ Theorem214Continuous

end InhomogeneousModels
