module

public import InhomogeneousModels.Correlations

@[expose] public section

open Classical
open scoped BigOperators NNReal

noncomputable section

namespace InhomogeneousModels

def rightEdge {N : ℕ} (z : Array N) (i : Fin N) : ℕ :=
  z.val i ⟨i.val, Nat.lt_succ_self _⟩

/-- Left-edge coordinates from the longest row to the shortest. -/
def leftEdge {N : ℕ} (z : Array N) (i : Fin N) : ℕ :=
  z.val ⟨N - 1 - i.val, by have := i.isLt; omega⟩ 0

def psiRight (a : Rates) (x y : ℕ) : ℂ :=
  if x ≤ y then (a.atSite y : ℂ)⁻¹ else 0

def psiLeft (a : Rates) (x y : ℕ) : ℂ :=
  if y < x then (a.atSite y : ℂ)⁻¹ else 0

/-- Lemma 9.3. The left-edge forward difference is a left inverse
for its order kernel on ℕ. -/
def psiRightInv (a : Rates) (x y : ℕ) : ℂ :=
  (a.atSite x : ℂ) * (delta x y - delta (x + 1) y)

def psiLeftInv (a : Rates) (x y : ℕ) : ℂ :=
  (a.atSite x : ℂ) * (delta (x + 1) y - delta x y)

/-- Equation (111). -/
def rightFormula (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x y : W N) : ℂ :=
  Matrix.det (fun i j : Fin N =>
    compose (compose (kernelPower (psiRightInv a) (N - 1 - i.val)) (toeplitz a C f))
      (kernelPower (psiRight a) (N - 1 - j.val)) (x.val i) (y.val j))

/-- Equation (112). -/
def leftFormula (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x y : WeakW N) : ℂ :=
  Matrix.det (fun i j : Fin N =>
    compose (compose (kernelPower (psiLeftInv a) i.val) (toeplitz a C f))
      (kernelPower (psiLeft a) j.val) (x.val i) (y.val j))

def edgeMarginal {N : ℕ} (edge : Array N → Fin N → ℕ)
    (weights : Array N → ℝ) (y : Fin N → ℕ) : ℝ :=
  ∑' z, if edge z = y then weights z else 0

/-- Arbitrary-start autonomy and the determinant identities in
Theorem 9.5. The existence of a legal lift is recorded for every
start in the two edge chambers. -/
def EdgeTransitions (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (P : (N : ℕ) → Array N → Array N → ℝ) : Prop :=
  ∀ N : ℕ,
    (∀ x : W (N + 1), ∃ z : Array (N + 1), rightEdge z = x.val) ∧
    (∀ x : WeakW (N + 1), ∃ z : Array (N + 1), leftEdge z = x.val) ∧
    Stochastic (rightFormula a C f (N := N + 1)) ∧
    Stochastic (leftFormula a C f (N := N + 1)) ∧
    (∀ (x y : W (N + 1)) (z : Array (N + 1)), rightEdge z = x.val →
      (edgeMarginal rightEdge (P (N + 1) z) y.val : ℂ) = rightFormula a C f x y) ∧
    (∀ (x y : WeakW (N + 1)) (z : Array (N + 1)), leftEdge z = x.val →
      (edgeMarginal leftEdge (P (N + 1) z) y.val : ℂ) = leftFormula a C f x y)

/-- The weighted order link of Lemma 4.3, including its virtual row. -/
def phi (a : Rates) (x : Option ℕ) (y : ℕ) : ℂ :=
  match x with
  | none => 1
  | some x => if x < y then -(a.atSite x : ℂ)⁻¹ else 0

def phiDet (a : Rates) {n : ℕ} (x : Fin n → ℕ) (y : Fin (n + 1) → ℕ) : ℂ :=
  Matrix.det (fun i j : Fin (n + 1) =>
    phi a (if h : i.val < n then some (x ⟨i.val, h⟩) else none) (y j))

def gibbsWeight (a : Rates) {N : ℕ} (z : Array (N + 1)) : ℂ :=
  ∏ n : Fin N, phiDet a (z.val n.castSucc) (z.val n.succ)

/-- Equation (114), prior to identifying its real signed masses. -/
def rightSignedFormula (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x : W (N + 1)) (z : Array (N + 1)) : ℂ :=
  Matrix.det (fun i j : Fin (N + 1) =>
    compose (kernelPower (psiRightInv a) (N - i.val)) (toeplitz a C f)
      (x.val i) ((topRow z).val j)) * gibbsWeight a z

/-- Equation (115), prior to identifying its real signed masses. -/
def leftSignedFormula (a : Rates) (C : Contour) (f : ℂ → ℂ) {N : ℕ}
    (x : WeakW (N + 1)) (z : Array (N + 1)) : ℂ :=
  Matrix.det (fun i j : Fin (N + 1) =>
    compose (kernelPower (psiLeftInv a) i.val) (toeplitz a C f)
      (x.val i) ((topRow z).val j)) * gibbsWeight a z

def hatTower (a : Rates) {N : ℕ} (v : W (N + 1)) (z : Array (N + 1)) : ℂ :=
  if v = topRow z then gibbsWeight a z else 0

def inverseRightHat (a : Rates) {N : ℕ} (x v : W (N + 1)) : ℂ :=
  Matrix.det (fun i j : Fin (N + 1) =>
    kernelPower (psiRightInv a) (N - i.val) (x.val i) (v.val j))

def inverseLeftHat (a : Rates) {N : ℕ} (x : WeakW (N + 1)) (v : W (N + 1)) : ℂ :=
  Matrix.det (fun i j : Fin (N + 1) =>
    kernelPower (psiLeftInv a) i.val (x.val i) (v.val j))

def signedComposition {X Y : Type*} {N : ℕ}
    (invHat : X → W (N + 1) → ℂ) (P : W (N + 1) → W (N + 1) → ℂ)
    (tower : W (N + 1) → Y → ℂ) (x : X) (z : Y) : ℂ :=
  ∑' v : W (N + 1), invHat x v * (∑' w : W (N + 1), P v w * tower w z)

abbrev FiniteArraySite (N : ℕ) := Fin N × ℕ

def finiteArrayOccupies {N : ℕ} (z : Array N) (q : FiniteArraySite N) : Prop :=
  ∃ i : Fin (q.1.val + 1), z.val q.1 i = q.2

/-- Point masses of a finite signed measure on the countable array
carrier, with total mass one. Absolute summability gives its
value on each subset by summing its point masses. -/
def SignedArrayLaw {N : ℕ} (w : Array N → ℂ) : Prop :=
  (∀ z, w z = (w z).re) ∧ Summable (fun z => |(w z).re|) ∧
    HasSum (fun z => (w z).re) 1 ∧
    ∃ K : FiniteArraySite N → FiniteArraySite N → ℂ,
      ∀ (m : ℕ) (sites : Fin (m + 1) → FiniteArraySite N), Function.Injective sites →
        ((∑' z, if ∀ i, finiteArrayOccupies z (sites i) then (w z).re else 0 : ℝ) : ℂ) =
          Matrix.det (fun i j => K (sites i) (sites j))

/-- The signed determinant arrays in Theorem 9.6, their product form
from the inverse edge link, their determinantal correlations and their
edge pushforwards. -/
def SignedEdges (a : Rates) (C : Contour) (f : ℂ → ℂ) : Prop :=
  ∀ N : ℕ,
    (∀ x : W (N + 1),
      SignedArrayLaw (rightSignedFormula a C f x) ∧
      (∀ z, signedComposition (inverseRightHat a) (rowMinor a C f) (hatTower a) x z =
        rightSignedFormula a C f x z) ∧
      ∀ y : W (N + 1),
        (edgeMarginal rightEdge (fun z => (rightSignedFormula a C f x z).re) y.val : ℂ) =
          rightFormula a C f x y) ∧
    ∀ x : WeakW (N + 1),
      SignedArrayLaw (leftSignedFormula a C f x) ∧
      (∀ z, signedComposition (inverseLeftHat a) (rowMinor a C f) (hatTower a) x z =
        leftSignedFormula a C f x z) ∧
      ∀ y : WeakW (N + 1),
        (edgeMarginal leftEdge (fun z => (leftSignedFormula a C f x z).re) y.val : ℂ) =
          leftFormula a C f x y

/-- The scalar contour condition for a single time interval. -/
def ScalarIntervalContour (a : Rates) (C : Contour) (β : Set ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ RateContour a R C ∧ ∀ b ∈ β, b * R ≤ 1

                                                                      
def Theorem95 : Prop :=
  (∀ (a : Rates) (steps : ℕ → DiscreteStep), (∀ k, (steps k).admissible a) →
    ∀ (s t : ℕ), s ≤ t →
      (∃ C, ScalarIntervalContour a C (geometricParameters steps s t)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) →
        EdgeTransitions a C (discreteSymbol steps s t) (fun _ => arrayDiscrete a steps s t)) ∧
  ∀ (a : Rates) (s t : ℝ≥0), s ≤ t →
    (∃ C, ScalarIntervalContour a C ∅) ∧
    ∀ C, ScalarIntervalContour a C ∅ →
      EdgeTransitions a C (continuousSymbol s t) (fun N => arrayContinuous N a s t)

                                                                      
def Theorem96 : Prop :=
  (∀ (a : Rates) (steps : ℕ → DiscreteStep), (∀ k, (steps k).admissible a) →
    ∀ (s t : ℕ), s ≤ t →
      (∃ C, ScalarIntervalContour a C (geometricParameters steps s t)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) →
        SignedEdges a C (discreteSymbol steps s t) ∧
        EdgeTransitions a C (discreteSymbol steps s t) (fun _ => arrayDiscrete a steps s t)) ∧
  ∀ (a : Rates) (s t : ℝ≥0), s ≤ t →
    (∃ C, ScalarIntervalContour a C ∅) ∧
    ∀ C, ScalarIntervalContour a C ∅ →
      SignedEdges a C (continuousSymbol s t) ∧
      EdgeTransitions a C (continuousSymbol s t) (fun N => arrayContinuous N a s t)

end InhomogeneousModels
