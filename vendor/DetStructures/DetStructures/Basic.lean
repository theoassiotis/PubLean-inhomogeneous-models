module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Meaning-carrying definitions for arXiv:1910.09500v3.
No source theorem is asserted by this module. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory
namespace DetStructures

/-- Definition 1.1: bounds are witnesses for UB, not new rate parameters.
Independence of the bounds in the constructions below is a proof obligation. -/
structure Environment where
  rate : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ x, lower ≤ rate x
  le_upper : ∀ x, rate x ≤ upper

abbrev Row (n : ℕ) := Fin n → ℕ
abbrev W (n : ℕ) := {x : Row n // StrictMono x}

/-- The paper's convention: x_i ≤ y_i < x_{i+1}. -/
def Interlaces {n : ℕ} (y : Row n) (x : Row (n + 1)) : Prop :=
  ∀ i : Fin n, x i.castSucc ≤ y i ∧ y i < x i.succ

/-- Square storage; row n is source level n+1. Unused cells must be zero. -/
abbrev State (N : ℕ) := Fin N → Fin N → ℕ

def entry {N : ℕ} (a : State N) (n i : ℕ) : ℕ :=
  if hn : n < N then if hi : i < N then a ⟨n, hn⟩ ⟨i, hi⟩ else 0 else 0

def Admissible {N : ℕ} (a : State N) : Prop :=
  (∀ n i : Fin N, n < i → a n i = 0) ∧
  (∀ n i j : Fin N, i < j → j ≤ n → a n i < a n j) ∧
  (∀ n i : ℕ, n + 1 < N → i ≤ n →
    entry a (n + 1) i ≤ entry a n i ∧ entry a n i < entry a (n + 1) (i + 1))

/-- Literal finite Gelfand–Tsetlin patterns, equation (1), without dummy cells. -/
structure Pattern (N : ℕ) where
  rows : (n : Fin N) → Row (n.val + 1)
  ordered : ∀ n, StrictMono (rows n)
  interlacing : ∀ (n : Fin N) (hn : n.val + 1 < N),
    Interlaces (rows n) (rows ⟨n.val + 1, hn⟩)

def store {N : ℕ} (b : Pattern N) : State N := fun n i =>
  if hi : i.val < n.val + 1 then b.rows n ⟨i.val, hi⟩ else 0

def project {N : ℕ} (M : ℕ) (a : State N) : State M := fun n i => entry a n i

def packed (N : ℕ) : State N := fun n i => if i ≤ n then i.val else 0

/-- Definition 1.2. A clock at (n,i) is blocked by the row below. -/
def Blocked {N : ℕ} (a : State N) (n i : ℕ) : Prop :=
  0 < n ∧ i < n ∧ entry a (n - 1) i = entry a n i

/-- The right diagonal push propagates exactly across adjacent gaps of size one. -/
def Pushes {N : ℕ} (a : State N) (n i m j : ℕ) : Prop :=
  n ≤ m ∧ j = i + (m - n) ∧
    ∀ l ∈ Finset.Ico n m,
      entry a (l + 1) (i + (l + 1 - n)) = entry a l (i + (l - n)) + 1

def jump {N : ℕ} (a : State N) (n i : Fin N) : State N := by
  classical
  exact if i ≤ n ∧ ¬ Blocked a n i then
    fun m j => if Pushes a n i m j then a m j + 1 else a m j
    else a

/-- Indicator used in real-valued transition masses. -/
def delta {α : Type*} (a b : α) : ℝ := by
  classical
  exact if a = b then 1 else 0

/-- A rate strictly above the sum of all active clock rates. -/
def clockBound (E : Environment) (N : ℕ) : ℝ := (N * N : ℕ) * E.upper + 1

def clockRate (E : Environment) {N : ℕ} (a : State N) (c : Fin N × Fin N) : ℝ :=
  if c.2 ≤ c.1 then E.rate (a c.1 c.2) else 0

/-- Uniformisation includes blocked clocks as holding events. -/
def discreteStep (E : Environment) (N : ℕ) (a b : State N) : ℝ :=
  (1 - (∑ c : Fin N × Fin N, clockRate E a c) / clockBound E N) * delta a b +
    ∑ c : Fin N × Fin N,
      clockRate E a c / clockBound E N * delta (jump a c.1 c.2) b

                                                                                  
def matrixPower {α : Type*} (p : α → α → ℝ) : ℕ → α → α → ℝ
  | 0 => delta
  | m + 1 => fun a b => ∑' c, p a c * matrixPower p m c b

/-- Actual Poisson series, not a formal exponential or assumed semigroup. -/
def poissonEvolution {α : Type*} (c : ℝ) (p : α → α → ℝ)
    (t : ℝ) (a b : α) : ℝ :=
  Real.exp (-c * t) * ∑' m : ℕ,
    (c * t) ^ m / (Nat.factorial m : ℝ) * matrixPower p m a b

/-- Finite push-block transition mass, Definition 1.2. -/
def pushBlock (E : Environment) (N : ℕ) (t : ℝ) : State N → State N → ℝ :=
  poissonEvolution (clockBound E N) (discreteStep E N) t

/-- One-particle chain, Section 2.1, by the same literal construction. -/
def birthStep (E : Environment) (x y : ℕ) : ℝ :=
  (1 - E.rate x / (E.upper + 1)) * delta x y +
    E.rate x / (E.upper + 1) * delta (x + 1) y

def birth (E : Environment) (t : ℝ) : ℕ → ℕ → ℝ :=
  poissonEvolution (E.upper + 1) (birthStep E) t

/-- Definition 1.5. The endpoint x is excluded in p and included in psi. -/
def p (E : Environment) (x : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range x, ((E.rate k : ℂ) - w) / (E.rate k : ℂ)

def psi (E : Environment) (x : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range (x + 1), (E.rate k : ℂ) / ((E.rate k : ℂ) - w)

/-- Counterclockwise normalized circle integral, 1/(2 pi i). -/
def contour (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral f 0 r

/-- Positive source level n and nonnegative spatial coordinate x. -/
abbrev Point := ℕ+ × ℕ

/-- Equations (5)-(6). Integer subtraction is essential for n1-n2. -/
def kernel (E : Environment) (t R r : ℝ) (z₁ z₂ : Point) : ℂ :=
  (E.rate z₁.2 : ℂ)⁻¹ *
    (if z₁.1 < z₂.1 then
      contour R (fun w => psi E z₁.2 w * p E z₂.2 w /
        w ^ (z₂.1.val - z₁.1.val)) else 0) -
  (E.rate z₁.2 : ℂ)⁻¹ * contour R (fun w => contour r (fun u =>
    psi E z₁.2 w * p E z₂.2 u * Complex.exp (-(t : ℂ) * (w - u)) *
      w ^ ((z₁.1.val : ℤ) - (z₂.1.val : ℤ)) / u ^ z₂.1.val *
      (w ^ z₂.1.val - u ^ z₂.1.val) / (w - u)))

/-- Circular contours satisfying the paper's nesting/pole exclusions. -/
def GoodContours (E : Environment) (R r : ℝ) : Prop :=
  E.upper < R ∧ 0 < r ∧ r < E.lower

/-- Definition 2.4. -/
def karlinMcGregor (E : Environment) (n : ℕ) (t : ℝ) (x y : Row n) : ℝ :=
  Matrix.det (fun i j => birth E t (x i) (y j))

/-- Definition 2.9, with zero off the interlacing support. -/
def link (E : Environment) {n : ℕ} (x : Row (n + 1)) (y : Row n) : ℝ := by
  classical
  exact if Interlaces y x then ∏ i, (E.rate (y i))⁻¹ else 0

/-- Definition 2.10, extended by h_0=1. On W^1 this gives h_1=1.
All sums in this recursion have finite support on a Weyl chamber. -/
def h (E : Environment) : (n : ℕ) → Row n → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => ∑' y : Row n,
      if StrictMono y then link E x y * h E n y else 0

/-- Equations (19) and (20). Positivity/normalisation remain proof obligations. -/
def doobLink (E : Environment) {n : ℕ} (x : Row (n + 1)) (y : Row n) : ℝ :=
  h E n y / h E (n + 1) x * link E x y

def doobKM (E : Environment) (n : ℕ) (t : ℝ) (x y : Row n) : ℝ :=
  h E n y / h E n x * karlinMcGregor E n t x y

/-- Row r (zero-based) of finite square storage. -/
def row {N : ℕ} (a : State N) (r : ℕ) : Row (r + 1) := fun i => entry a r i

def top {N : ℕ} (a : State (N + 1)) : Row (N + 1) := row a N

/-- Equation (26), extended by zero outside GT. Top density is on raw rows. -/
def gibbs (E : Environment) (N : ℕ) (μ : Row (N + 1) → ℝ)
    (a : State (N + 1)) : ℝ := by
  classical
  exact if Admissible a then μ (top a) *
    ∏ n ∈ Finset.range N, doobLink E (row a (n + 1)) (row a n) else 0

abbrev InfiniteState := ℕ → ℕ → ℕ

def restrict (N : ℕ) (a : InfiniteState) : State N := fun n i => a n i

def Occupied (a : InfiniteState) (z : Point) : Prop :=
  ∃ i : Fin z.1.val, a (z.1.val - 1) i = z.2

/-- Cylinder specification of the densely packed law at time t.
Existence and uniqueness are included in the main target, not assumed. -/
def PackedLaw (E : Environment) (t : ℝ) (μ : Measure InfiniteState) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (N : ℕ) (a : State N),
    μ {ω | restrict N ω = a} = ENNReal.ofReal (pushBlock E N t (packed N) a)

/-- Equation (4); no repeated test points are allowed. -/
def Correlations (μ : Measure InfiniteState) (K : Point → Point → ℂ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ z : Fin k → Point, Function.Injective z →
    ((μ {ω | ∀ i, Occupied ω (z i)}).toReal : ℂ) =
      Matrix.det (fun i j => K (z i) (z j))

end DetStructures
