module

public import DetStructures.Basic

                                       
                                                                              
                                                                       
                                      
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory
namespace DetStructures

/-- Honest probability density with respect to countable counting measure. -/
def CountingProbability {α : Type*} (ν : α → ℝ) : Prop :=
  (∀ a, 0 ≤ ν a) ∧ Summable ν ∧ ∑' a, ν a = 1

/-- Real counting-density characterisation of an honest transition semigroup.
Explicit summability prevents a totalised divergent tsum from counting as a law. -/
def StochasticSemigroup {α : Type*} (P : ℝ → α → α → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ a b, 0 ≤ P t a b) ∧
  (∀ t, 0 ≤ t → ∀ a, Summable (P t a) ∧ ∑' b, P t a b = 1) ∧
  (∀ a b, P 0 a b = delta a b) ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → ∀ a b,
    Summable (fun c => P s a c * P t c b) ∧
      P (s + t) a b = ∑' c, P s a c * P t c b)

                                                                            
                                                                              
def LinkFoundationTarget : Prop :=
  ∀ E : Environment, ∀ n : ℕ, ∀ x : W (n + 1),
    0 < h E (n + 1) x.val ∧
      CountingProbability (fun y : W n => doobLink E x.val y.val)

/-- The square representation is exactly the source state space (1). -/
def StorageCorrespondenceTarget : Prop :=
  ∀ N : ℕ, (∀ b : Pattern N, Admissible (store b)) ∧
    ∀ a : State N, Admissible a → ∃! b : Pattern N, store b = a

/-- The uniformisation bound witnesses do not affect either transition law. -/
def BoundsIndependenceTarget : Prop :=
  ∀ E F : Environment, E.rate = F.rate →
    (birth E = birth F) ∧ (∀ N, pushBlock E N = pushBlock F N)

/-- The finite dynamics agree under all lower-level projections, Section 1.2. -/
def ProjectionConsistencyTarget : Prop :=
  ∀ E : Environment, ∀ M N : ℕ, M ≤ N → ∀ a : State N,
    Admissible a → ∀ t, 0 ≤ t → ∀ b : State M,
      (∑' a' : State N, if project M a' = b then pushBlock E N t a a' else 0) =
        pushBlock E M t (project M a) b

/-- Definition 1.2 construction and storage correspondence obligation.
The source process must be identified with this series before using it. -/
def FiniteDynamicsTarget : Prop :=
  StorageCorrespondenceTarget ∧ BoundsIndependenceTarget ∧ ProjectionConsistencyTarget ∧
  ∀ E : Environment, ∀ N : ℕ,
    StochasticSemigroup (pushBlock E N) ∧
    (∀ a : State N, Admissible a → ∀ t, 0 ≤ t → ∀ b,
      ¬ Admissible b → pushBlock E N t a b = 0) ∧
    (∀ a b : State N, HasDerivAt (fun t => pushBlock E N t a b)
      (∑ c : Fin N × Fin N,
        clockRate E a c * (delta (jump a c.1 c.2) b - delta a b)) 0)

/-- Theorem 1.7, equations (4)-(6), including construction/uniqueness of its
fixed-time infinite law. All contours are counterclockwise circles. -/
def Theorem17 : Prop :=
  ∀ E : Environment, ∀ t : ℝ, 0 ≤ t →
    (∃! μ : Measure InfiniteState, PackedLaw E t μ) ∧
    ∀ μ : Measure InfiniteState, PackedLaw E t μ →
      ∀ R r : ℝ, GoodContours E R r → Correlations μ (kernel E t R r)

/-- Section 2.1 equation (8) and Lemma 2.2, with no assumed transition kernel. -/
def BirthFoundationTarget : Prop :=
  ∀ E : Environment,
    StochasticSemigroup (birth E) ∧
    (∀ t, 0 ≤ t → ∀ x y,
      (birth E t x y : ℂ) = -(E.rate y : ℂ)⁻¹ *
        contour (E.upper + 1) (fun w =>
          psi E y w * p E x w * Complex.exp (-(t : ℂ) * w))) ∧
    (∀ t, 0 ≤ t → ∀ x y,
      birth E t x y = -(E.rate x / E.rate y) *
        ((∑ z ∈ Finset.range (y + 1), birth E t (x + 1) z) -
         (∑ z ∈ Finset.range (y + 1), birth E t x z)))

/-- The cumulative transition mass in Definition 2.5. -/
def cumulative (E : Environment) (t : ℝ) (x y : ℕ) : ℝ :=
  ∑ z ∈ Finset.range (y + 1), birth E t x z

/-- Definition 2.5, upper x block first, lower y block second.
C = -λ(y_i) ∇^+ birth; D uses the equality from Lemma 2.2. -/
def twoKernel (E : Environment) (n : ℕ) (t : ℝ)
    (y y' : Row n) (x x' : Row (n + 1)) : ℝ := by
  classical
  exact Matrix.det (Matrix.fromBlocks
    (fun i j => birth E t (x i) (x' j))
    (fun (i : Fin (n + 1)) (j : Fin n) =>
      (E.rate (y' j))⁻¹ * (cumulative E t (x i) (y' j) - if i.val ≤ j.val then 1 else 0))
    (fun i j => -E.rate (y i) * (birth E t (y i + 1) (x' j) - birth E t (y i) (x' j)))
    (fun i j => birth E t (y i) (y' j)))

abbrev TwoLevel (n : ℕ) := {q : W n × W (n + 1) // Interlaces q.1.val q.2.val}

def lowerRow {n : ℕ} (q : TwoLevel n) : Row n := q.val.1.val

def upperRow {n : ℕ} (q : TwoLevel n) : Row (n + 1) := q.val.2.val

/-- Equation (21), Doob transformed two-level semigroup. -/
def doobTwo (E : Environment) (n : ℕ) (t : ℝ) (q q' : TwoLevel n) : ℝ :=
  h E n (lowerRow q') / h E n (lowerRow q) *
    twoKernel E n t (lowerRow q) (lowerRow q') (upperRow q) (upperRow q')

def chamberKM (E : Environment) (n : ℕ) (t : ℝ) (x y : W n) : ℝ :=
  doobKM E n t x.val y.val

/-- The linked initial distribution in Theorem 2.20. -/
def twoInitial (E : Environment) {n : ℕ} (μ : PMF (W (n + 1))) (q : TwoLevel n) : ℝ :=
  (μ q.val.2).toReal * doobLink E (upperRow q) (lowerRow q)

/-- Finite-dimensional distribution at nondecreasing nonnegative times.
The initial law is at time zero; the first observed time need not be zero. -/
def fdd {α : Type*} (P : ℝ → α → α → ℝ) (ν : α → ℝ)
    {m : ℕ} (times : Fin (m + 1) → ℝ) (a : Fin (m + 1) → α) : ℝ :=
  (∑' a₀, ν a₀ * P (times 0) a₀ (a 0)) *
    ∏ j : Fin m, P (times j.succ - times j.castSucc) (a j.castSucc) (a j.succ)

/-- Theorem 2.20: full upper process law, not just its one-time marginals.
The endpoint density factorisation is exactly the a.s. conditional law (25). -/
def Theorem220 : Prop :=
  ∀ E : Environment, ∀ n : ℕ, 0 < n →
    StochasticSemigroup (doobTwo E n) ∧
    StochasticSemigroup (chamberKM E (n + 1)) ∧
    ∀ μ : PMF (W (n + 1)),
      CountingProbability (twoInitial E μ) ∧
      (∀ (m : ℕ) (times : Fin (m + 1) → ℝ),
        (∀ j, 0 ≤ times j) → Monotone times →
        ∀ x : Fin (m + 1) → W (n + 1),
          (∑' q : Fin (m + 1) → TwoLevel n,
            if (fun j => (q j).val.2) = x then fdd (doobTwo E n) (twoInitial E μ) times q
            else 0) =
          fdd (chamberKM E (n + 1)) (fun y => (μ y).toReal) times x) ∧
      (∀ t, 0 ≤ t → ∀ q : TwoLevel n,
        (∑' q₀, twoInitial E μ q₀ * doobTwo E n t q₀ q) =
          (∑' x₀ : W (n + 1), (μ x₀).toReal *
            doobKM E (n + 1) t x₀.val (upperRow q)) *
            doobLink E (upperRow q) (lowerRow q))

/-- A probability mass on a chamber as a zero-extended raw-row density. -/
def rowDensity {n : ℕ} (μ : PMF (W n)) (x : Row n) : ℝ := by
  classical
  exact if hx : StrictMono x then (μ ⟨x, hx⟩).toReal else 0

def evolveTop (E : Environment) {n : ℕ} (μ : PMF (W n)) (t : ℝ) (y : Row n) : ℝ :=
  ∑' x : W n, (μ x).toReal * doobKM E n t x.val y

/-- Lower-row initial marginal induced by the Gibbs law. -/
def initialRow (E : Environment) (N : ℕ) (μ : PMF (W (N + 1)))
    (k : Fin (N + 1)) (x : Row (k.val + 1)) : ℝ := by
  classical
  exact ∑' a : State (N + 1),
    if row a k.val = x then gibbs E N (rowDensity μ) a else 0

/-- Proposition 2.22: Gibbs preservation AND Markov law of every row.
Here N+1 is the source array depth, so depth one is included by N=0. -/
def Proposition222 : Prop :=
  ∀ E : Environment, ∀ N : ℕ, ∀ μ : PMF (W (N + 1)),
    CountingProbability (gibbs E N (rowDensity μ)) ∧
    (∀ k : Fin (N + 1), StochasticSemigroup (chamberKM E (k.val + 1))) ∧
    (∀ t, 0 ≤ t → ∀ a : State (N + 1),
      (∑' a₀, gibbs E N (rowDensity μ) a₀ * pushBlock E (N + 1) t a₀ a) =
        gibbs E N (evolveTop E μ t) a) ∧
    (∀ (k : Fin (N + 1)) (m : ℕ) (times : Fin (m + 1) → ℝ),
      (∀ j, 0 ≤ times j) → Monotone times →
      ∀ x : Fin (m + 1) → W (k.val + 1),
        (∑' a : Fin (m + 1) → State (N + 1),
          if (fun j => row (a j) k.val) = (fun j => (x j).val) then
            fdd (pushBlock E (N + 1)) (gibbs E N (rowDensity μ)) times a else 0) =
          fdd (chamberKM E (k.val + 1)) (fun y => initialRow E N μ k y.val) times x)

/-- Proposition 2.26 on the positive chambers. Extension by zero to the
integer graph is an explicit correspondence obligation in the dependency map. -/
def Proposition226 : Prop :=
  ∀ E : Environment, ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℕ, 0 < n → CountingProbability
      (fun y : W n => doobKM E n t (fun i => i.val) y.val)) ∧
    ∀ n : ℕ, 0 < n → ∀ y : W n,
      (∑' x : W (n + 1),
        doobKM E (n + 1) t (fun i => i.val) x.val * doobLink E x.val y.val) =
      doobKM E n t (fun i => i.val) y.val

/-- Equation (15), the iterated summation functions. -/
def iteratedSum (E : Environment) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => ∑ y ∈ Finset.range x, (E.rate y)⁻¹ * iteratedSum E k y

/-- Lemma 2.11 and the strict positivity needed by all Doob transforms. -/
def HarmonicDeterminantTarget : Prop :=
  ∀ E : Environment, ∀ n : ℕ, 0 < n → ∀ x : W n,
    0 < h E n x.val ∧
    h E n x.val = Matrix.det (fun i j => iteratedSum E i.val (x.val j))

end DetStructures
