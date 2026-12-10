module

public import InhomogeneousModels.Scalar
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

abbrev W (N : ℕ) := {x : Fin N → ℕ // StrictMono x}
abbrev WeakW (N : ℕ) := {x : Fin N → ℕ // Monotone x}

def Interlaces {n : ℕ} (x : Fin n → ℕ) (y : Fin (n + 1) → ℕ) : Prop :=
  ∀ i : Fin n, y i.castSucc ≤ x i ∧ x i < y i.succ

def SameSizeInterlaces {n : ℕ} (x y : Fin (n + 1) → ℕ) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i : Fin n, y i.castSucc < x i.succ

abbrev RawArray (N : ℕ) := (n : Fin N) → Fin (n.val + 1) → ℕ
abbrev Slot (N : ℕ) := Σ n : Fin N, Fin (n.val + 1)

def Legal {N : ℕ} (z : RawArray N) : Prop :=
  (∀ n, StrictMono (z n)) ∧
  ∀ (n : ℕ) (h : n + 1 < N),
    Interlaces (z ⟨n, by omega⟩) (z ⟨n + 1, h⟩)

abbrev Array (N : ℕ) := {z : RawArray N // Legal z}

instance (N : ℕ) : MeasurableSpace (Array N) := ⊤

def truncateRaw (z : (n : ℕ) → Fin (n + 1) → ℕ) (N : ℕ) : RawArray N :=
  fun n => z n.val

/-- Definitions 2.2 and 2.3 use one-based levels; the dependent row
index here is one less than the level. -/
structure InfiniteArray where
  data : (n : ℕ) → Fin (n + 1) → ℕ
  legal : ∀ N, Legal (truncateRaw data N)

def InfiniteArray.truncate (z : InfiniteArray) (N : ℕ) : Array N :=
  ⟨truncateRaw z.data N, z.legal N⟩

instance : MeasurableSpace InfiniteArray :=
  ⨆ N : ℕ, MeasurableSpace.comap (fun z : InfiniteArray => z.truncate N) ⊤

def packedRaw (N : ℕ) : RawArray N := fun _ i => i.val

def packed (N : ℕ) : Array N :=
  ⟨packedRaw N, ⟨fun _ _ _ h => h, fun _ _ _ => ⟨le_rfl, Nat.lt_succ_self _⟩⟩⟩

def topRow {N : ℕ} (z : Array (N + 1)) : W (N + 1) :=
  ⟨z.val (Fin.last N), z.property.1 _⟩

def packedRow (N : ℕ) : W N := ⟨fun i => i.val, fun _ _ h => h⟩

/-- The old or updated blocking neighbour at the level below. -/
def lowerRight {N : ℕ} (z : RawArray N) (q : Slot N) : Option ℕ :=
  if h : q.2.val < q.1.val then
    some (z ⟨q.1.val - 1, by have := q.1.isLt; omega⟩
      ⟨q.2.val, by change q.2.val < q.1.val - 1 + 1; omega⟩)
  else none

/-- The lower-left neighbour sets a strict lower bound after it moves. -/
def lowerLeftFloor {N : ℕ} (z : RawArray N) (q : Slot N) : ℕ :=
  if h : 0 < q.2.val then
    z ⟨q.1.val - 1, by have := q.1.isLt; omega⟩
      ⟨q.2.val - 1, by
        have := q.2.isLt
        change q.2.val - 1 < q.1.val - 1 + 1
        omega⟩ + 1
  else 0

def capAt (upper : Option ℕ) (x : ℕ) : ℕ :=
  upper.elim x (fun b => min b x)

/-- Equation (4). The Bernoulli draw is at the old site. Both bounds
use the updated lower row, and the push contributes at most one. -/
def bernoulliSlotMass {N : ℕ} (a : Rates) (α : ℝ) (x y : RawArray N) (q : Slot N) : ℝ :=
  let old := x q.1 q.2
  let lo := lowerLeftFloor y q
  let hi := lowerRight y q
  (1 - α * a.atSite old) * delta (capAt hi (max old lo)) (y q.1 q.2) +
    (α * a.atSite old) * delta (capAt hi (max (old + 1) lo)) (y q.1 q.2)

/-- Equation (5). First push to the updated lower-left bound, then draw
using the pushed site. The cap is the old lower-right neighbour. -/
def geometricSlotMass {N : ℕ} (a : Rates) (β : ℝ) (x y : RawArray N) (q : Slot N) : ℝ :=
  let start := max (x q.1 q.2) (lowerLeftFloor y q)
  let finish := y q.1 q.2
  match lowerRight x q with
  | none => geometricMass a β start finish
  | some stop =>
    if finish < stop then geometricMass a β start finish
    else if finish = stop then geometricTail a β start stop else 0

inductive DiscreteStep
  | bernoulli (α : ℝ)
  | geometric (β : ℝ)

def DiscreteStep.admissible (a : Rates) : DiscreteStep → Prop
  | .bernoulli α => BernoulliBound a α
  | .geometric β => GeometricBound a β

def DiscreteStep.symbol : DiscreteStep → ℂ → ℂ
  | .bernoulli α => bernoulliSymbol α
  | .geometric β => geometricSymbol β

def DiscreteStep.arrayMass {N : ℕ} (a : Rates) (step : DiscreteStep) (x y : Array N) : ℝ :=
  match step with
  | .bernoulli α => ∏ q : Slot N, bernoulliSlotMass a α x.val y.val q
  | .geometric β => ∏ q : Slot N, geometricSlotMass a β x.val y.val q

/-- The clock at `q` reaches `r` along the right diagonal through consecutive
positions, using the configuration just before the clock rings. -/
def pushedBy {N : ℕ} (x : RawArray N) (q r : Slot N) : Prop :=
  q.1.val ≤ r.1.val ∧ r.2.val = q.2.val + (r.1.val - q.1.val) ∧
  ∀ (s : Slot N), q.1.val ≤ s.1.val → s.1.val ≤ r.1.val →
    s.2.val = q.2.val + (s.1.val - q.1.val) →
    x s.1 s.2 = x q.1 q.2 + (s.1.val - q.1.val)

/-- Definition 2.4, as a single clock attempt. An attempt is blocked when
the old lower-right neighbour occupies the ringing particle's site. -/
def birthUpdate {N : ℕ} (x : RawArray N) (q : Slot N) : RawArray N :=
  fun n i =>
    if lowerRight x q = some (x q.1 q.2) then x n i
    else if pushedBy x q ⟨n, i⟩ then x n i + 1 else x n i

def arrayClock (a : Rates) (N : ℕ) : ℝ :=
  max 1 ((Fintype.card (Slot N) : ℝ) * a.upper)

def arrayHolding {N : ℕ} (a : Rates) (x y : Array N) : ℝ :=
  let chooseRate : Slot N → ℝ := fun q => a.atSite (x.val q.1 q.2) / arrayClock a N
  (1 - ∑ q : Slot N, chooseRate q) * delta x y +
    ∑ q : Slot N, chooseRate q * delta (birthUpdate x.val q) y.val

def arrayBirth {N : ℕ} (a : Rates) (t : ℝ) : Array N → Array N → ℝ :=
  uniformized (arrayHolding a) (arrayClock a N) t

def arrayAdvance {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep) (s : ℕ) :
    ℕ → Array N → Array N → ℝ
  | 0 => delta
  | k + 1 => compose (arrayAdvance a steps s k) ((steps (s + k)).arrayMass a)

def arrayDiscrete {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep) (s t : ℕ) :
    Array N → Array N → ℝ :=
  arrayAdvance a steps s (t - s)

def discreteSymbol (steps : ℕ → DiscreteStep) (s t : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.Ico s t, (steps i).symbol z

def bernoulliParameters (steps : ℕ → DiscreteStep) (s t : ℕ) : Set ℝ :=
  {α | ∃ i, s ≤ i ∧ i < t ∧ steps i = .bernoulli α}

def geometricParameters (steps : ℕ → DiscreteStep) (s t : ℕ) : Set ℝ :=
  {β | ∃ i, s ≤ i ∧ i < t ∧ steps i = .geometric β}

def packedSymbol (α β : List ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  (α.map (fun r => bernoulliSymbol r z)).prod *
    (β.map (fun r => geometricSymbol r z)).prod * birthSymbol t z

def arraySteps {N : ℕ} (a : Rates) : List DiscreteStep → Array N → Array N → ℝ
  | [] => delta
  | step :: rest => compose (step.arrayMass a) (arraySteps a rest)

/-- The source order in Theorem 2.9. Order independence is Remark 2.10. -/
def packedTerminalMass {N : ℕ} (a : Rates) (α β : List ℝ) (t : ℝ) (y : Array N) : ℝ :=
  compose (arraySteps a (α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric))
    (arrayBirth a t) (packed N) y

end InhomogeneousModels
