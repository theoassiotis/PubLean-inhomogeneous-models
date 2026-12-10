module

public import DetStructures.Statements

                                                              
                                                                   
                                                                      
                                                                               
                                                                
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

abbrev IntegerRow (n : ℕ) := Fin n → ℤ
abbrev IntegerW (n : ℕ) := {x : IntegerRow n // StrictMono x}

def IntegerInterlaces {n : ℕ} (y : IntegerRow n) (x : IntegerRow (n + 1)) : Prop :=
  ∀ i : Fin n, x i.castSucc ≤ y i ∧ y i < x i.succ

def integerLink (rateExt : ℤ → ℝ) {n : ℕ} (x : IntegerRow (n + 1))
    (y : IntegerRow n) : ℝ :=
  if IntegerInterlaces y x then ∏ i, (rateExt (y i))⁻¹ else 0

/-- The graph dimension recursion, with the uniform level index N from row length. -/
def integerDimension (rateExt : ℤ → ℝ) : (n : ℕ) → IntegerRow n → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => ∑' y : IntegerRow n,
      if StrictMono y then integerLink rateExt x y * integerDimension rateExt n y else 0

/-- Definition 2.25: the normalized graph link. -/
def integerDoobLink (rateExt : ℤ → ℝ) {n : ℕ} (x : IntegerRow (n + 1))
    (y : IntegerRow n) : ℝ :=
  integerDimension rateExt n y / integerDimension rateExt (n + 1) x * integerLink rateExt x y

def embedRow {n : ℕ} (x : Row n) : IntegerRow n := fun i => (x i : ℤ)

def PositiveIntegerRow {n : ℕ} (x : IntegerRow n) : Prop := ∀ i, 0 ≤ x i

def natRow {n : ℕ} (x : IntegerRow n) : Row n := fun i => (x i).toNat

/-- The positive-supported Plancherel law, extended by zero to the integer chamber. -/
def integerPlancherel (E : Environment) (n : ℕ) (t : ℝ) (x : IntegerW n) : ℝ :=
  if PositiveIntegerRow x.val then doobKM E n t (fun i => i.val) (natRow x.val) else 0

/-- Proposed full-graph interpretation: ANY positive extension to negative sites.
The extension and agreement hypotheses repair the source's missing domain data;
all dimension/link correspondences and probability claims are conclusions. -/
def IntegerGraphTarget : Prop :=
  ∀ E : Environment, ∀ rateExt : ℤ → ℝ,
    (∀ z, 0 < rateExt z) → (∀ x : ℕ, rateExt (x : ℤ) = E.rate x) →
    (∀ n : ℕ, ∀ x : IntegerW (n + 1),
      CountingProbability (fun y : IntegerW n => integerDoobLink rateExt x.val y.val)) ∧
    (∀ n : ℕ, ∀ x : W n,
      integerDimension rateExt n (embedRow x.val) = h E n x.val) ∧
    (∀ n : ℕ, ∀ x : W (n + 1), ∀ y : IntegerW n,
      integerDoobLink rateExt (embedRow x.val) y.val =
        if PositiveIntegerRow y.val then doobLink E x.val (natRow y.val) else 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, 0 < n →
      CountingProbability (integerPlancherel E n t) ∧
      ∀ y : IntegerW n,
        (∑' x : IntegerW (n + 1),
          integerPlancherel E (n + 1) t x * integerDoobLink rateExt x.val y.val) =
        integerPlancherel E n t y)

end DetStructures
