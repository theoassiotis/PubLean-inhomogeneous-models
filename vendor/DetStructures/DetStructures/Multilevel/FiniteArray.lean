module
public import DetStructures.Multilevel.Fibre
public import DetStructures.Multilevel.StackDynamics.Generator
public import DetStructures.TwoLevel.FiniteDoob

/-! Actual bounded admissible square arrays and their conditional Gibbs matrix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

abbrev ArrayBox (N B : ℕ) := {a : State N // Admissible a ∧ ∀ r i, a r i < B}

def arrayCoords {N B : ℕ} (a : ArrayBox N B) : FiniteBox N B :=
  fun r i => ⟨a.val r i, a.property.2 r i⟩

theorem arrayCoords_injective (N B : ℕ) : Function.Injective (@arrayCoords N B) := by
  intro a b h
  apply Subtype.ext
  funext r i
  exact congrArg (fun q : FiniteBox N B => (q r i).val) h

instance arrayBoxFintype (N B : ℕ) : Fintype (ArrayBox N B) :=
  Fintype.ofInjective arrayCoords (arrayCoords_injective N B)

def arrayStep (E : Environment) (N B : ℕ) : Matrix (ArrayBox N B) (ArrayBox N B) ℝ :=
  fun a b => discreteStep E N a.val b.val

def arrayGenerator (E : Environment) (N B : ℕ) : Matrix (ArrayBox N B) (ArrayBox N B) ℝ :=
  clockBound E N • (arrayStep E N B - 1)

def rowGenerator (E : Environment) (N B : ℕ) : Matrix (KM.Chamber N B) (KM.Chamber N B) ℝ :=
  FiniteIntertwining.gaugeMatrix (fun x => h E N (KM.chamberEmbed x).val)
    (KM.chamberGenerator E N B)

def fullFibre (E : Environment) : (N : ℕ) → W N → State N → ℝ
  | 0 => fun _ a => delta (packed 0) a
  | n + 1 => arrayFibre E n

def fibreMatrix (E : Environment) (N B : ℕ) : Matrix (KM.Chamber N B) (ArrayBox N B) ℝ :=
  fun x a => fullFibre E N (KM.chamberEmbed x) a.val

theorem arrayGenerator_apply (E : Environment) {N B : ℕ} (a b : ArrayBox N B) :
    arrayGenerator E N B a b = clockGenerator E a.val b.val := by
  change clockBound E N * (discreteStep E N a.val b.val - (if a = b then 1 else 0)) = _
  rw [clockGenerator_eq]
  simp only [delta, Subtype.val_injective.eq_iff]

@[simp] theorem rowGenerator_succ (E : Environment) (N B : ℕ) :
    rowGenerator E (N + 1) B = FiniteDoob.topGenerator E N B := rfl

/-- The literal bounded top row of an admissible bounded square. -/
def arrayTop {N B : ℕ} (a : ArrayBox N B) : KM.Chamber N B :=
  match N with
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1 => ⟨fun i => ⟨top a.val i, by
      simpa [top, row, entry, i.isLt, Fin.last] using a.property.2 (Fin.last n) i⟩,
      admissible_top_strictMono a.val a.property.1⟩

@[simp] theorem arrayTop_val {N B : ℕ} (a : ArrayBox (N + 1) B) :
    (KM.chamberEmbed (arrayTop a)).val = top a.val := rfl

end DetStructures.Multilevel
