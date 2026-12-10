module
public import DetStructures.Multilevel.FiniteArray
public import DetStructures.Multilevel.GeneratorLift

/-! Explicit square decomposition into a lower square and an interlacing upper row. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

theorem chamberEmbed_arrayTop_lastRow {N B : ℕ} (a : ArrayBox N B) :
    (KM.chamberEmbed (arrayTop a)).val = lastRow a.val := by
  cases N with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n => rfl

def arrayProject {N B : ℕ} (a : ArrayBox (N + 1) B) : ArrayBox N B :=
  ⟨project N a.val, project_admissible (Nat.le_succ N) a.val a.property.1,
    fun r i => by
      simp only [project, entry, dite_eq_left (Nat.lt_succ_of_lt r.isLt), dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
      exact a.property.2 _ _⟩

def LegalRows {N B : ℕ} (y : KM.Chamber N B) (x : KM.Chamber (N + 1) B) : Prop :=
  Interlaces (KM.chamberEmbed y).val (KM.chamberEmbed x).val

def arrayStack {N B : ℕ} (a : ArrayBox N B) (x : KM.Chamber (N + 1) B)
    (h : LegalRows (arrayTop a) x) : ArrayBox (N + 1) B :=
  ⟨stack a.val (KM.chamberEmbed x).val,
    stack_admissible a.val _ a.property.1 (KM.chamberEmbed x).property
      (by simpa only [LegalRows, chamberEmbed_arrayTop_lastRow] using h), by
    intro r i
    have hB : 0 < B := by have := (x.val 0).isLt; omega
    by_cases hr : r.val < N
    · by_cases hi : i.val < N
      · simpa [stack, hr, hi] using a.property.2 ⟨r.val, hr⟩ ⟨i.val, hi⟩
      · simp [stack, hr, hi, hB]
    · simp [stack, hr, KM.chamberEmbed, KM.natConfig]⟩

abbrev ArrayPair (N B : ℕ) :=
  GeneratorLift.ExtendedA (@arrayTop N B) (@LegalRows N B)
abbrev RowPair (N B : ℕ) :=
  GeneratorLift.ExtendedY (@LegalRows N B)

def arrayDecompose {N B : ℕ} (a : ArrayBox (N + 1) B) : ArrayPair N B :=
  ⟨(arrayProject a, arrayTop a), by
    change Interlaces (KM.chamberEmbed (arrayTop (arrayProject a))).val (top a.val)
    rw [chamberEmbed_arrayTop_lastRow]
    exact lastRow_project_interlaces a.val a.property.1⟩

def arrayAssemble {N B : ℕ} (p : ArrayPair N B) : ArrayBox (N + 1) B :=
  arrayStack p.val.1 p.val.2 p.property

@[simp] theorem arrayAssemble_arrayDecompose {N B : ℕ} (a : ArrayBox (N + 1) B) :
    arrayAssemble (arrayDecompose a) = a := by
  apply Subtype.ext
  exact stack_project_top a.val a.property.1

@[simp] theorem arrayDecompose_arrayAssemble {N B : ℕ} (p : ArrayPair N B) :
    arrayDecompose (arrayAssemble p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact project_stack _ _
  · apply KM.chamberEmbed_injective
    apply Subtype.ext
    exact top_stack _ _

def arrayPairEquiv (N B : ℕ) : ArrayBox (N + 1) B ≃ ArrayPair N B where
  toFun := arrayDecompose
  invFun := arrayAssemble
  left_inv := arrayAssemble_arrayDecompose
  right_inv := arrayDecompose_arrayAssemble

def twoAsRowPair {N B : ℕ} (q : TwoDynamics.FiniteTwo N B) : RowPair N B :=
  ⟨(⟨fun i => ⟨lowerRow q.val i, lt_trans (q.val.property i).2 (q.property i.succ)⟩,
      q.val.val.1.property⟩, FiniteDoob.upperChamber q), q.val.property⟩

def rowPairAsTwo {N B : ℕ} (p : RowPair N B) : TwoDynamics.FiniteTwo N B :=
  ⟨⟨(KM.chamberEmbed p.val.1, KM.chamberEmbed p.val.2), p.property⟩,
    fun i => (p.val.2.val i).isLt⟩

def twoPairEquiv (N B : ℕ) : TwoDynamics.FiniteTwo N B ≃ RowPair N B where
  toFun := twoAsRowPair
  invFun := rowPairAsTwo
  left_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> rfl

end DetStructures.Multilevel
