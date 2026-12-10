module

public import InhomogeneousModels.HeightDualityMeasurable

/-! Countable finite column families and their measurable actual observations. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace InhomogeneousModels.HeightDuality

abbrev ColumnCode := Σ n : ℕ, Fin n → ℕ

def encodeColumn (f : FiniteColumn) : ColumnCode := ⟨f.cutoff 0,fun i => f.value i.val⟩

def decodeColumn (c : ColumnCode) (n : ℕ) : ℕ := if h : n < c.1 then c.2 ⟨n,h⟩ else 0

theorem decode_encodeColumn (f : FiniteColumn) (n : ℕ) : decodeColumn (encodeColumn f) n = f.value n := by
  dsimp only [decodeColumn,encodeColumn]
  split_ifs with hn
  · rfl
  · have he := f.lt_cutoff_iff 0 n
    omega

theorem encodeColumn_injective : Function.Injective encodeColumn := by
  intro f g h
  apply FiniteColumn.ext
  intro n
  have he := congrArg (fun c => decodeColumn c n) h
  simpa only [decode_encodeColumn] using he

instance finiteColumnCountable : Countable FiniteColumn :=
  encodeColumn_injective.countable

/-- The natural discrete measurable space on a finite partition column. -/
instance finiteColumnMeasurableSpace : MeasurableSpace FiniteColumn := ⊤

abbrev ColumnFamily (K : ℕ) := Fin K → FiniteColumn

instance columnFamilyCountable (K : ℕ) : Countable (ColumnFamily K) := inferInstance

/-- Each actual finite partition column is a measurable observation of IA*. -/
theorem measurable_column (i : ℕ) : Measurable (fun x : StableArray => column x i) := by
  apply measurable_to_countable'
  intro f
  have he : (fun x : StableArray => column x i) ⁻¹' {f} =
      ⋂ r : ℕ, {x | columnValue x.val i r = f.value r} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro h r
      exact congrArg (fun g : FiniteColumn => g.value r) h
    · intro h
      exact FiniteColumn.ext h
  rw [he]
  exact MeasurableSet.iInter (fun r => measurableSet_eq_fun
    ((measurable_columnValue i r).comp measurable_subtype_coe) measurable_const)

def firstColumns (K : ℕ) (x : StableArray) : ColumnFamily K := fun i => column x i.val

theorem measurable_firstColumns (K : ℕ) : Measurable (firstColumns K) :=
  Measurable.of_eval (fun i => measurable_column i.val)

theorem firstColumns_height (K : ℕ) (x : StableArray) :
    firstColumns K (height x) = fun i => (firstColumns K x i).transpose := by
  funext i
  exact column_height x i.val

def zeroColumn : FiniteColumn where
  value := fun _ => 0
  antitone := fun _ _ _ => le_rfl
  stable := ⟨0,fun _ _ => rfl⟩

/-- Total observation with an explicit packed-column fallback off IA*. -/
def columnsOnArray (K : ℕ) (x : InfiniteArray) : ColumnFamily K :=
  if hx : Stable x then firstColumns K ⟨x,hx⟩ else fun _ => zeroColumn

theorem measurable_columnsOnArray (K : ℕ) : Measurable (columnsOnArray K) :=
  (measurable_firstColumns K).dite measurable_const measurableSet_stable

@[simp] theorem columnsOnArray_of_stable (K : ℕ) (x : StableArray) :
    columnsOnArray K x.val = firstColumns K x := by
  simp only [columnsOnArray,x.property,dite_true]

end InhomogeneousModels.HeightDuality
