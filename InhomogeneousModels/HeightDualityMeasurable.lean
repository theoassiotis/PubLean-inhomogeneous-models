module

public import InhomogeneousModels.HeightDualityGraphicalSupport

/-! Measurability of the exact source height involution and an explicit total
extension. The extension is the identity on the measurable unstable set. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace InhomogeneousModels.HeightDuality

theorem measurable_truncateArray (N : ℕ) : Measurable (fun x : InfiniteArray => x.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun x : InfiniteArray => x.truncate M) ⊤) N)

theorem measurable_particle (n : ℕ) (i : Fin (n+1)) : Measurable (fun x : InfiniteArray => x.data n i) :=
  (measurable_of_countable (fun a : Array (n+1) => a.val (Fin.last n) i)).comp (measurable_truncateArray (n+1))

theorem measurable_columnValue (i r : ℕ) : Measurable (fun x : InfiniteArray => columnValue x i r) :=
  (measurable_of_countable (fun v : ℕ => v-i)).comp (measurable_particle (i+r) ⟨i,by omega⟩)

/-- Definition2.38 determines a measurable subset of the actual infinite-array space. -/
theorem measurableSet_stable : MeasurableSet {x : InfiniteArray | Stable x} := by
  have he : {x : InfiniteArray | Stable x} =
      ⋂ i : ℕ, ⋃ r : ℕ, {x | columnValue x i r = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion]
    exact stable_iff_column_zero x
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun r =>
    measurableSet_eq_fun (measurable_columnValue i r) measurable_const))

/-- Coordinates characterize measurability for the source infinite-array sigma algebra. -/
theorem measurable_of_particles {Ω : Type*} [MeasurableSpace Ω] (f : Ω → InfiniteArray)
    (hf : ∀ n (i : Fin (n+1)), Measurable (fun ω => (f ω).data n i)) : Measurable f := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap f (⨆ N : ℕ,
    MeasurableSpace.comap (fun x : InfiniteArray => x.truncate N) ⊤) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro N
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_to_countable'
  intro a
  have he : (fun ω => (f ω).truncate N) ⁻¹' {a} =
      ⋂ n : Fin N, ⋂ i : Fin (n.val+1), {ω | (f ω).data n.val i = a.val n i} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro h n i
      exact congrArg (fun z : Array N => z.val n i) h
    · intro h
      apply Subtype.ext
      funext n i
      exact h n i
  change MeasurableSet ((fun ω => (f ω).truncate N) ⁻¹' {a})
  rw [he]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun i =>
    measurableSet_eq_fun (hf n.val i) measurable_const))

/-- Exact particle/height threshold inversion makes each height coordinate measurable. -/
theorem measurable_heightData (n : ℕ) (i : Fin (n+1)) : Measurable (fun x : StableArray => heightData x n i) := by
  apply measurable_of_Ioi
  intro v
  by_cases hiv : i.val ≤ v
  · have he : (fun x : StableArray => heightData x n i) ⁻¹' Set.Ioi v =
        {x | n < x.val.data v ⟨i.val,by omega⟩} := by
      ext x
      exact height_threshold x i.val v n hiv (Nat.le_of_lt_succ i.isLt)
    rw [he]
    exact measurableSet_lt measurable_const ((measurable_particle v ⟨i.val,by omega⟩).comp measurable_subtype_coe)
  · have he : (fun x : StableArray => heightData x n i) ⁻¹' Set.Ioi v = Set.univ := by
      ext x
      simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_univ,iff_true]
      dsimp only [heightData]
      omega
    rw [he]
    exact MeasurableSet.univ

theorem measurable_height_val : Measurable (fun x : StableArray => (height x).val) :=
  measurable_of_particles _ (fun n i => measurable_heightData n i)

/-- The exact source involution is measurable on precisely IA*. -/
theorem measurable_height : Measurable height :=
  measurable_height_val.subtype_mk

/-- Explicit total height extension: use Hgt on IA*, identity elsewhere. -/
def heightOnArray (x : InfiniteArray) : InfiniteArray :=
  if hx : Stable x then (height ⟨x,hx⟩).val else x

@[simp] theorem heightOnArray_of_stable (x : StableArray) : heightOnArray x.val = (height x).val := by
  simp only [heightOnArray,x.property,dite_true]

@[simp] theorem heightOnArray_of_not_stable {x : InfiniteArray} (hx : ¬Stable x) : heightOnArray x = x := by
  simp only [heightOnArray,hx,dite_false]

/-- The total extension is measurable, with no choice of an unmeasurable null-set modification. -/
theorem measurable_heightOnArray : Measurable heightOnArray := by
  have h := measurable_height_val.dite (g := fun x : {x : InfiniteArray // ¬Stable x} => x.val)
    measurable_subtype_coe measurableSet_stable
  exact h

/-- The explicit identity fallback preserves the involution on the whole ambient space. -/
theorem heightOnArray_involutive : Function.Involutive heightOnArray := by
  intro x
  by_cases hx : Stable x
  · let z : StableArray := ⟨x,hx⟩
    have h₁ : heightOnArray x = (height z).val := heightOnArray_of_stable z
    rw [h₁,heightOnArray_of_stable]
    exact congrArg Subtype.val (height_involutive z)
  · rw [heightOnArray_of_not_stable hx,heightOnArray_of_not_stable hx]

/-- Coordinatewise path transposition on the actual evaluation sigma algebra. -/
def heightPath {τ : Type*} (ω : τ → InfiniteArray) : τ → InfiniteArray := fun t => heightOnArray (ω t)

theorem measurable_heightPath {τ : Type*} : Measurable (@heightPath τ) :=
  Measurable.of_eval (fun t => measurable_heightOnArray.comp (measurable_pi_apply t))

theorem heightPath_involutive {τ : Type*} : Function.Involutive (@heightPath τ) := by
  intro ω
  funext t
  exact heightOnArray_involutive (ω t)

def heightMeasurableEquiv : StableArray ≃ᵐ StableArray where
  toEquiv := heightEquiv
  measurable_toFun := measurable_height
  measurable_invFun := measurable_height

def heightOnArrayMeasurableEquiv : InfiniteArray ≃ᵐ InfiniteArray where
  toEquiv := heightOnArray_involutive.toPerm heightOnArray
  measurable_toFun := measurable_heightOnArray
  measurable_invFun := measurable_heightOnArray

def heightPathMeasurableEquiv (τ : Type*) : (τ → InfiniteArray) ≃ᵐ (τ → InfiniteArray) where
  toEquiv := heightPath_involutive.toPerm heightPath
  measurable_toFun := measurable_heightPath
  measurable_invFun := measurable_heightPath

end InhomogeneousModels.HeightDuality
