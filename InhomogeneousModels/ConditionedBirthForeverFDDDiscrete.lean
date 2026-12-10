module

public import InhomogeneousModels.ConditionedBirthForeverFDDTail
public import DetStructures.Path.Continuous.FDD

/-! Ordered finite-dimensional distributions of the original skeleton,
retaining every intermediate safety test and the infinite surviving tail. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path
variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def KilledFDDEvent (safe : α → Prop) {m : ℕ} (k : Fin (m+1) → ℕ)
    (a : Fin (m+1) → α) : Set (ℕ → α) :=
  {ω | (∀ j, ω (k j) = a j) ∧ ∀ r ≤ k (Fin.last m), safe (ω r)}

def SafeFDDSlice (safe : α → Prop) {m : ℕ} (k : Fin (m+1) → ℕ)
    (hk : Monotone k) (a : Fin (m+1) → α) : Set (Finset.Iic (k (Fin.last m)) → α) :=
  {v | (∀ j, v ⟨k j,Finset.mem_Iic.mpr (hk (Fin.le_last j))⟩ = a j) ∧ ∀ r, safe (v r)}

theorem safeFDDSlice_preimage (safe : α → Prop) {m : ℕ} (k : Fin (m+1) → ℕ)
    (hk : Monotone k) (a : Fin (m+1) → α) :
    frestrictLe (k (Fin.last m)) ⁻¹' SafeFDDSlice safe k hk a = KilledFDDEvent safe k a := by
  ext ω
  constructor
  · rintro ⟨ho,hs⟩
    exact ⟨ho,fun r hr => hs ⟨r,Finset.mem_Iic.mpr hr⟩⟩
  · rintro ⟨ho,hs⟩
    exact ⟨ho,fun r => hs r.val (Finset.mem_Iic.mp r.property)⟩

/-- Killed skeleton FDD at any nondecreasing indices, including repeated
indices and a positive first observation index. -/
theorem trajectoryMeasure_killed_fdd (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : {a // safe a}) {m : ℕ} (k : Fin (m+1) → ℕ) (hk : Monotone k)
    (a : Fin (m+1) → {a // safe a}) :
    trajectoryMeasure p hp x.val (KilledFDDEvent safe k (fun j => (a j).val)) =
      ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val)) (k 0) x (a 0) *
        ∏ j : Fin m, ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val))
          (k j.succ - k j.castSucc) (a j.castSucc) (a j.succ) := by
  induction m with
  | zero =>
    have he : KilledFDDEvent safe k (fun j => (a j).val) = PrefixEvent safe (k 0) (a 0).val := by
      ext ω
      simp [KilledFDDEvent,PrefixEvent,Fin.forall_fin_one]
    rw [he,trajectoryMeasure_prefixEvent_eq_ennPower]
    simp
  | succ m ih =>
    let k' : Fin (m+1) → ℕ := fun j => k j.castSucc
    let a' : Fin (m+1) → {a // safe a} := fun j => a j.castSucc
    have hk' : Monotone k' := fun i j hij => hk (Fin.castSucc_le_castSucc_iff.mpr hij)
    let u := k' (Fin.last m)
    let v := k (Fin.last (m+1))
    have huv : u ≤ v := hk (Fin.le_last _)
    let S := SafeFDDSlice safe k' hk' (fun j => (a' j).val)
    have hz : ∀ z ∈ S, z ⟨u,Finset.mem_Iic.mpr le_rfl⟩ = (a' (Fin.last m)).val :=
      fun z hz => hz.1 (Fin.last m)
    have hseg := safeSegment_factor p hp safe x.val u S (a' (Fin.last m)) hz
      (v-u) (a (Fin.last (m+1)))
    have he : SafeSegment safe u S (v-u) (a (Fin.last (m+1))).val =
        KilledFDDEvent safe k (fun j => (a j).val) := by
      ext ω
      constructor
      · rintro ⟨hS,hl,hs⟩
        refine ⟨?_,?_⟩
        · rw [Fin.forall_iff_castSucc]
          exact ⟨by simpa only [Nat.add_sub_of_le huv] using hl,hS.1⟩
        · intro r hr
          by_cases hru : r ≤ u
          · exact hS.2 ⟨r,Finset.mem_Iic.mpr hru⟩
          · have hur : u ≤ r := by omega
            have hh := hs (r-u) (Nat.sub_le_sub_right hr u)
            simpa only [Nat.add_sub_of_le hur] using hh
      · rintro ⟨ho,hs⟩
        refine ⟨⟨fun j => ho j.castSucc,fun r => hs r.val ?_⟩,?_,?_⟩
        · exact (Finset.mem_Iic.mp r.property).trans huv
        · simpa only [Nat.add_sub_of_le huv] using ho (Fin.last (m+1))
        · intro r hr
          exact hs (u+r) (by omega)
    rw [he,show frestrictLe u ⁻¹' S = KilledFDDEvent safe k' (fun j => (a' j).val) from
      safeFDDSlice_preimage safe k' hk' _,ih k' hk' a'] at hseg
    rw [hseg,Fin.prod_univ_castSucc,mul_assoc]
    rfl

/-- Appending literal infinite safety to an ordered skeleton cylinder
reweights its killed mass by the true survival probability from its last state. -/
theorem trajectoryMeasure_forever_fdd (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : {a // safe a}) {m : ℕ} (k : Fin (m+1) → ℕ) (hk : Monotone k)
    (a : Fin (m+1) → {a // safe a}) :
    trajectoryMeasure p hp x.val {ω | (∀ j, ω (k j) = (a j).val) ∧ ∀ r, safe (ω r)} =
      (ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val)) (k 0) x (a 0) *
        ∏ j : Fin m, ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val))
          (k j.succ - k j.castSucc) (a j.castSucc) (a j.succ)) *
            trajectoryMeasure p hp (a (Fin.last m)).val (SkeletonForever safe) := by
  let u := k (Fin.last m)
  let S := SafeFDDSlice safe k hk (fun j => (a j).val)
  have hz : ∀ z ∈ S, z ⟨u,Finset.mem_Iic.mpr le_rfl⟩ = (a (Fin.last m)).val :=
    fun z hz => hz.1 (Fin.last m)
  have h := safeForeverTail_factor p hp safe x.val u S (a (Fin.last m)) hz
  have he : {ω : ℕ → α | frestrictLe u ω ∈ S ∧ ∀ r, safe (ω (u+r))} =
      {ω | (∀ j, ω (k j) = (a j).val) ∧ ∀ r, safe (ω r)} := by
    ext ω
    constructor
    · rintro ⟨hS,hs⟩
      refine ⟨hS.1,fun r => ?_⟩
      by_cases hru : r ≤ u
      · exact hS.2 ⟨r,Finset.mem_Iic.mpr hru⟩
      · have hur : u ≤ r := by omega
        simpa only [Nat.add_sub_of_le hur] using hs (r-u)
    · rintro ⟨ho,hs⟩
      exact ⟨⟨ho,fun r => hs r.val⟩,fun r => hs (u+r)⟩
  rw [he,show frestrictLe u ⁻¹' S = KilledFDDEvent safe k (fun j => (a j).val) from
    safeFDDSlice_preimage safe k hk _,trajectoryMeasure_killed_fdd p hp safe x k hk a] at h
  exact h

end InhomogeneousModels.ConditionedBirth
