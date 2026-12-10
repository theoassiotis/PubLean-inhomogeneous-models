module

public import InhomogeneousModels.ConditionedBirthForever

/-! The killed segment law after an arbitrary finite history. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def SafeSegment (safe : α → Prop) (m : ℕ) (S : Set (Finset.Iic m → α))
    (d : ℕ) (y : α) : Set (ℕ → α) :=
  {ω | frestrictLe m ω ∈ S ∧ ω (m+d) = y ∧ ∀ k ≤ d, safe (ω (m+k))}

theorem measurableSet_safeSegment (safe : α → Prop) (m : ℕ)
    (S : Set (Finset.Iic m → α)) (d : ℕ) (y : α) :
    MeasurableSet (SafeSegment safe m S d y) := by
  unfold SafeSegment
  measurability

private theorem safeSegment_succ (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m : ℕ) (S : Set (Finset.Iic m → α)) (d : ℕ) (y : {a // safe a}) :
    trajectoryMeasure p hp x (SafeSegment safe m S (d+1) y.val) =
      ∑' z : {a // safe a}, trajectoryMeasure p hp x (SafeSegment safe m S d z.val) *
        ENNReal.ofReal (p z.val y.val) := by
  let T (z : {a // safe a}) : Set (Finset.Iic (m+d) → α) :=
    {v | frestrictLe₂ (π := fun _ => α) (Nat.le_add_right m d) v ∈ S ∧
      v ⟨m+d, Finset.mem_Iic.mpr le_rfl⟩ = z.val ∧
      ∀ k (hk : k ≤ d), safe (v ⟨m+k,Finset.mem_Iic.mpr (by omega)⟩)}
  let E (z : {a // safe a}) : Set (ℕ → α) :=
    {ω | frestrictLe (m+d) ω ∈ T z ∧ ω (m+d+1) = y.val}
  have hpre (z : {a // safe a}) :
      frestrictLe (m+d) ⁻¹' T z = SafeSegment safe m S d z.val := by
    ext ω
    rfl
  have he : SafeSegment safe m S (d+1) y.val = ⋃ z, E z := by
    ext ω
    constructor
    · rintro ⟨hS,hy,hs⟩
      refine mem_iUnion.mpr ⟨⟨ω (m+d),hs d (by omega)⟩,?_⟩
      refine ⟨⟨hS,rfl,fun k hk => hs k (by omega)⟩,?_⟩
      simpa only [Nat.add_assoc] using hy
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      refine ⟨hz.1.1,by simpa only [Nat.add_assoc] using hz.2,?_⟩
      intro k hk
      by_cases hk' : k ≤ d
      · exact hz.1.2.2 k hk'
      · have heq : k = d+1 := by omega
        rw [heq,← Nat.add_assoc,hz.2]
        exact y.property
  have hm (z : {a // safe a}) : MeasurableSet (E z) := by unfold E; measurability
  have hd : Pairwise (fun z w : {a // safe a} => Disjoint (E z) (E w)) := by
    intro z w hzw
    apply disjoint_left.mpr
    intro ω hz hw
    exact hzw (Subtype.ext (hz.1.2.1.symm.trans hw.1.2.1))
  rw [he,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  change trajectoryMeasure p hp x
    {ω | frestrictLe (m+d) ω ∈ T z ∧ ω (m+d+1) = y.val} = _
  rw [trajectoryMeasure_prefix_next_pinned p hp x z.val y.val (m+d) (T z)
    (fun v hv => hv.2.1),hpre]

                                                                          
                                                                      
theorem safeSegment_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m : ℕ) (S : Set (Finset.Iic m → α)) (z : {a // safe a})
    (hz : ∀ v ∈ S, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩ = z.val)
    (d : ℕ) (y : {a // safe a}) :
    trajectoryMeasure p hp x (SafeSegment safe m S d y.val) =
      trajectoryMeasure p hp x (frestrictLe m ⁻¹' S) *
        ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val)) d z y := by
  induction d generalizing y with
  | zero =>
    by_cases hzy : z=y
    · subst y
      have he : SafeSegment safe m S 0 z.val = frestrictLe m ⁻¹' S := by
        ext ω
        constructor
        · exact fun h => h.1
        · intro h
          have he := hz _ h
          change ω m = z.val at he
          exact ⟨h,he,fun k hk => by
            have hk0 : k=0 := by omega
            simpa only [hk0,Nat.add_zero,he] using z.property⟩
      simp [he,ennPower]
    · have he : SafeSegment safe m S 0 y.val = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω h
        have he := hz _ h.1
        change ω m = z.val at he
        exact hzy (Subtype.ext (he.symm.trans (by simpa only [Nat.add_zero] using h.2.1)))
      simp [he,ennPower,hzy]
  | succ d ih =>
    rw [safeSegment_succ,ennPower_succ_right]
    simp_rw [ih,mul_assoc]
    exact ENNReal.tsum_mul_left

end InhomogeneousModels.ConditionedBirth
