module

public import InhomogeneousModels.ConditionedDiscreteSurvival
public import Mathlib.MeasureTheory.Measure.Continuity

                                                                     
                                                               
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped BigOperators ENNReal Topology

namespace InhomogeneousModels.ConditionedDiscrete

/-- All update edges before the prescribed time satisfy the source rule. -/
def SafeEdges {α : Type*} (R : α → α → Prop) (m : ℕ) : Set (ℕ → α) :=
  {ω | ∀ k, k<m → R (ω k) (ω (k+1))}

/-- The original independent paths have no collision or intersection. -/
def ForeverEdges {α : Type*} (R : α → α → Prop) : Set (ℕ → α) :=
  {ω | ∀ k, R (ω k) (ω (k+1))}

                                                                        
def EdgeSegment {α : Type*} (R : α → α → Prop) (m : ℕ)
    (A : Set (Finset.Iic m → α)) (d : ℕ) (z : α) : Set (ℕ → α) :=
  {ω | frestrictLe m ω ∈ A ∧ ω (m+d)=z ∧ ω ∈ SafeEdges R (m+d)}

section Generic
variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

private def segmentSlice (R : α → α → Prop) (m : ℕ)
    (A : Set (Finset.Iic m → α)) (d : ℕ) (z : α) : Set (Finset.Iic (m+d) → α) :=
  {v | frestrictLe₂ (π := fun _ => α) (Nat.le_add_right m d) v ∈ A ∧
    v ⟨m+d,Finset.mem_Iic.mpr le_rfl⟩=z ∧
    ∀ k (hk : k<m+d), R
      (v ⟨k,Finset.mem_Iic.mpr (by omega)⟩)
      (v ⟨k+1,Finset.mem_Iic.mpr (by omega)⟩)}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem segmentSlice_preimage (R : α → α → Prop) (m : ℕ)
    (A : Set (Finset.Iic m → α)) (d : ℕ) (z : α) :
    frestrictLe (m+d) ⁻¹' segmentSlice R m A d z = EdgeSegment R m A d z := by
  ext ω
  rfl

/-- Append one surviving edge to the arbitrary original independent prefix. -/
theorem edgeSegment_succ (p : α → α → ℝ) (hp : ∀ x, DetStructures.CountingProbability (p x))
    (R : α → α → Prop) (x : α) (m : ℕ) (A : Set (Finset.Iic m → α)) (d : ℕ) (y : α) :
    DetStructures.Path.trajectoryMeasure p hp x (EdgeSegment R m A (d+1) y) =
      ∑' z, DetStructures.Path.trajectoryMeasure p hp x (EdgeSegment R m A d z) *
        ENNReal.ofReal (if R z y then p z y else 0) := by
  let E (z : α) := {ω : ℕ → α |
    ω ∈ EdgeSegment R m A d z ∧ ω (m+d+1)=y ∧ R z y}
  have hm (z : α) : MeasurableSet (E z) := by
    unfold E EdgeSegment SafeEdges
    measurability
  have hd : Pairwise (fun z w => Disjoint (E z) (E w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    rintro ω ⟨⟨_,hz,_⟩,_,_⟩ ⟨⟨_,hw,_⟩,_,_⟩
    exact hzw (hz.symm.trans hw)
  have hU : EdgeSegment R m A (d+1) y=⋃ z, E z := by
    ext ω
    constructor
    · rintro ⟨hA,hy,hR⟩
      refine mem_iUnion.mpr ⟨ω (m+d),⟨hA,rfl,fun k hk => hR k (by omega)⟩,
        by simpa only [Nat.add_assoc] using hy,?_⟩
      have h := hR (m+d) (by omega)
      simpa only [Nat.add_assoc] using hy ▸ h
    · intro h
      obtain ⟨z,⟨hA,hz,hR⟩,hy,hzy⟩ := mem_iUnion.mp h
      refine ⟨hA,by simpa only [Nat.add_assoc] using hy,?_⟩
      intro k hk
      by_cases hkm : k<m+d
      · exact hR k hkm
      · have he : k=m+d := by omega
        simpa only [he,hz,hy] using hzy
  rw [hU,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  by_cases hR : R z y
  · have hfac := DetStructures.Path.trajectoryMeasure_prefix_next_pinned p hp x z y (m+d)
      (segmentSlice R m A d z) (fun v hv => hv.2.1)
    have he : E z = {ω : ℕ → α |
        frestrictLe (m+d) ω ∈ segmentSlice R m A d z ∧ ω (m+d+1)=y} := by
      ext ω
      simp only [E,mem_ofPred_eq,hR,and_true]
      rfl
    rw [he,hfac,segmentSlice_preimage,ite_eq_left hR]
  · have he : E z=∅ := by ext ω; simp [E,hR]
    rw [he,measure_empty,ite_eq_right hR,ENNReal.ofReal_zero,mul_zero]

                                                                          
                                                                   
theorem edgeSegment_factorization (p : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (R : α → α → Prop)
    (x y z : α) (m : ℕ) (A : Set (Finset.Iic m → α))
    (hA : ∀ v ∈ A, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩=y) (d : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x (EdgeSegment R m A d z) =
      DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R m) *
        DetStructures.Path.ennPower (fun a b => ENNReal.ofReal (if R a b then p a b else 0)) d y z := by
  induction d generalizing z with
  | zero =>
    by_cases hyz : y=z
    · have he : EdgeSegment R m A 0 z = frestrictLe m ⁻¹' A ∩ SafeEdges R m := by
        ext ω
        simp only [EdgeSegment,SafeEdges,mem_ofPred_eq,mem_inter_iff,mem_preimage,Nat.add_zero]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hA _ h.1).trans hyz,h.2⟩⟩
      simp [he,DetStructures.Path.ennPower,hyz]
    · have he : EdgeSegment R m A 0 z=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hyz ((hA _ hω.1).symm.trans (by simpa using hω.2.1))
      simp [he,DetStructures.Path.ennPower,hyz]
  | succ d ih =>
    rw [edgeSegment_succ,DetStructures.Path.ennPower_succ_right]
    simp_rw [ih,mul_assoc]
    exact ENNReal.tsum_mul_left

/-- Dropping the later endpoint gives the exact finite survival law. -/
theorem pinnedPrefix_survival_factorization (p : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (R : α → α → Prop)
    (x y : α) (m : ℕ) (A : Set (Finset.Iic m → α))
    (hA : ∀ v ∈ A, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩=y) (d : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R (m+d)) =
      DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R m) *
        DetStructures.Path.trajectoryMeasure p hp y (SafeEdges R d) := by
  have he : frestrictLe m ⁻¹' A ∩ SafeEdges R (m+d) = ⋃ z, EdgeSegment R m A d z := by
    ext ω
    exact ⟨fun h => mem_iUnion.mpr ⟨ω (m+d),h.1,rfl,h.2⟩,
      fun h => by obtain ⟨z,hz⟩ := mem_iUnion.mp h; exact ⟨hz.1,hz.2.2⟩⟩
  have hm (z : α) : MeasurableSet (EdgeSegment R m A d z) := by
    unfold EdgeSegment SafeEdges
    measurability
  have hd : Pairwise (fun z w => Disjoint (EdgeSegment R m A d z) (EdgeSegment R m A d w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    rintro ω ⟨_,hz,_⟩ ⟨_,hw,_⟩
    exact hzw (hz.symm.trans hw)
  have hsafe : SafeEdges R d=⋃ z, EdgeEvent R d z := by
    ext ω
    exact ⟨fun h => mem_iUnion.mpr ⟨ω d,rfl,h⟩,
      fun h => by obtain ⟨z,hz⟩ := mem_iUnion.mp h; exact hz.2⟩
  have hmd (z : α) : MeasurableSet (EdgeEvent R d z) := by unfold EdgeEvent; measurability
  have hdd : Pairwise (fun z w => Disjoint (EdgeEvent R d z) (EdgeEvent R d w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    rintro ω ⟨hz,_⟩ ⟨hw,_⟩
    exact hzw (hz.symm.trans hw)
  rw [he,measure_iUnion hd hm,hsafe,measure_iUnion hdd hmd]
  simp_rw [edgeSegment_factorization p hp R x y _ m A hA d,
    edgeEvent_eq_ennPower p hp R y _ d]
  exact ENNReal.tsum_mul_left

/-- Sending the second cut to infinity conditions on the original infinite
survival event. Continuity from above handles the infinite horizon. -/
theorem pinnedPrefix_forever_factorization (p : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (R : α → α → Prop)
    (x y : α) (m : ℕ) (A : Set (Finset.Iic m → α))
    (hA : ∀ v ∈ A, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩=y) :
    DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ ForeverEdges R) =
      DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R m) *
        DetStructures.Path.trajectoryMeasure p hp y (ForeverEdges R) := by
  have hm (d : ℕ) : MeasurableSet (SafeEdges R d) := by unfold SafeEdges; measurability
  have hanti : Antitone (fun d : ℕ => SafeEdges R d) := by
    intro d e hde ω hω k hk
    exact hω k (hk.trans_le hde)
  have hlim (x : α) : Tendsto (fun d => DetStructures.Path.trajectoryMeasure p hp x (SafeEdges R d))
      atTop (𝓝 (DetStructures.Path.trajectoryMeasure p hp x (ForeverEdges R))) := by
    have he : (⋂ d : ℕ, SafeEdges R d)=ForeverEdges R := by
      ext ω
      simp only [mem_iInter,SafeEdges,ForeverEdges,mem_ofPred_eq]
      exact ⟨fun h k => h (k+1) k (by omega),fun h _ k _ => h k⟩
    rw [← he]
    exact tendsto_measure_iInter_atTop (fun d => (hm d).nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  have hpre : MeasurableSet (frestrictLe m ⁻¹' A) :=
    (measurable_frestrictLe (X := fun _ => α) m) (Set.to_countable A |>.measurableSet)
  have hlimA : Tendsto (fun d => DetStructures.Path.trajectoryMeasure p hp x
      (frestrictLe m ⁻¹' A ∩ SafeEdges R (m+d))) atTop
      (𝓝 (DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ ForeverEdges R))) := by
    have he : (⋂ d : ℕ, frestrictLe m ⁻¹' A ∩ SafeEdges R (m+d)) =
        frestrictLe m ⁻¹' A ∩ ForeverEdges R := by
      ext ω
      simp only [mem_iInter,mem_inter_iff,SafeEdges,ForeverEdges,mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(h 0).1,fun k => (h (k+1)).2 k (by omega)⟩
      · rintro ⟨hA,hR⟩ d
        exact ⟨hA,fun k _ => hR k⟩
    rw [← he]
    exact tendsto_measure_iInter_atTop (fun d => (hpre.inter (hm _)).nullMeasurableSet)
      (fun d e hde => inter_subset_inter_right _ (hanti (Nat.add_le_add_left hde m)))
      ⟨0,measure_ne_top _ _⟩
  have hright := ENNReal.Tendsto.const_mul
    (a := DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R m))
    (hlim y) (Or.inr (measure_ne_top _ _))
  exact tendsto_nhds_unique hlimA (hright.congr (fun d =>
    (pinnedPrefix_survival_factorization p hp R x y m A hA d).symm))

                                                                   
                                                                
                                                         
theorem pinnedPrefix_endpoint_forever_factorization (p : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (R : α → α → Prop)
    (x y z : α) (m : ℕ) (A : Set (Finset.Iic m → α))
    (hA : ∀ v ∈ A, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩=y) (d : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x
      ({ω | frestrictLe m ω ∈ A ∧ ω (m+d)=z} ∩ ForeverEdges R) =
      DetStructures.Path.trajectoryMeasure p hp x (frestrictLe m ⁻¹' A ∩ SafeEdges R m) *
        DetStructures.Path.ennPower (fun a b => ENNReal.ofReal (if R a b then p a b else 0)) d y z *
          DetStructures.Path.trajectoryMeasure p hp z (ForeverEdges R) := by
  let B : Set (Finset.Iic (m+d) → α) :=
    {v | frestrictLe₂ (π := fun _ => α) (Nat.le_add_right m d) v ∈ A ∧
      v ⟨m+d,Finset.mem_Iic.mpr le_rfl⟩=z}
  have hB : ∀ v ∈ B, v ⟨m+d,Finset.mem_Iic.mpr le_rfl⟩=z := fun _ h => h.2
  have h := pinnedPrefix_forever_factorization p hp R x z (m+d) B hB
  have he : frestrictLe (m+d) ⁻¹' B = {ω : ℕ → α | frestrictLe m ω ∈ A ∧ ω (m+d)=z} := rfl
  have he' : frestrictLe (m+d) ⁻¹' B ∩ SafeEdges R (m+d) = EdgeSegment R m A d z := by
    ext ω
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  rw [he',edgeSegment_factorization p hp R x y z m A hA d,he] at h
  exact h

end Generic
end InhomogeneousModels.ConditionedDiscrete
