module

public import InhomogeneousModels.ConditionedBirthForeverFDDPrefix

/-! The surviving future factors from any finite prefix, with its actual
endpoint retained. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path
variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def SafeTail (safe : α → Prop) (m : ℕ) (S : Set (Finset.Iic m → α))
    (d : ℕ) : Set (ℕ → α) :=
  {ω | frestrictLe m ω ∈ S ∧ ∀ k ≤ d, safe (ω (m+k))}

theorem measurableSet_safeTail (safe : α → Prop) (m : ℕ)
    (S : Set (Finset.Iic m → α)) (d : ℕ) : MeasurableSet (SafeTail safe m S d) := by
  unfold SafeTail
  measurability

theorem safeTail_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m : ℕ) (S : Set (Finset.Iic m → α)) (z : {a // safe a})
    (hz : ∀ v ∈ S, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩ = z.val) (d : ℕ) :
    trajectoryMeasure p hp x (SafeTail safe m S d) =
      trajectoryMeasure p hp x (frestrictLe m ⁻¹' S) *
        trajectoryMeasure p hp z.val (PrefixSafe safe d) := by
  have he : SafeTail safe m S d = ⋃ y : {a // safe a}, SafeSegment safe m S d y.val := by
    ext ω
    constructor
    · rintro ⟨hS,hs⟩
      exact mem_iUnion.mpr ⟨⟨ω (m+d),hs d le_rfl⟩,hS,rfl,hs⟩
    · intro h
      obtain ⟨y,hy⟩ := mem_iUnion.mp h
      exact ⟨hy.1,hy.2.2⟩
  rw [he,measure_iUnion, prefixSafe_measure_eq_sum, ← ENNReal.tsum_mul_left]
  · exact tsum_congr (fun y => safeSegment_factor p hp safe x m S z hz d y)
  · intro y w hyw
    apply disjoint_left.mpr
    intro ω hy hw
    exact hyw (Subtype.ext (hy.2.1.symm.trans hw.2.1))
  · exact fun y => measurableSet_safeSegment safe m S d y.val

                                                                          
                                                                            
theorem safeForeverTail_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m : ℕ) (S : Set (Finset.Iic m → α)) (z : {a // safe a})
    (hz : ∀ v ∈ S, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩ = z.val) :
    trajectoryMeasure p hp x {ω | frestrictLe m ω ∈ S ∧ ∀ k, safe (ω (m+k))} =
      trajectoryMeasure p hp x (frestrictLe m ⁻¹' S) *
        trajectoryMeasure p hp z.val (SkeletonForever safe) := by
  have hanti : Antitone (SafeTail safe m S) := by
    intro d e hde ω hω
    exact ⟨hω.1,fun k hk => hω.2 k (hk.trans hde)⟩
  have hanti' : Antitone (PrefixSafe safe) := by
    intro d e hde ω hω k hk
    exact hω k (hk.trans hde)
  have hlim := tendsto_measure_iInter_atTop (μ := trajectoryMeasure p hp x)
    (fun d : ℕ => (measurableSet_safeTail safe m S d).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  have hlim' := tendsto_measure_iInter_atTop (μ := trajectoryMeasure p hp z.val)
    (fun d : ℕ => (measurableSet_prefixSafe safe d).nullMeasurableSet)
    hanti' ⟨0,measure_ne_top _ _⟩
  have he : (⋂ d, SafeTail safe m S d) =
      {ω : ℕ → α | frestrictLe m ω ∈ S ∧ ∀ k, safe (ω (m+k))} := by
    ext ω
    simp only [mem_iInter,SafeTail,mem_ofPred_eq]
    exact ⟨fun h => ⟨(h 0).1,fun k => (h k).2 k le_rfl⟩,
      fun ⟨hS,hs⟩ d => ⟨hS,fun k _ => hs k⟩⟩
  have he' : (⋂ d, PrefixSafe safe d) = SkeletonForever safe := by
    ext ω
    simp only [mem_iInter,PrefixSafe,SkeletonForever,mem_ofPred_eq]
    exact ⟨fun h k => h k k le_rfl,fun h d k _ => h k⟩
  rw [he] at hlim
  rw [he'] at hlim'
  have hmul := ENNReal.Tendsto.const_mul hlim'
    (Or.inr (measure_ne_top (trajectoryMeasure p hp x) (frestrictLe m ⁻¹' S)))
  exact tendsto_nhds_unique hlim (by
    simpa only [Function.comp_def,safeTail_factor p hp safe x m S z hz] using hmul)

end InhomogeneousModels.ConditionedBirth
