module

public import InhomogeneousModels.ConditionedBirthForeverProbability
public import DetStructures.Path.Discrete.FDD

/-! Prefix factorization for infinite survival of the actual skeleton. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped ENNReal BigOperators Topology

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def SkeletonForever (safe : α → Prop) : Set (ℕ → α) := {ω | ∀ k, safe (ω k)}

theorem measurableSet_skeletonForever (safe : α → Prop) :
    MeasurableSet (SkeletonForever safe) := by
  unfold SkeletonForever
  measurability

def PinnedSurvival (safe : α → Prop) (m d : ℕ) (y z : α) : Set (ℕ → α) :=
  {ω | ω m = y ∧ ω (m+d) = z ∧ ∀ k ≤ m+d, safe (ω k)}

theorem measurableSet_pinnedSurvival (safe : α → Prop) (m d : ℕ) (y z : α) :
    MeasurableSet (PinnedSurvival safe m d y z) := by
  unfold PinnedSurvival
  measurability

private theorem pinnedSurvival_succ (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m d : ℕ) (y z : {a // safe a}) :
    trajectoryMeasure p hp x (PinnedSurvival safe m (d+1) y.val z.val) =
      ∑' w : {a // safe a},
        trajectoryMeasure p hp x (PinnedSurvival safe m d y.val w.val) *
          ENNReal.ofReal (p w.val z.val) := by
  let S (w : {a // safe a}) : Set (Finset.Iic (m+d) → α) :=
    {v | v ⟨m, Finset.mem_Iic.mpr (Nat.le_add_right m d)⟩ = y.val ∧
      v ⟨m+d, Finset.mem_Iic.mpr le_rfl⟩ = w.val ∧ ∀ k, safe (v k)}
  let E (w : {a // safe a}) : Set (ℕ → α) :=
    {ω | frestrictLe (m+d) ω ∈ S w ∧ ω (m+d+1) = z.val}
  have hpre (w : {a // safe a}) :
      frestrictLe (m+d) ⁻¹' S w = PinnedSurvival safe m d y.val w.val := by
    ext ω
    simp only [S, PinnedSurvival, mem_preimage, mem_ofPred_eq, frestrictLe_apply]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,h₂,fun k hk => h₃ ⟨k,Finset.mem_Iic.mpr hk⟩⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,h₂,fun k => h₃ k.val (Finset.mem_Iic.mp k.property)⟩
  have he : PinnedSurvival safe m (d+1) y.val z.val = ⋃ w, E w := by
    ext ω
    constructor
    · rintro ⟨hy,hz,hs⟩
      refine mem_iUnion.mpr ⟨⟨ω (m+d), hs _ (by omega)⟩, ?_⟩
      refine ⟨⟨hy,rfl,fun k => hs k.val (by have := Finset.mem_Iic.mp k.property; omega)⟩, ?_⟩
      simpa only [Nat.add_assoc] using hz
    · intro h
      obtain ⟨w,hw⟩ := mem_iUnion.mp h
      refine ⟨hw.1.1, by simpa only [Nat.add_assoc] using hw.2, ?_⟩
      intro k hk
      by_cases hk' : k ≤ m+d
      · exact hw.1.2.2 ⟨k,Finset.mem_Iic.mpr hk'⟩
      · have heq : k = m+d+1 := by omega
        rw [heq, hw.2]
        exact z.property
  have hm (w : {a // safe a}) : MeasurableSet (E w) := by
    unfold E
    measurability
  have hd : Pairwise (fun w v : {a // safe a} => Disjoint (E w) (E v)) := by
    intro w v hwv
    apply disjoint_left.mpr
    intro ω hw hv
    exact hwv (Subtype.ext (hw.1.2.1.symm.trans hv.1.2.1))
  rw [he, measure_iUnion hd hm]
  apply tsum_congr
  intro w
  change trajectoryMeasure p hp x
    {ω | frestrictLe (m+d) ω ∈ S w ∧ ω (m+d+1) = z.val} = _
  rw [trajectoryMeasure_prefix_next_pinned p hp x w.val z.val (m+d) (S w)
    (fun v hv => hv.2.1), hpre]

                                                                       
                                                                       
theorem pinnedSurvival_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m d : ℕ) (y z : {a // safe a}) :
    trajectoryMeasure p hp x (PinnedSurvival safe m d y.val z.val) =
      trajectoryMeasure p hp x (PrefixEvent safe m y.val) *
        ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val)) d y z := by
  induction d generalizing z with
  | zero =>
    by_cases hyz : y=z
    · subst z
      have he : PinnedSurvival safe m 0 y.val y.val = PrefixEvent safe m y.val := by
        ext ω
        simp [PinnedSurvival, PrefixEvent]
      simp [he, ennPower]
    · have he : PinnedSurvival safe m 0 y.val z.val = ∅ := by
        ext ω
        simp only [PinnedSurvival, Nat.add_zero, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hy hz
        exact (hyz (Subtype.ext (hy.symm.trans hz))).elim
      simp [he, ennPower,hyz]
  | succ d ih =>
    rw [pinnedSurvival_succ, ennPower_succ_right]
    simp_rw [ih,mul_assoc]
    exact ENNReal.tsum_mul_left

theorem prefixSafe_eq_joint_union (safe : α → Prop) (d : ℕ) :
    PrefixSafe safe d = ⋃ z : {a // safe a}, PrefixEvent safe d z.val := by
  ext ω
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨⟨ω d,h d le_rfl⟩,rfl,h⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact hz.2

theorem prefixSafe_measure_eq_sum (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (d : ℕ) (y : {a // safe a}) :
    trajectoryMeasure p hp y.val (PrefixSafe safe d) =
      ∑' z : {a // safe a},
        ennPower (fun u v : {a // safe a} => ENNReal.ofReal (p u.val v.val)) d y z := by
  rw [prefixSafe_eq_joint_union, measure_iUnion]
  · exact tsum_congr (fun z => trajectoryMeasure_prefixEvent_eq_ennPower p hp safe d y z)
  · intro z w hzw
    apply disjoint_left.mpr
    intro ω hz hw
    exact hzw (Subtype.ext (hz.1.symm.trans hw.1))
  · exact fun z => measurableSet_prefixEvent safe d z.val

def PinnedPrefixSafe (safe : α → Prop) (m d : ℕ) (y : α) : Set (ℕ → α) :=
  {ω | ω m = y ∧ ∀ k ≤ m+d, safe (ω k)}

theorem measurableSet_pinnedPrefixSafe (safe : α → Prop) (m d : ℕ) (y : α) :
    MeasurableSet (PinnedPrefixSafe safe m d y) := by
  unfold PinnedPrefixSafe
  measurability

theorem pinnedPrefixSafe_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m d : ℕ) (y : {a // safe a}) :
    trajectoryMeasure p hp x (PinnedPrefixSafe safe m d y.val) =
      trajectoryMeasure p hp x (PrefixEvent safe m y.val) *
        trajectoryMeasure p hp y.val (PrefixSafe safe d) := by
  have he : PinnedPrefixSafe safe m d y.val =
      ⋃ z : {a // safe a}, PinnedSurvival safe m d y.val z.val := by
    ext ω
    constructor
    · rintro ⟨hy,hs⟩
      exact mem_iUnion.mpr ⟨⟨ω (m+d),hs _ le_rfl⟩,hy,rfl,hs⟩
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact ⟨hz.1,hz.2.2⟩
  rw [he,measure_iUnion, prefixSafe_measure_eq_sum, ← ENNReal.tsum_mul_left]
  · exact tsum_congr (fun z => pinnedSurvival_factor p hp safe x m d y z)
  · intro z w hzw
    apply disjoint_left.mpr
    intro ω hz hw
    exact hzw (Subtype.ext (hz.2.1.symm.trans hw.2.1))
  · exact fun z => measurableSet_pinnedSurvival safe m d y.val z.val

/-- Infinite safety is a decreasing limit of the actual finite skeleton
events, even after fixing an earlier endpoint. -/
theorem pinnedForever_factor (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (safe : α → Prop)
    (x : α) (m : ℕ) (y : {a // safe a}) :
    trajectoryMeasure p hp x {ω | ω m = y.val ∧ ∀ k, safe (ω k)} =
      trajectoryMeasure p hp x (PrefixEvent safe m y.val) *
        trajectoryMeasure p hp y.val (SkeletonForever safe) := by
  have hanti : Antitone (fun d => PinnedPrefixSafe safe m d y.val) := by
    intro d e hde ω hω
    exact ⟨hω.1,fun k hk => hω.2 k (by omega)⟩
  have hanti' : Antitone (PrefixSafe safe) := by
    intro d e hde ω hω k hk
    exact hω k (hk.trans hde)
  have hlim := tendsto_measure_iInter_atTop (μ := trajectoryMeasure p hp x)
    (fun d : ℕ => (measurableSet_pinnedPrefixSafe safe m d y.val).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  have hlim' := tendsto_measure_iInter_atTop (μ := trajectoryMeasure p hp y.val)
    (fun d : ℕ => (measurableSet_prefixSafe safe d).nullMeasurableSet)
    hanti' ⟨0,measure_ne_top _ _⟩
  have he : (⋂ d, PinnedPrefixSafe safe m d y.val) =
      {ω : ℕ → α | ω m = y.val ∧ ∀ k, safe (ω k)} := by
    ext ω
    simp only [mem_iInter, PinnedPrefixSafe, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨(h 0).1,fun k => (h k).2 k (by omega)⟩
    · rintro ⟨hy,hs⟩ d
      exact ⟨hy,fun k _ => hs k⟩
  have he' : (⋂ d, PrefixSafe safe d) = SkeletonForever safe := by
    ext ω
    simp only [mem_iInter, PrefixSafe, SkeletonForever, mem_ofPred_eq]
    exact ⟨fun h k => h k k le_rfl,fun h d k _ => h k⟩
  rw [he] at hlim
  rw [he'] at hlim'
  have hmul := ENNReal.Tendsto.const_mul hlim'
    (Or.inr (measure_ne_top (trajectoryMeasure p hp x) (PrefixEvent safe m y.val)))
  exact tendsto_nhds_unique hlim (by
    simpa only [Function.comp_def, pinnedPrefixSafe_factor p hp safe x m _ y] using hmul)

end InhomogeneousModels.ConditionedBirth
