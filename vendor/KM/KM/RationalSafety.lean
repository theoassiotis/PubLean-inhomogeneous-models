module

public import KM.PathSpace

/-! All-real-time safety for discrete right-continuous paths is measurable.
The terminal time is tested explicitly, including when it is irrational. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KM.RationalSafety

theorem safety_iff_rat {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : ℝ → α) (hf : IsRightContinuous f) (safe : α → Prop)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ s : ℝ, 0 ≤ s → s ≤ t → safe (f s)) ↔
      safe (f t) ∧ ∀ q : ℚ, 0 ≤ q → (q : ℝ) < t → safe (f q) := by
  constructor
  · intro h
    exact ⟨h t ht le_rfl, fun q hq hqt => h q (by exact_mod_cast hq) hqt.le⟩
  · rintro ⟨hend, hrat⟩ s hs hst
    by_cases he : s = t
    · simpa only [he] using hend
    · have hlt : s < t := lt_of_le_of_ne hst he
      have hlocal : ∀ᶠ u in 𝓝[>] s, f u = f s := by
        have h := hf s
        rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
        exact h
      obtain ⟨u, hsu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlocal
      obtain ⟨q, hsq, hqu⟩ := exists_rat_btwn (lt_min hsu hlt)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hs.trans hsq.le)
      have hp := hrat q hq0 (hqu.trans_le (min_le_right _ _))
      rw [hu ⟨hsq, hqu.trans_le (min_le_left _ _)⟩] at hp
      exact hp

theorem measurableSet_safety {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] (safe : α → Prop) (hsafe : MeasurableSet {a | safe a})
    (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet {f : PathSpace.Space α | ∀ s : ℝ, 0 ≤ s → s ≤ t → safe (f.val s)} := by
  have he : {f : PathSpace.Space α | ∀ s : ℝ, 0 ≤ s → s ≤ t → safe (f.val s)} =
      {f | safe (f.val t)} ∩
        ⋂ q : ℚ, {f | 0 ≤ q → (q : ℝ) < t → safe (f.val q)} := by
    ext f
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact safety_iff_rat f.val f.property.isRightContinuous safe t ht
  rw [he]
  apply MeasurableSet.inter (hsafe.preimage (PathSpace.measurable_eval t))
  apply MeasurableSet.iInter
  intro q
  by_cases hq : 0 ≤ q ∧ (q : ℝ) < t
  · simp only [hq.1, hq.2, true_implies]
    exact hsafe.preimage (PathSpace.measurable_eval q)
  · simp only [← and_imp, hq, false_implies, Set.ofPred_true, MeasurableSet.univ]

end KM.RationalSafety
