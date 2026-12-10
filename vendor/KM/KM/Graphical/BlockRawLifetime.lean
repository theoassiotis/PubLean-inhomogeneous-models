module

public import KM.Graphical.BlockRawPaths

/-! Absorption and the first cemetery time on the actual raw path space.
The lifetime is the same pointwise under a liveness-preserving lower
projection, and finite lifetimes are detected by current cemetery status. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace KM.Graphical.BlockRawPath

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

private theorem plateau_right (f : PathSpace.Space α) (s : ℝ) :
    ∃ r > s, ∀ t ∈ Ioo s r, PathSpace.eval t f = PathSpace.eval s f := by
  have h := f.property.isRightContinuous s
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp h

private theorem exists_rational_eval_eq (f : PathSpace.Space α) (s t : ℝ) (hst : s < t) :
    ∃ q : ℚ, s < (q:ℝ) ∧ (q:ℝ) < t ∧ PathSpace.eval (q:ℝ) f = PathSpace.eval s f := by
  obtain ⟨r, hsr, hr⟩ := plateau_right f s
  obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min hst hsr)
  exact ⟨q, hq, (lt_min_iff.mp hu).1, hr q ⟨hq, (lt_min_iff.mp hu).2⟩⟩

/-- That `none` persists at every pair of successive physical times. -/
def Absorbing {S : Type*} [TopologicalSpace (Option S)] (f : PathSpace.Space (Option S)) : Prop :=
  ∀ s t : ℝ, s ≤ t → PathSpace.eval s f = none → PathSpace.eval t f = none

/-- Absorption on a rational trace persists on the càdlàg path. -/
theorem absorbing_of_rational {S : Type*} [TopologicalSpace (Option S)] [DiscreteTopology (Option S)]
    (f : PathSpace.Space (Option S))
    (h : ∀ s t : ℚ, s ≤ t → PathSpace.eval (s:ℝ) f = none → PathSpace.eval (t:ℝ) f = none) :
    Absorbing f := by
  intro s t hst hs
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact hs
  obtain ⟨u, _, hut, hu⟩ := exists_rational_eval_eq f s t hlt
  obtain ⟨v, htv, _, hv⟩ := exists_rational_eval_eq f t (t+1) (by linarith)
  exact hv.symm.trans (h u v (by exact_mod_cast (hut.trans htv).le) (hu.trans hs))

/-- The almost sure rational absorption property transfers to the full law. -/
theorem ae_absorbing_of_trace {S : Type*} [TopologicalSpace (Option S)] [DiscreteTopology (Option S)]
    [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)]
    (μ : Measure (PathSpace.Space (Option S)))
    (h : ∀ᵐ f ∂μ.map BlockRawTrace.rationalTrace, ∀ s t : ℚ,
      s ≤ t → f s = none → f t = none) : ∀ᵐ f ∂μ, Absorbing f := by
  have hm : MeasurableSet {f : ℚ → Option S | ∀ s t : ℚ, s ≤ t → f s = none → f t = none} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    have hs : MeasurableSet {f : ℚ → Option S | f s = none} := by
      change MeasurableSet ((fun f : ℚ → Option S => f s) ⁻¹' {none})
      exact (measurable_pi_apply s) (measurableSet_singleton none)
    have ht : MeasurableSet {f : ℚ → Option S | f t = none} := by
      change MeasurableSet ((fun f : ℚ → Option S => f t) ⁻¹' {none})
      exact (measurable_pi_apply t) (measurableSet_singleton none)
    convert hs.compl.union ht using 1
    ext f
    simp [imp_iff_not_or]
  have h' := (ae_map_iff BlockRawTrace.measurable_rationalTrace.aemeasurable hm).1 h
  exact h'.mono fun f hf => absorbing_of_rational f hf

/-- At a deterministic cut the event of having reached the cemetery is
exactly the event that the path's lifetime has elapsed. -/
theorem lifetime_le_iff {S : Type*} [TopologicalSpace (Option S)] [DiscreteTopology (Option S)]
    (f : PathSpace.Space (Option S)) (ha : Absorbing f) (s : ℝ≥0) :
    lifetime f ≤ (s:ℝ≥0∞) ↔ PathSpace.eval (s:ℝ) f = none := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨r, hr, hquiet⟩ := plateau_right f (s:ℝ)
    let t : ℝ≥0 := ⟨((s:ℝ)+r)/2,
      div_nonneg (add_nonneg s.property (s.property.trans hr.le)) (by norm_num)⟩
    have hst : s < t := by change (s:ℝ) < ((s:ℝ)+r)/2; linarith
    have htr : (t:ℝ) < r := by change ((s:ℝ)+r)/2 < r; linarith
    have hlive : PathSpace.eval (t:ℝ) f ≠ none := by
      rw [hquiet t ⟨hst, htr⟩]
      exact hs
    have ht : (t:ℝ≥0∞) ≤ lifetime f := by
      apply le_sInf
      rintro _ ⟨u, hu, rfl⟩
      have hlt : (t:ℝ) < (u:ℝ) := lt_of_not_ge (fun htu => hlive (ha u t htu hu))
      exact ENNReal.coe_le_coe.2 hlt.le
    exact (not_le_of_gt (show (s:ℝ≥0∞) < (t:ℝ≥0∞) by exact_mod_cast hst)) (ht.trans h)
  · intro h
    apply sInf_le
    exact ⟨s, h, rfl⟩

/-- Cemetery detection at rational times generates the first cemetery time. -/
theorem measurable_lifetime {S : Type*} [TopologicalSpace (Option S)]
    [DiscreteTopology (Option S)] [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] :
    Measurable (lifetime (α := S)) := by
  classical
  apply measurable_of_Iio
  intro b
  have he : lifetime (α := S) ⁻¹' Iio b =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ (BlockRawRational.time q : ℝ≥0∞) < b},
        {f | PathSpace.eval (q.val : ℝ) f = none} := by
    ext f
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hf
      rw [lifetime, sInf_lt_iff] at hf
      obtain ⟨_, ⟨t, ht, rfl⟩, htb⟩ := hf
      obtain ⟨c, htc, hcb⟩ := exists_between htb
      have hc : c ≠ ⊤ := ne_top_of_lt hcb
      have htc' : (t : ℝ) < (c.toNNReal : ℝ) := by
        exact ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hc])
      obtain ⟨q, htq, hqc, hq⟩ := exists_rational_eval_eq f t c.toNNReal htc'
      have hq0 : 0 ≤ q := by exact_mod_cast t.property.trans htq.le
      have hqt : BlockRawRational.time q < c.toNNReal := by
        change max (q : ℝ) 0 < _
        rw [max_eq_left (by exact_mod_cast hq0)]
        exact hqc
      have hqb : (BlockRawRational.time q : ℝ≥0∞) < b := by
        calc
          _ < (c.toNNReal : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hqt
          _ = c := ENNReal.coe_toNNReal hc
          _ < b := hcb
      exact ⟨⟨q, hq0, hqb⟩, hq.trans ht⟩
    · rintro ⟨q, hq⟩
      apply lt_of_le_of_lt ?_ q.property.2
      apply sInf_le
      refine ⟨BlockRawRational.time q, ?_, rfl⟩
      have hqtime : (BlockRawRational.time q : ℝ) = (q.val : ℝ) :=
        max_eq_left (by exact_mod_cast q.property.1)
      change PathSpace.eval (BlockRawRational.time q : ℝ) f = none
      rwa [hqtime]
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (PathSpace.measurable_eval (q.val : ℝ)) (measurableSet_singleton none)

end KM.Graphical.BlockRawPath
