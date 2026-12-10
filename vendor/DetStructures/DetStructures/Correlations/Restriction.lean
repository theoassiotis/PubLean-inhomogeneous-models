module
public import DetStructures.PackedLaw

/-! Occupied-site cylinder events depend on a large enough actual finite square. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory
namespace DetStructures.CorrelationReduction

def finiteOccupied {N : ℕ} (a : State N) (z : Point) : Prop :=
  ∃ i : Fin z.1.val, entry a (z.1.val - 1) i = z.2

def finiteEvent {N k : ℕ} (z : Fin k → Point) : Set (State N) :=
  {a | ∀ i, finiteOccupied a (z i)}

theorem occupied_iff_finiteOccupied {N : ℕ} (ω : InfiniteState) (z : Point)
    (hz : z.1.val ≤ N) : Occupied ω z ↔ finiteOccupied (restrict N ω) z := by
  have hn : z.1.val - 1 < N := (Nat.sub_lt z.1.property (by omega)).trans_le hz
  have he (i : Fin z.1.val) : entry (restrict N ω) (z.1.val - 1) i = ω (z.1.val - 1) i := by
    have hi : i.val < N := i.isLt.trans_le hz
    simp [entry, restrict, hn, hi]
  simp only [Occupied, finiteOccupied, he]

theorem occupied_event_eq_preimage {N k : ℕ} (z : Fin k → Point)
    (hz : ∀ i, (z i).1.val ≤ N) :
    {ω : InfiniteState | ∀ i, Occupied ω (z i)} = restrict N ⁻¹' finiteEvent z := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, finiteEvent]
  exact forall_congr' fun i => occupied_iff_finiteOccupied ω (z i) (hz i)

theorem packedLaw_map_eq_finite {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (ht : 0 ≤ t) (hμ : PackedLaw E t μ) (N : ℕ) :
    μ.map (restrict N) = finitePackedMeasure E t ht N := by
  apply Measure.ext_of_singleton
  intro a
  rw [packedLaw_map_restrict hμ, finitePackedMeasure_singleton]

/-- Every set of finite states has its genuine counting-series probability. -/
theorem finitePackedMeasure_event (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) (s : Set (State N)) :
    (finitePackedMeasure E t ht N s).toReal =
      ∑' a : State N, if a ∈ s then pushBlock E N t (packed N) a else 0 := by
  have hw := pushBlock_countingProbability E N t ht (packed N)
  have hnon (a : State N) : 0 ≤ if a ∈ s then pushBlock E N t (packed N) a else 0 := by
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  have hs : Summable (fun a : State N => if a ∈ s then pushBlock E N t (packed N) a else 0) := by
    apply Summable.of_nonneg_of_le hnon _ hw.2.1
    intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a
  rw [finitePackedMeasure, PMF.toMeasure_apply _ (Set.to_countable s).measurableSet]
  have he : (∑' a : State N, s.indicator (finitePackedPMF E t ht N) a) =
      ENNReal.ofReal (∑' a : State N, if a ∈ s then pushBlock E N t (packed N) a else 0) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnon hs]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ s
    · simp only [Set.indicator_of_mem ha, ite_eq_left ha]
      rfl
    · simp [ha]
  rw [he, ENNReal.toReal_ofReal (tsum_nonneg hnon)]

theorem packedLaw_event_eq_tsum {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (ht : 0 ≤ t) (hμ : PackedLaw E t μ) {N k : ℕ} (z : Fin k → Point)
    (hz : ∀ i, (z i).1.val ≤ N) :
    (μ {ω | ∀ i, Occupied ω (z i)}).toReal =
      ∑' a : State N, if ∀ i, finiteOccupied a (z i) then pushBlock E N t (packed N) a else 0 := by
  rw [occupied_event_eq_preimage z hz, ← Measure.map_apply (measurable_restrict N)
    (Set.to_countable (finiteEvent z)).measurableSet, packedLaw_map_eq_finite ht hμ]
  rw [finitePackedMeasure_event E t ht N (finiteEvent z)]
  apply tsum_congr
  intro a
  by_cases h : ∀ i, finiteOccupied a (z i) <;> simp [finiteEvent, h]

end DetStructures.CorrelationReduction
