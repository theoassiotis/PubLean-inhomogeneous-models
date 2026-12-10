module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

                                                                             
                                                                          
                                                                             
                                                                            
                                                                              
                       
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory
open scoped Topology
namespace KM.DiscreteCadlag

/-- A rational trace is locally constantly n immediately to the right of t. -/
def RightValue (f : ℚ → ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∃ r : ℚ, t < (r : ℝ) ∧ ∀ q : ℚ, t < (q : ℝ) → q < r → f q = n

/-- A rational trace is locally constantly n immediately to the left of t. -/
def LeftValue (f : ℚ → ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∃ l : ℚ, (l : ℝ) < t ∧ ∀ q : ℚ, l < q → (q : ℝ) < t → f q = n

/-- Explicit regularity criterion, with separate right and left local values.
This condition is a deterministic trace property, not an assumed process law. -/
def GoodTrace (f : ℚ → ℕ) : Prop :=
  (∀ t : ℝ, ∃ n, RightValue f t n) ∧ ∀ t : ℝ, ∃ n, LeftValue f t n

def rightDecode (f : ℚ → ℕ) (t : ℝ) : ℕ :=
  if h : ∃ n, RightValue f t n then Nat.find h else 0

theorem rightValue_unique {f : ℚ → ℕ} {t : ℝ} {n m : ℕ}
    (hn : RightValue f t n) (hm : RightValue f t m) : n = m := by
  obtain ⟨r, htr, hr⟩ := hn
  obtain ⟨s, hts, hs⟩ := hm
  obtain ⟨q, htq, hq⟩ := exists_rat_btwn (lt_min htr hts)
  exact (hr q htq (by exact_mod_cast (lt_min_iff.mp hq).1)).symm.trans
    (hs q htq (by exact_mod_cast (lt_min_iff.mp hq).2))

theorem rightDecode_eq_of_rightValue {f : ℚ → ℕ} {t : ℝ} {n : ℕ}
    (hn : RightValue f t n) : rightDecode f t = n := by
  have hex : ∃ m, RightValue f t m := ⟨n, hn⟩
  rw [rightDecode, dite_eq_left hex]
  exact rightValue_unique (Nat.find_spec hex) hn

/-- Each local-value test uses only countably many rational coordinate tests. -/
theorem measurableSet_rightValue (t : ℝ) (n : ℕ) :
    MeasurableSet {f : ℚ → ℕ | RightValue f t n} := by
  simp only [RightValue, ofPred_exists, ofPred_and, ofPred_forall]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.inter (MeasurableSet.const _)
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_eq_fun (measurable_pi_apply q) measurable_const

/-- The fallback also has a concrete measurable body on irregular traces. -/
theorem measurable_rightDecode (t : ℝ) :
    Measurable (fun f : ℚ → ℕ => rightDecode f t) := by
  have hm : MeasurableSet {f : ℚ → ℕ | ∃ n, RightValue f t n} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion (measurableSet_rightValue t)
  have hf : Measurable (fun f : {f : ℚ → ℕ | ∃ n, RightValue f t n} =>
      Nat.find f.property) := by
    apply measurable_find (fun f => f.property)
    intro n
    exact (measurableSet_rightValue t n).preimage measurable_subtype_coe
  exact hf.dite measurable_const hm

/-- Right continuity alone suffices to recover the original value. -/
theorem rightValue_ratTrace {g : ℝ → ℕ} (hg : IsRightContinuous g) (t : ℝ) :
    RightValue (fun q : ℚ => g (q : ℝ)) t (g t) := by
  have he : ∀ᶠ s in 𝓝[>] t, g s = g t := by
    have hh := hg t
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hh
    exact hh
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨r, htr, hru⟩ := exists_rat_btwn htu
  refine ⟨r, htr, fun q htq hqr => hu ⟨htq, ?_⟩⟩
  exact (by exact_mod_cast hqr : (q : ℝ) < r).trans hru

/-- No monotonicity, order on values, or pure-birth hypothesis is used. -/
theorem rightDecode_ratTrace {g : ℝ → ℕ} (hg : IsRightContinuous g) (t : ℝ) :
    rightDecode (fun q : ℚ => g (q : ℝ)) t = g t :=
  rightDecode_eq_of_rightValue (rightValue_ratTrace hg t)

theorem rightDecode_cadlag_ratTrace {g : ℝ → ℕ} (hg : IsCadlag g) (t : ℝ) :
    rightDecode (fun q : ℚ => g (q : ℝ)) t = g t :=
  rightDecode_ratTrace hg.isRightContinuous t

theorem rightValue_plateau {f : ℚ → ℕ} {t : ℝ} {n : ℕ}
    (hn : RightValue f t n) :
    ∃ r : ℚ, t < (r : ℝ) ∧ ∀ s : ℝ, t ≤ s → s < (r : ℝ) →
      rightDecode f s = n := by
  obtain ⟨r, htr, hr⟩ := hn
  refine ⟨r, htr, fun s hts hsr => rightDecode_eq_of_rightValue ?_⟩
  exact ⟨r, hsr, fun q hsq hqr => hr q (hts.trans_lt hsq) hqr⟩

theorem leftValue_plateau {f : ℚ → ℕ} {t : ℝ} {n : ℕ}
    (hn : LeftValue f t n) :
    ∃ l : ℚ, (l : ℝ) < t ∧ ∀ s : ℝ, (l : ℝ) < s → s < t →
      rightDecode f s = n := by
  obtain ⟨l, hlt, hl⟩ := hn
  refine ⟨l, hlt, fun s hls hst => rightDecode_eq_of_rightValue ?_⟩
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
  refine ⟨r, hsr, fun q hsq hqr => hl q ?_ ?_⟩
  · exact_mod_cast hls.trans hsq
  · exact (by exact_mod_cast hqr : (q : ℝ) < r).trans hrt

/-- Right-local existence gives a right-continuous extension even for traces
with decreases. Left limits require the separately stated left-local condition. -/
theorem rightDecode_isRightContinuous {f : ℚ → ℕ}
    (hf : ∀ t : ℝ, ∃ n, RightValue f t n) : IsRightContinuous (rightDecode f) := by
  intro t
  obtain ⟨n, hn⟩ := hf t
  obtain ⟨r, htr, hr⟩ := rightValue_plateau hn
  change Tendsto (rightDecode f) (𝓝[>] t) (𝓝 (rightDecode f t))
  rw [rightDecode_eq_of_rightValue hn]
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Ioo_mem_nhdsGT htr] with s hs
  exact hr s hs.1.le hs.2

/-- The regular trace criterion suffices for a genuine discrete càdlàg
extension. It imposes no monotonicity on the natural-valued path. -/
theorem rightDecode_isCadlag {f : ℚ → ℕ} (hf : GoodTrace f) :
    IsCadlag (rightDecode f) where
  isRightContinuous := rightDecode_isRightContinuous hf.1
  tendsto_nhdsLT t := by
    obtain ⟨n, hn⟩ := hf.2 t
    obtain ⟨l, hlt, hl⟩ := leftValue_plateau hn
    refine ⟨n, ?_⟩
    apply Filter.EventuallyEq.tendsto
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    exact hl s hs.1 hs.2

theorem leftValue_ratTrace {g : ℝ → ℕ} (hg : IsCadlag g) (t : ℝ) :
    ∃ n, LeftValue (fun q : ℚ => g (q : ℝ)) t n := by
  obtain ⟨n, hn⟩ := hg.tendsto_nhdsLT t
  rw [nhds_discrete, tendsto_pure] at hn
  obtain ⟨l, hlt, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨r, hlr, hrt⟩ := exists_rat_btwn hlt
  refine ⟨n, r, hrt, fun q hrq hqt => hl ⟨?_, hqt⟩⟩
  exact hlr.trans (by exact_mod_cast hrq)

theorem cadlag_ratTrace_good {g : ℝ → ℕ} (hg : IsCadlag g) :
    GoodTrace (fun q : ℚ => g (q : ℝ)) :=
  ⟨fun t => ⟨g t, rightValue_ratTrace hg.isRightContinuous t⟩,
    leftValue_ratTrace hg⟩

/-- A càdlàg path is uniquely determined by its rational coordinates. -/
theorem cadlag_ext_rat {f g : ℝ → ℕ} (hf : IsCadlag f) (hg : IsCadlag g)
    (h : ∀ q : ℚ, f (q : ℝ) = g (q : ℝ)) : f = g := by
  funext t
  rw [← rightDecode_cadlag_ratTrace hf t, ← rightDecode_cadlag_ratTrace hg t]
  congr 1
  funext q
  exact h q

/-- Coordinatewise local decoding for eventual infinite arrays. -/
def decodeCoordinates {ι : Type*} (v : ℚ → ι → ℕ) (t : ℝ) : ι → ℕ :=
  fun i => rightDecode (fun q => v q i) t

theorem measurable_decodeCoordinates {ι : Type*} (t : ℝ) :
    Measurable (fun v : ℚ → ι → ℕ => decodeCoordinates v t) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_rightDecode t).comp
    (Measurable.of_eval fun q => (measurable_pi_apply i).comp (measurable_pi_apply q))

theorem decodeCoordinates_isCadlag {ι : Type*} {v : ℚ → ι → ℕ}
    (hv : ∀ i, GoodTrace (fun q => v q i)) : IsCadlag (decodeCoordinates v) where
  isRightContinuous t := tendsto_pi_nhds.mpr
    (fun i => (rightDecode_isCadlag (hv i)).isRightContinuous t)
  tendsto_nhdsLT t := by
    choose l hl using fun i => (rightDecode_isCadlag (hv i)).tendsto_nhdsLT t
    exact ⟨l, tendsto_pi_nhds.mpr hl⟩

theorem decodeCoordinates_ratTrace {ι : Type*} {g : ℝ → ι → ℕ}
    (hg : ∀ i, IsRightContinuous (fun t => g t i)) (t : ℝ) :
    decodeCoordinates (fun q : ℚ => g (q : ℝ)) t = g t := by
  funext i
  exact rightDecode_ratTrace (hg i) t

/-- Every finite collection of decoded coordinates is simultaneously attained
on one sufficiently nearby rational trace. No monotonicity is required. -/
theorem decodeCoordinates_attained {ι : Type*} [Finite ι] {v : ℚ → ι → ℕ}
    (hv : ∀ i, ∀ t : ℝ, ∃ n, RightValue (fun q => v q i) t n) (t : ℝ) :
    ∃ q : ℚ, t < (q : ℝ) ∧ v q = decodeCoordinates v t := by
  choose n hn using fun i => hv i t
  choose r htr hr using hn
  have he : ∀ᶠ s in 𝓝[>] t, ∀ i, s < (r i : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (htr i))
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨q, htq, hqu⟩ := exists_rat_btwn htu
  refine ⟨q, htq, ?_⟩
  funext i
  change v q i = rightDecode (fun s => v s i) t
  rw [rightDecode_eq_of_rightValue (show RightValue (fun s => v s i) t (n i) from
    ⟨r i, htr i, hr i⟩)]
  exact hr i q htq (by exact_mod_cast hu ⟨htq, hqu⟩ i)

/-- Finite-coordinate constraints such as interlacing survive local decoding. -/
theorem decodeCoordinates_property {ι : Type*} [Finite ι] {v : ℚ → ι → ℕ}
    (hv : ∀ i, ∀ t : ℝ, ∃ n, RightValue (fun q => v q i) t n)
    {P : (ι → ℕ) → Prop} (hP : ∀ q, P (v q)) (t : ℝ) :
    P (decodeCoordinates v t) := by
  obtain ⟨q, _, hq⟩ := decodeCoordinates_attained hv t
  exact hq ▸ hP q

#print axioms measurable_rightDecode
#print axioms rightDecode_cadlag_ratTrace
#print axioms rightDecode_isCadlag
#print axioms cadlag_ratTrace_good
#print axioms cadlag_ext_rat
#print axioms measurable_decodeCoordinates
#print axioms decodeCoordinates_isCadlag
#print axioms decodeCoordinates_attained
end KM.DiscreteCadlag
