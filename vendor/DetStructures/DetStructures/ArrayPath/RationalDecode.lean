module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import DetStructures.Basic

/-! A deterministic decoder of rational traces of natural-valued increasing paths.
The decoder is defined on every trace, including traces outside the support of a law. -/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory
open scoped Topology

namespace DetStructures.ArrayPath

theorem exists_tail_value (f : ℚ → ℕ) (t : ℝ) :
    ∃ n, ∃ q : ℚ, t < (q : ℝ) ∧ f q = n := by
  obtain ⟨q, hq⟩ := exists_rat_gt t
  exact ⟨f q, q, hq, rfl⟩

/-- The least value appearing at a rational time strictly after `t`. -/
def rightDecode (f : ℚ → ℕ) (t : ℝ) : ℕ :=
  Nat.find (exists_tail_value f t)

theorem rightDecode_attained (f : ℚ → ℕ) (t : ℝ) :
    ∃ q : ℚ, t < (q : ℝ) ∧ f q = rightDecode f t :=
  Nat.find_spec (exists_tail_value f t)

theorem rightDecode_le (f : ℚ → ℕ) {t : ℝ} {q : ℚ} (hq : t < (q : ℝ)) :
    rightDecode f t ≤ f q :=
  Nat.find_min' (exists_tail_value f t) ⟨q, hq, rfl⟩

theorem monotone_rightDecode (f : ℚ → ℕ) : Monotone (rightDecode f) := by
  intro s t hst
  obtain ⟨q, hq, heq⟩ := rightDecode_attained f t
  rw [← heq]
  exact rightDecode_le f (hst.trans_lt hq)

theorem rightDecode_plateau (f : ℚ → ℕ) (t : ℝ) :
    ∃ q : ℚ, t < (q : ℝ) ∧ ∀ s : ℝ, t ≤ s → s < (q : ℝ) →
      rightDecode f s = rightDecode f t := by
  obtain ⟨q, hq, heq⟩ := rightDecode_attained f t
  refine ⟨q, hq, fun s hts hsq => le_antisymm ?_ (monotone_rightDecode f hts)⟩
  exact (rightDecode_le f hsq).trans heq.le

theorem rightDecode_isRightContinuous (f : ℚ → ℕ) : IsRightContinuous (rightDecode f) := by
  intro t
  obtain ⟨q, hq, hp⟩ := rightDecode_plateau f t
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Ioo_mem_nhdsGT hq] with s hs
  exact hp s hs.1.le hs.2

theorem rightDecode_isCadlag (f : ℚ → ℕ) : IsCadlag (rightDecode f) where
  isRightContinuous := rightDecode_isRightContinuous f
  tendsto_nhdsLT t := ⟨_, (monotone_rightDecode f).tendsto_nhdsLT t⟩

theorem measurable_rightDecode (t : ℝ) : Measurable (fun f : ℚ → ℕ => rightDecode f t) := by
  apply measurable_find
  intro n
  simp only [ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro q
  exact (MeasurableSet.const _).inter
    (measurableSet_eq_fun (measurable_pi_apply q) measurable_const)

theorem rightDecode_ratTrace {g : ℝ → ℕ} (hg : Monotone g)
    (hc : IsRightContinuous g) (t : ℝ) :
    rightDecode (fun q : ℚ => g (q : ℝ)) t = g t := by
  apply le_antisymm
  · have he : ∀ᶠ s in 𝓝[>] t, g s = g t := by
      have hh := hc t
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hh
      exact hh
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨q, htq, hqu⟩ := exists_rat_btwn htu
    exact (rightDecode_le _ htq).trans (hu ⟨htq, hqu⟩).le
  · obtain ⟨q, htq, hq⟩ := rightDecode_attained (fun q : ℚ => g (q : ℝ)) t
    exact (hg htq.le).trans hq.le

@[simp] theorem rightDecode_const (n : ℕ) (t : ℝ) :
    rightDecode (fun _ : ℚ => n) t = n :=
  rightDecode_ratTrace monotone_const IsRightContinuous.const t

/-- Coordinatewise rational decoding, with arbitrary index type. -/
def decodeCoordinates {ι : Type*} (v : ℚ → ι → ℕ) (t : ℝ) : ι → ℕ :=
  fun i => rightDecode (fun q => v q i) t

theorem isRightContinuous_pi {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {f : ℝ → ∀ i, Y i}
    (hf : ∀ i, IsRightContinuous (fun t => f t i)) : IsRightContinuous f := by
  intro t
  exact tendsto_pi_nhds.mpr (fun i => hf i t)

theorem isCadlag_pi {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {f : ℝ → ∀ i, Y i}
    (hf : ∀ i, IsCadlag (fun t => f t i)) : IsCadlag f where
  isRightContinuous := isRightContinuous_pi (fun i => (hf i).isRightContinuous)
  tendsto_nhdsLT t := by
    choose l hl using fun i => (hf i).tendsto_nhdsLT t
    exact ⟨l, tendsto_pi_nhds.mpr hl⟩

theorem rightDecode_of_monotone_plateau {f : ℚ → ℕ} (hf : Monotone f)
    (q : ℚ) (hplateau : ∃ r : ℚ, q < r ∧ f r = f q) :
    rightDecode f (q : ℝ) = f q := by
  obtain ⟨r, hqr, hr⟩ := hplateau
  apply le_antisymm
  · exact (rightDecode_le f (by exact_mod_cast hqr)).trans hr.le
  · obtain ⟨s, hqs, hs⟩ := rightDecode_attained f (q : ℝ)
    exact (hf (by exact_mod_cast hqs.le)).trans hs.le

theorem rightDecode_nonpos {f : ℚ → ℕ} (hf : Monotone f)
    (hzero : ∀ q : ℚ, q ≤ 0 → f q = f 0)
    (hplateau : ∃ r : ℚ, 0 < r ∧ f r = f 0)
    {t : ℝ} (ht : t ≤ 0) : rightDecode f t = f 0 := by
  apply le_antisymm
  · exact (monotone_rightDecode f ht).trans
      (by simpa only [Rat.cast_zero] using
        (rightDecode_of_monotone_plateau hf 0 hplateau).le)
  · obtain ⟨q, htq, hq⟩ := rightDecode_attained f t
    rw [← hq]
    by_cases hq0 : q ≤ 0
    · exact (hzero q hq0).ge
    · exact hf (le_of_not_ge hq0)

theorem decodeCoordinates_attained {ι : Type*} [Finite ι]
    {v : ℚ → ι → ℕ} (hv : Monotone v) (t : ℝ) :
    ∃ q : ℚ, t < (q : ℝ) ∧ v q = decodeCoordinates v t := by
  choose q hq hval using fun i => rightDecode_attained (fun r => v r i) t
  have he : ∀ᶠ s in 𝓝[>] t, ∀ i, s < (q i : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (hq i))
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨r, htr, hru⟩ := exists_rat_btwn htu
  refine ⟨r, htr, ?_⟩
  funext i
  apply le_antisymm
  · exact ((hv (by exact_mod_cast (hu ⟨htr, hru⟩ i).le)) i).trans (hval i).le
  · exact rightDecode_le _ htr

/-- Decoder for the finite square encoding of depth-`N` arrays. -/
def decodeFinite {N : ℕ} (v : ℚ → State N) (t : ℝ) : State N :=
  fun i j => rightDecode (fun q => v q i j) t

theorem measurable_decodeFinite {N : ℕ} (t : ℝ) :
    Measurable (fun v : ℚ → State N => decodeFinite v t) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_rightDecode t).comp
    (Measurable.of_eval fun q =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply q)))

theorem decodeFinite_isCadlag {N : ℕ} (v : ℚ → State N) :
    IsCadlag (decodeFinite v) :=
  isCadlag_pi (fun i => isCadlag_pi (fun j => rightDecode_isCadlag (fun q => v q i j)))

theorem decodeFinite_attained {N : ℕ} {v : ℚ → State N}
    (hv : Monotone v) (t : ℝ) :
    ∃ q : ℚ, t < (q : ℝ) ∧ v q = decodeFinite v t := by
  obtain ⟨q, hq, he⟩ := decodeCoordinates_attained
    (v := fun q (c : Fin N × Fin N) => v q c.1 c.2)
    (fun q r hqr c => hv hqr c.1 c.2) t
  refine ⟨q, hq, ?_⟩
  funext i j
  exact congrFun he (i, j)

theorem decodeFinite_admissible {N : ℕ} {v : ℚ → State N}
    (hv : Monotone v) (ha : ∀ q, Admissible (v q)) (t : ℝ) :
    Admissible (decodeFinite v t) := by
  obtain ⟨q, _, hq⟩ := decodeFinite_attained hv t
  exact hq ▸ ha q

theorem decodeFinite_ratTrace {N : ℕ} {g : ℝ → State N}
    (hg : Monotone g) (hc : IsRightContinuous g) (t : ℝ) :
    decodeFinite (fun q : ℚ => g (q : ℝ)) t = g t := by
  funext i j
  apply rightDecode_ratTrace (fun s t hst => hg hst i j)
  exact (hc.continuous_comp (continuous_apply i)).continuous_comp (continuous_apply j)

theorem monotone_decodeFinite {N : ℕ} (v : ℚ → State N) :
    Monotone (decodeFinite v) :=
  fun _ _ h i j => monotone_rightDecode (fun q => v q i j) h

theorem decodeFinite_of_monotone_plateau {N : ℕ} {v : ℚ → State N}
    (hv : Monotone v) (q : ℚ) (hp : ∃ r : ℚ, q < r ∧ v r = v q) :
    decodeFinite v (q : ℝ) = v q := by
  obtain ⟨r, hqr, hr⟩ := hp
  funext i j
  exact rightDecode_of_monotone_plateau (fun _ _ h => hv h i j) q
    ⟨r, hqr, congrFun (congrFun hr i) j⟩

theorem decodeFinite_nonpos {N : ℕ} {v : ℚ → State N}
    (hv : Monotone v) (hz : ∀ q : ℚ, q ≤ 0 → v q = v 0)
    (hp : ∃ r : ℚ, 0 < r ∧ v r = v 0) {t : ℝ} (ht : t ≤ 0) :
    decodeFinite v t = v 0 := by
  obtain ⟨r, hr, he⟩ := hp
  funext i j
  exact rightDecode_nonpos (fun _ _ h => hv h i j)
    (fun q hq => congrFun (congrFun (hz q hq) i) j)
    ⟨r, hr, congrFun (congrFun he i) j⟩ ht

theorem decodeFinite_project (M : ℕ) {N : ℕ} (v : ℚ → State N) (t : ℝ) :
    decodeFinite (fun q => project M (v q)) t = project M (decodeFinite v t) := by
  funext i j
  by_cases hi : i.val < N
  · by_cases hj : j.val < N
    · simp only [decodeFinite, project, entry, dite_eq_left hi, dite_eq_left hj]
    · simp only [decodeFinite, project, entry, dite_eq_left hi, dite_eq_right hj,
        rightDecode_const]
  · simp only [decodeFinite, project, entry, dite_eq_right hi, rightDecode_const]

end DetStructures.ArrayPath
