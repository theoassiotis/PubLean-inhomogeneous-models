module

public import KM.Graphical.BlockRawFiniteLaw
public import Mathlib.Data.List.OfFn

/-! Ordered finite-time atoms of the concrete raw projective family.
Sorting a finite set of observation times agrees with the given strictly
increasing tuple, including its first time from the physical origin. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawFiniteLaw

open BlockRawHistory
variable {α : Type*}

private theorem decode_ofFn (x : α) {m : ℕ} (t : Fin m → ℝ≥0)
    (ht : Function.Injective t) (z : Fin m → α) (i : Fin m) :
    decode x (List.ofFn t) (List.ofFn z) (t i) = z i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ, decode]
    · simp only [List.ofFn_succ, decode]
      rw [ite_eq_right (Ne.intro fun h => Fin.succ_ne_zero _ (ht h))]
      exact ih (fun k => t k.succ) (ht.comp (Fin.succ_injective _)) (fun k => z k.succ) j

/-- Reading the ordered tuple of all coordinates of the finite-time law
recovers the original Markov history in their physical order. -/
theorem finitePMF_map_ofFn [DecidableEq ℝ≥0] (P : ℝ≥0 → α → PMF α) (x : α) {m : ℕ}
    (t : Fin m → ℝ≥0) (ht : StrictMono t) :
    (finitePMF P x (Finset.univ.image t)).map
      (fun z => List.ofFn fun i => z ⟨t i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩) =
      historyPMF P x (durations 0 (List.ofFn t)) := by
  classical
  have hs : (Finset.univ.image t).sort (· ≤ ·) = List.ofFn t := by
    have he : (List.ofFn t).toFinset = Finset.univ.image t := by
      apply Finset.ext
      intro u
      simp [List.mem_ofFn]
    rw [← he]
    refine (List.toFinset_sort (· ≤ ·) ht.sortedLT_ofFn.nodup).2 ?_
    rw [List.pairwise_ofFn]
    exact fun i j hij => ht.monotone hij.le
  simp only [finitePMF, hs, PMF.map_comp]
  refine (pmf_map_congr _ _ id ?_).trans (PMF.map_id _)
  intro a ha
  have hlen : a.length = m := by
    simpa only [durations_length, List.length_ofFn] using historyPMF_support_length P x _ a ha
  obtain ⟨a', rfl⟩ : ∃ a' : Fin m → α, List.ofFn a' = a := by
    subst m
    exact ⟨a.get, List.ofFn_get a⟩
  change List.ofFn (fun i => decode x (List.ofFn t) (List.ofFn a') (t i)) = List.ofFn a'
  congr 1
  funext i
  exact decode_ofFn x t ht.injective a' i

/-- The complete point mass at a prescribed, chronologically ordered
observation tuple is the actual product of transition probabilities. -/
theorem finitePMF_atom_ofFn [DecidableEq ℝ≥0] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ℝ≥0 → α → PMF α) (x : α) {m : ℕ}
    (t : Fin m → ℝ≥0) (ht : StrictMono t) (z : Fin m → α) :
    (finitePMF P x (Finset.univ.image t)).toMeasure
      {ω | ∀ i, ω ⟨t i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩ = z i} =
      historyPMF P x (durations 0 (List.ofFn t)) (List.ofFn z) := by
  let : MeasurableSpace (List α) := ⊤
  let : MeasurableSingletonClass (List α) := ⟨fun _ => trivial⟩
  let f (ω : (Finset.univ.image t) → α) : List α :=
    List.ofFn fun i => ω ⟨t i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hf : Measurable f := measurable_of_countable f
  have he : {ω | ∀ i, ω ⟨t i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩ = z i} =
      f ⁻¹' {List.ofFn z} := by
    ext ω
    simp [f, funext_iff]
  rw [he, ← Measure.map_apply hf (measurableSet_singleton _), PMF.toMeasure_map _ _ hf]
  change ((finitePMF P x (Finset.univ.image t)).map f).toMeasure {List.ofFn z} = _
  rw [show (finitePMF P x (Finset.univ.image t)).map f = _ from finitePMF_map_ofFn P x t ht]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- Literal first interval and subsequent adjacent increments of a finite
ordered history. -/
theorem historyPMF_atom_prod (P : ℝ≥0 → α → PMF α) (x : α) (s : ℝ≥0)
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α) :
    historyPMF P x (durations s (List.ofFn t)) (List.ofFn z) =
      P (t 0 - s) x (z 0) *
        ∏ i : Fin m, P (t i.succ - t i.castSucc) (z i.castSucc) (z i.succ) := by
  induction m generalizing x s with
  | zero => simp [List.ofFn_succ, durations]
  | succ m ih =>
    rw [List.ofFn_succ (f := t), List.ofFn_succ (f := z), durations, historyPMF_cons_mass, ih,
      Fin.prod_univ_succ]
    rfl

theorem finitePMF_singleton_ofFn [DecidableEq ℝ≥0] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ℝ≥0 → α → PMF α) (x : α) {m : ℕ}
    (I : Finset ℝ≥0) (t : Fin m → ℝ≥0) (ht : StrictMono t)
    (hI : Finset.univ.image t = I) (z : I → α) :
    (finitePMF P x I).toMeasure {z} = historyPMF P x (durations 0 (List.ofFn t))
      (List.ofFn fun i => z ⟨t i, hI ▸ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)⟩) := by
  subst I
  rw [← finitePMF_atom_ofFn P x t ht]
  congr 1
  ext ω
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl _
    rfl
  · intro h
    funext y
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 y.property
    exact (congrArg ω (Subtype.ext hi)).symm.trans ((h i).trans (congrArg z (Subtype.ext hi)))

theorem finitePMF_atom_ofFn_of_image [DecidableEq ℝ≥0] [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ℝ≥0 → α → PMF α) (x : α) {m : ℕ}
    (t : Fin m → ℝ≥0) (ht : StrictMono t) (z : Fin m → α) (I : Finset ℝ≥0)
    (hI : Finset.univ.image t = I) :
    (finitePMF P x I).toMeasure {ω | ∀ i, ω ⟨t i, hI ▸
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)⟩ = z i} =
      historyPMF P x (durations 0 (List.ofFn t)) (List.ofFn z) := by
  subst I
  exact finitePMF_atom_ofFn P x t ht z

end KM.Graphical.BlockRawFiniteLaw
