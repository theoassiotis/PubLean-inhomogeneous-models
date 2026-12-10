module

public import InhomogeneousModels.BesselPointProcessLimit
public import InhomogeneousModels.BesselEdgeTail
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Order statistics of the centered Boolean configurations. The
successor index m denotes the first m+1 largest particles. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped Topology NNReal BigOperators
open Set MeasureTheory

namespace InhomogeneousModels
namespace BesselPointProcess

open BesselKernelLimit

abbrev TopVector (m : ℕ) := Fin (m + 1) → ℤ

/-- The vector lists the first m+1 occupied sites in decreasing order. -/
def IsTopVector {m : ℕ} (η : Config) (xs : TopVector m) : Prop :=
  StrictAnti xs ∧ (∀ i, η (xs i) = true) ∧
    ∀ y, xs (Fin.last m) ≤ y → η y = true → y ∈ Set.range xs

theorem isTopVector_unique {m : ℕ} {η : Config} {xs ys : TopVector m}
    (hx : IsTopVector η xs) (hy : IsTopVector η ys) : xs = ys := by
  have hsubset {u v : TopVector m} (hu : IsTopVector η u) (hv : IsTopVector η v)
      (h : u (Fin.last m) ≤ v (Fin.last m)) :
      Finset.univ.image v ⊆ Finset.univ.image u := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj⟩ := hu.2.2 (v i) (h.trans (hv.1.antitone (Fin.le_last i))) (hv.2.1 i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hcard (v : TopVector m) (hv : IsTopVector η v) :
      (Finset.univ.image v).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hv.1.injective]
    simp
  have himage : Finset.univ.image xs = Finset.univ.image ys := by
    rcases le_total (xs (Fin.last m)) (ys (Fin.last m)) with h | h
    · symm
      apply Finset.eq_of_subset_of_card_le (hsubset hx hy h)
      simp only [hcard _ hx, hcard _ hy, le_refl]
    · apply Finset.eq_of_subset_of_card_le (hsubset hy hx h)
      simp only [hcard _ hx, hcard _ hy, le_refl]
  have hrange : Set.range (fun i => -xs i) = Set.range (fun i => -ys i) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : xs i ∈ Finset.univ.image ys := himage ▸ Finset.mem_image_of_mem xs (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, congrArg Neg.neg hj⟩
    · rintro ⟨i, rfl⟩
      have hmem : ys i ∈ Finset.univ.image xs :=
        himage.symm ▸ Finset.mem_image_of_mem ys (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, congrArg Neg.neg hj⟩
  have hn : (fun i => -xs i) = (fun i => -ys i) :=
    StrictMono.eq_of_range_eq (fun i j hij => neg_lt_neg (hx.1 hij))
      (fun i j hij => neg_lt_neg (hy.1 hij)) hrange
  funext i
  exact neg_injective (congrFun hn i)

/-- Reading a top vector when it exists, with an arbitrary value off its
domain. Both the genuine limit and the relevant finite rows lie in its
domain with full probability. -/
def rankedConfig (m : ℕ) (η : Config) : TopVector m :=
  if h : ∃ xs, IsTopVector η xs then Classical.choose h else fun _ => 0

theorem rankedConfig_eq_of_spec {m : ℕ} {η : Config} {xs : TopVector m}
    (h : IsTopVector η xs) : rankedConfig m η = xs := by
  unfold rankedConfig
  rw [dite_eq_left (Exists.intro xs h)]
  exact isTopVector_unique (Classical.choose_spec (Exists.intro xs h)) h

private theorem topVector_event_measurable {m : ℕ} (xs : TopVector m) :
    MeasurableSet {η : Config | IsTopVector η xs} := by
  by_cases hx : StrictAnti xs
  · have he : {η : Config | IsTopVector η xs} =
        (⋂ i : Fin (m + 1), {η : Config | η (xs i) = true}) ∩
          ⋂ y : ℤ, {η : Config | xs (Fin.last m) ≤ y → η y = true → y ∈ Set.range xs} := by
      ext η
      simp [IsTopVector, hx]
    rw [he]
    refine (MeasurableSet.iInter (fun i => (occupied_isClopen (xs i)).isClosed.measurableSet)).inter
      (MeasurableSet.iInter fun y => ?_)
    by_cases hy : xs (Fin.last m) ≤ y
    · by_cases hr : y ∈ Set.range xs
      · simp [hy, hr]
      · have he : {η : Config | xs (Fin.last m) ≤ y → η y = true → y ∈ Set.range xs} =
            {η : Config | η y = false} := by
          ext η
          cases h : η y <;> simp [hy, hr, h]
        rw [he]
        exact (vacant_isClopen y).isClosed.measurableSet
    · simp [hy]
  · have he : {η : Config | IsTopVector η xs} = ∅ := by
      ext η
      simp [IsTopVector, hx]
    rw [he]
    exact MeasurableSet.empty

theorem rankedConfig_measurable (m : ℕ) : Measurable (rankedConfig m) := by
  apply measurable_to_countable' (f := rankedConfig m)
  intro xs
  let D : Set Config := {η | ∃ ys : TopVector m, IsTopVector η ys}
  have hdom : MeasurableSet D := by
    have he : D = ⋃ ys : TopVector m, {η : Config | IsTopVector η ys} := by
      ext η
      simp [D]
    rw [he]
    exact MeasurableSet.iUnion topVector_event_measurable
  by_cases hx : (fun _ : Fin (m + 1) => (0 : ℤ)) = xs
  · have he : rankedConfig m ⁻¹' {xs} = {η : Config | IsTopVector η xs} ∪ Dᶜ := by
      ext η
      change (rankedConfig m η = xs) ↔ IsTopVector η xs ∨ ¬ (∃ ys, IsTopVector η ys)
      by_cases h : ∃ ys : TopVector m, IsTopVector η ys
      · obtain ⟨ys, hy⟩ := h
        rw [rankedConfig_eq_of_spec hy]
        have hn : ¬ (¬ ∃ zs : TopVector m, IsTopVector η zs) := not_not_intro ⟨ys, hy⟩
        rw [or_iff_left hn]
        exact ⟨fun he => he ▸ hy, fun hx' => isTopVector_unique hy hx'⟩
      · have hn : ¬ IsTopVector η xs := fun hh => h ⟨xs, hh⟩
        simp [rankedConfig, h, hx, hn]
    rw [he]
    exact (topVector_event_measurable xs).union hdom.compl
  · have he : rankedConfig m ⁻¹' {xs} = {η : Config | IsTopVector η xs} := by
      ext η
      change (rankedConfig m η = xs) ↔ IsTopVector η xs
      by_cases h : ∃ ys : TopVector m, IsTopVector η ys
      · obtain ⟨ys, hy⟩ := h
        rw [rankedConfig_eq_of_spec hy]
        exact ⟨fun he => he ▸ hy, fun hx' => isTopVector_unique hy hx'⟩
      · have hn : ¬ IsTopVector η xs := fun hh => h ⟨xs, hh⟩
        simp [rankedConfig, h, hx, hn]
    rw [he]
    exact topVector_event_measurable xs

/-- A finite configuration with sufficiently many occupied sites has a
top vector, given by the corresponding decreasing end of its sorted set. -/
theorem exists_topVector_of_finite {m : ℕ} {η : Config} (S : Finset ℤ)
    (hS : ∀ x, η x = true ↔ x ∈ S) (hcard : m + 1 ≤ S.card) :
    ∃ xs : TopVector m, IsTopVector η xs := by
  let e := S.orderEmbOfFin rfl
  let idx (i : Fin (m + 1)) : Fin S.card :=
    ⟨S.card - 1 - i.val, by have := i.isLt; omega⟩
  let xs (i : Fin (m + 1)) := e (idx i)
  refine ⟨xs, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.strictMono
    change S.card - 1 - j.val < S.card - 1 - i.val
    have := i.isLt
    have := j.isLt
    exact Nat.sub_lt_sub_left (by omega) (Fin.lt_def.mp hij)
  · intro i
    exact (hS _).mpr (Finset.orderEmbOfFin_mem S rfl _)
  · intro y hy hyocc
    have hym := (hS y).mp hyocc
    obtain ⟨j, hj⟩ : y ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact hym
    have hle : (idx (Fin.last m)).val ≤ j.val := by
      apply Fin.le_def.mp
      apply e.le_iff_le.mp
      rwa [hj]
    have hjb : S.card - 1 - j.val < m + 1 := by
      change S.card - 1 - m ≤ j.val at hle
      omega
    let i : Fin (m + 1) := ⟨S.card - 1 - j.val, hjb⟩
    have hi : idx i = j := by
      apply Fin.ext
      change S.card - 1 - (S.card - 1 - j.val) = j.val
      have := j.isLt
      omega
    exact ⟨i, by simpa only [xs, hi] using hj⟩

/-- The actual top m+1 particles, with a value at the finitely many
depths where a row is too short. -/
def actualTop (ζ : ℝ) (hζ : 0 ≤ ζ) (m n : ℕ) (ω : Path) : TopVector m :=
  fun i => if h : m ≤ n then
    ((ω (shortTime ζ hζ (n + 1))).data n ⟨n - i.val, by omega⟩ : ℤ) - (n + 1)
    else 0

theorem actualTop_measurable (ζ : ℝ) (hζ : 0 ≤ ζ) (m n : ℕ) :
    Measurable (actualTop ζ hζ m n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : m ≤ n
  · have heval : Measurable (fun ω : Path => ω (shortTime ζ hζ (n + 1))) := measurable_pi_apply _
    have hm := (measurable_arrayData n ⟨n - i.val, by omega⟩).comp heval
    simpa only [actualTop, dite_eq_left h, Function.comp_def] using
      (measurable_of_countable (fun x : ℕ => (x : ℤ) - (n + 1))).comp hm
  · simpa only [actualTop, dite_eq_right h] using (measurable_const : Measurable (fun _ : Path => (0 : ℤ)))

theorem actualTop_spec (ζ : ℝ) (hζ : 0 ≤ ζ) {m n : ℕ} (hmn : m ≤ n) (ω : Path) :
    IsTopVector (occupation ζ hζ n ω) (actualTop ζ hζ m n ω) := by
  let v := topRow ((ω (shortTime ζ hζ (n + 1))).truncate (n + 1))
  have hx (i : Fin (m + 1)) :
      actualTop ζ hζ m n ω i = (v.val ⟨n - i.val, by omega⟩ : ℤ) - (n + 1) := by
    simp only [actualTop, dite_eq_left hmn]
    rfl
  have hocc (s : ℤ) : occupation ζ hζ n ω s = true ↔
      ∃ j : Fin (n + 1), (v.val j : ℤ) - (n + 1) = s := by
    simp only [occupation, decide_eq_true_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hx i, hx j]
    have hlo : n - j.val < n - i.val := by have := j.isLt; have := Fin.lt_def.mp hij; omega
    have hraw : v.val ⟨n - j.val, by omega⟩ < v.val ⟨n - i.val, by omega⟩ := by
      apply v.property
      exact Fin.lt_def.mpr hlo
    omega
  · intro i
    exact (hocc _).mpr ⟨⟨n - i.val, by omega⟩, (hx i).symm⟩
  · intro s hs hsocc
    obtain ⟨j, hj⟩ := (hocc _).mp hsocc
    rw [hx (Fin.last m)] at hs
    have hjm : n - m ≤ j.val := by
      by_contra hn
      let j₀ : Fin (n + 1) := ⟨n - m, by omega⟩
      have hj₀ : j < j₀ := Fin.lt_def.mpr (Nat.lt_of_not_ge hn)
      have hv := v.property hj₀
      change (v.val j₀ : ℤ) - (n + 1) ≤ s at hs
      omega
    have hib : n - j.val < m + 1 := by have := j.isLt; omega
    refine ⟨⟨n - j.val, hib⟩, ?_⟩
    rw [hx]
    have he : (⟨n - (n - j.val), by omega⟩ : Fin (n + 1)) = j := by
      apply Fin.ext
      change n - (n - j.val) = j.val
      have := j.isLt
      omega
    simpa only [he] using hj

theorem actualTop_lower (ζ : ℝ) (hζ : 0 ≤ ζ) {m n : ℕ} (hmn : m ≤ n) (ω : Path) :
    -((m + 1 : ℕ) : ℤ) ≤ actualTop ζ hζ m n ω (Fin.last m) := by
  let v := topRow ((ω (shortTime ζ hζ (n + 1))).truncate (n + 1))
  have he : actualTop ζ hζ m n ω (Fin.last m) =
      (v.val ⟨n - m, by omega⟩ : ℤ) - (n + 1) := by
    simp only [actualTop, dite_eq_left hmn]
    rfl
  rw [he]
  have hh := mth_largest_centered_ge v (Nat.succ_pos m) (Nat.succ_le_succ hmn)
  have hi : (⟨(n + 1) - (m + 1), by omega⟩ : Fin (n + 1)) = ⟨n - m, by omega⟩ := by
    apply Fin.ext
    change (n + 1) - (m + 1) = n - m
    omega
  rw [hi] at hh
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hh

end BesselPointProcess
end InhomogeneousModels
