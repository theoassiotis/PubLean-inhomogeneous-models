module

public import InhomogeneousModels.BridgeScalarRankBounds
public import InhomogeneousModels.FiniteConfigurationLimit
public import Mathlib.Data.Finset.Sort

/-! The bottom ranks of the scalar bridge are read inside fixed finite
windows. The window is independent of the total number of particles. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open FiniteConfiguration BlockToeplitzBridge

abbrev Sites (m : ℕ) := Fin (m+1) × ℕ
abbrev Occupation (m : ℕ) := Config (Sites m)

/-- The literal occupied sites of the free bridge rows, with Lean time
r corresponding to source time r+1. -/
def occupation {n m : ℕ} (h : History n m) : Occupation m :=
  fun q => decide (∃ i : Fin n, (h q.1).val i = q.2)

theorem measurable_occupation {n m : ℕ} : Measurable (@occupation n m) :=
  measurable_of_countable _

/-- The occupied sites strictly below the given bound in one time row. -/
def occupiedBelow {m : ℕ} (η : Occupation m) (r : Fin (m+1)) (bound : ℕ) : Finset ℕ :=
  (Finset.range bound).filter (fun x => η (r,x) = true)

/-- The zero-based order-statistic condition on the whole configuration. -/
def IsRank {m : ℕ} (η : Occupation m) (r : Fin (m+1)) (i x : ℕ) : Prop :=
  η (r,x) = true ∧ (occupiedBelow η r x).card = i

private theorem card_below_orderEmb {S : Finset ℕ} (i : Fin S.card) :
    (S.filter (fun x => x < S.orderEmbOfFin rfl i)).card = i.val := by
  let f := S.orderEmbOfFin rfl
  have he : S.filter (fun x => x < f i) = (Finset.Iio i).image f := by
    ext z
    rw [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hz,hlt⟩
      have hmem : z ∈ Set.range f := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j,rfl⟩ := hmem
      exact ⟨j,Finset.mem_Iio.mpr (f.lt_iff_lt.mp hlt),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _,f.strictMono (Finset.mem_Iio.mp hj)⟩
  rw [he,Finset.card_image_of_injective _ f.injective,Fin.card_Iio]

/-- The site of rank `i` in a finite set, with a packed default. -/
def rankIn (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else i

/-- The i-th site of the finite occupied window, with a value only used
on the supported laws once the window contains that rank. -/
def readRank {m : ℕ} (M : ℕ) (r : Fin (m+1)) (i : ℕ) (η : Occupation m) : ℕ :=
  rankIn (occupiedBelow η r (M+i+1)) i

/-- When the finite window contains the requested rank, it specifies the
corresponding order statistic on the entire row. -/
theorem isRank_readRank {m : ℕ} (M : ℕ) (r : Fin (m+1)) (i : ℕ) (η : Occupation m)
    (h : i < (occupiedBelow η r (M+i+1)).card) : IsRank η r i (readRank M r i η) := by
  let S := occupiedBelow η r (M+i+1)
  let q : Fin S.card := ⟨i,h⟩
  let x := S.orderEmbOfFin rfl q
  have hx : x ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hx' := Finset.mem_filter.mp hx
  have hbound := Finset.mem_range.mp hx'.1
  rw [readRank,rankIn,dite_eq_left h]
  change η (r,x)=true ∧ (occupiedBelow η r x).card=i
  refine ⟨hx'.2,?_⟩
  have he : occupiedBelow η r x = S.filter (fun y => y<x) := by
    ext y
    simp only [S,occupiedBelow,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hy => ⟨⟨hy.1.trans hbound,hy.2⟩,hy.1⟩,fun hy => ⟨hy.2,hy.1.2⟩⟩
  exact congrArg Finset.card he |>.trans (card_below_orderEmb q)

private theorem strict_rank_unique {m : ℕ} {η : Occupation m} {r : Fin (m+1)}
    {i x y : ℕ} (hx : IsRank η r i x) (hy : IsRank η r i y) : x=y := by
  have hlt {u v : ℕ} (h : u<v) (hu : η (r,u)=true) :
      (occupiedBelow η r u).card < (occupiedBelow η r v).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      simpa only [occupiedBelow,Finset.mem_filter,Finset.mem_range] using
        (show z<v ∧ η (r,z)=true from by
          have hz' : z<u ∧ η (r,z)=true := by
            simpa only [occupiedBelow,Finset.mem_filter,Finset.mem_range] using hz
          exact ⟨hz'.1.trans h,hz'.2⟩)
    · intro he
      have hu' : u ∈ occupiedBelow η r v := by simp [occupiedBelow,h,hu]
      rw [← he] at hu'
      simp [occupiedBelow] at hu'
  rcases lt_trichotomy x y with h | h | h
  · have hh := hlt h hx.1
    rw [hx.2,hy.2] at hh
    exact (lt_irrefl i hh).elim
  · exact h
  · have hh := hlt h hy.1
    rw [hx.2,hy.2] at hh
    exact (lt_irrefl i hh).elim

/-- A finite strict row has exactly i particles below the coordinate i. -/
theorem isRank_occupation {n m : ℕ} (h : History n m) (r : Fin (m+1)) (i : Fin n) :
    IsRank (occupation h) r i.val ((h r).val i) := by
  let F := (h r).val
  refine ⟨by exact decide_eq_true ⟨i,rfl⟩,?_⟩
  have he : occupiedBelow (occupation h) r (F i) = (Finset.Iio i).image F := by
    ext x
    simp only [occupiedBelow,Finset.mem_filter,Finset.mem_range,occupation,decide_eq_true_eq,
      Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨hx,j,rfl⟩
      exact ⟨j,(h r).property.lt_iff_lt.mp hx,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(h r).property hj,j,rfl⟩
  rw [he,Finset.card_image_of_injective _ (h r).property.injective,Fin.card_Iio]

/-- A supported finite-bridge rank fits into its prescribed observation window. -/
theorem rankWindow_occupation {n m : ℕ} (M : ℕ) (h : History n m) (r : Fin (m+1))
    (i : Fin n) (hbound : (h r).val i ≤ M+i.val) :
    i.val < (occupiedBelow (occupation h) r (M+i.val+1)).card := by
  have hs := isRank_occupation h r i
  have he : insert ((h r).val i) (occupiedBelow (occupation h) r ((h r).val i)) ⊆
      occupiedBelow (occupation h) r (M+i.val+1) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    simp only [occupiedBelow,Finset.mem_filter,Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨hx,hocc⟩
    · exact ⟨by omega,hs.1⟩
    · exact ⟨by omega,hocc⟩
  have hc := Finset.card_le_card he
  rw [Finset.card_insert_of_notMem (by simp [occupiedBelow]),hs.2] at hc
  exact hc

/-- If the coordinate is within its deterministic bridge bound, the finite
reader returns that exact coordinate. -/
theorem readRank_occupation {n m : ℕ} (M : ℕ) (h : History n m) (r : Fin (m+1))
    (i : Fin n) (hbound : (h r).val i ≤ M+i.val) :
    readRank M r i.val (occupation h) = (h r).val i :=
  strict_rank_unique (isRank_readRank M r i.val (occupation h) (rankWindow_occupation M h r i hbound))
    (isRank_occupation h r i)

/-- The whole ordered list of the first k paths, encoded by a continuous
function of finitely many occupation coordinates. -/
def bottomPaths {m : ℕ} (M k : ℕ) (η : Occupation m) : Fin (m+1) → Fin k → ℕ :=
  fun r i => readRank M r i.val η

private theorem continuous_windowData {m : ℕ} (r : Fin (m+1)) (B : ℕ) :
    Continuous (fun η : Occupation m => fun j : Fin B => η (r,j.val)) :=
  continuous_pi (fun j => continuous_apply (r,j.val))

private def extendWindow {m B : ℕ} (a : Fin B → Bool) (q : Sites m) : Bool :=
  if h : q.2 < B then a ⟨q.2,h⟩ else false

private theorem occupiedBelow_eq_of_windowData {m : ℕ} (r : Fin (m+1)) (B : ℕ)
    {η ξ : Occupation m} (h : ∀ j : Fin B, η (r,j.val)=ξ (r,j.val)) :
    occupiedBelow η r B = occupiedBelow ξ r B := by
  apply Finset.filter_congr
  intro x hx
  rw [h ⟨x,Finset.mem_range.mp hx⟩]

private theorem occupiedBelow_eq_extendWindow {m : ℕ} (r : Fin (m+1)) (B : ℕ)
    (η : Occupation m) :
    occupiedBelow η r B = occupiedBelow (extendWindow fun j : Fin B => η (r,j.val)) r B := by
  apply occupiedBelow_eq_of_windowData r B
  intro j
  simp only [extendWindow, dite_eq_left j.isLt]

theorem continuous_readRank {m : ℕ} (M : ℕ) (r : Fin (m+1)) (i : ℕ) :
    Continuous (readRank M r i) := by
  let B := M+i+1
  have he : readRank M r i =
      (fun a : Fin B → Bool => rankIn (occupiedBelow (extendWindow a) r B) i) ∘
      (fun η : Occupation m => fun j : Fin B => η (r,j.val)) := by
    funext η
    exact congrArg (fun S => rankIn S i) (occupiedBelow_eq_extendWindow r B η)
  rw [he]
  exact continuous_of_discreteTopology.comp (continuous_windowData r B)

/-- The event that the fixed observation window contains the requested rank
    depends on only finitely many coordinates. -/
theorem rankWindow_isClopen {m : ℕ} (M : ℕ) (r : Fin (m+1)) (i : ℕ) :
    IsClopen {η : Occupation m | i < (occupiedBelow η r (M+i+1)).card} := by
  let B := M+i+1
  have he : {η : Occupation m | i < (occupiedBelow η r B).card} =
      (fun η : Occupation m => fun j : Fin B => η (r,j.val)) ⁻¹'
        {a : Fin B → Bool | i < (occupiedBelow (extendWindow a) r B).card} := by
    ext η
    change (i < (occupiedBelow η r B).card) ↔
      (i < (occupiedBelow (extendWindow fun j : Fin B => η (r,j.val)) r B).card)
    rw [occupiedBelow_eq_extendWindow r B η]
  change IsClopen {η : Occupation m | i < (occupiedBelow η r B).card}
  rw [he]
  exact (isClopen_discrete {a : Fin B → Bool | i < (occupiedBelow (extendWindow a) r B).card}).preimage
    (continuous_windowData r B)

theorem le_of_isRank {m : ℕ} {η : Occupation m} {r : Fin (m+1)} {i x : ℕ}
    (hx : IsRank η r i x) : i ≤ x := by
  calc i = (occupiedBelow η r x).card := hx.2.symm
    _ ≤ (Finset.range x).card := Finset.card_filter_le _ _
    _ = x := Finset.card_range _

/-- The rank bounds are actual bounds of the limiting ordered particles once
    the corresponding window contains the rank. -/
theorem readRank_mem_Icc {m : ℕ} {η : Occupation m} (M : ℕ) (r : Fin (m+1)) (i : ℕ)
    (h : i < (occupiedBelow η r (M+i+1)).card) : readRank M r i η ∈ Set.Icc i (M+i) := by
  refine ⟨le_of_isRank (isRank_readRank M r i η h), ?_⟩
  rw [readRank,rankIn,dite_eq_left h]
  have hm := Finset.orderEmbOfFin_mem (occupiedBelow η r (M+i+1)) rfl ⟨i,h⟩
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

/-- All valid ranks in a row are ordered increasingly. -/
theorem readRank_strictMono {m : ℕ} {η : Occupation m} (M : ℕ) (r : Fin (m+1))
    (h : ∀ i, i < (occupiedBelow η r (M+i+1)).card) : StrictMono (fun i => readRank M r i η) := by
  intro i j hij
  have hi := isRank_readRank M r i η (h i)
  have hj := isRank_readRank M r j η (h j)
  by_contra hn
  have hsub : occupiedBelow η r (readRank M r j η) ⊆ occupiedBelow η r (readRank M r i η) :=
    Finset.filter_subset_filter _ (Finset.range_mono (le_of_not_gt hn))
  exact (not_le.mpr hij) (hj.2 ▸ hi.2 ▸ Finset.card_le_card hsub)

/-- An entire supported row is recovered from its enumerated particles. -/
theorem occupied_iff_exists_readRank {m : ℕ} {η : Occupation m} (M : ℕ) (r : Fin (m+1))
    (h : ∀ i, i < (occupiedBelow η r (M+i+1)).card) (x : ℕ) :
    η (r,x) = true ↔ ∃ i, readRank M r i η = x := by
  constructor
  · intro hx
    let i := (occupiedBelow η r x).card
    exact ⟨i, strict_rank_unique (isRank_readRank M r i η (h i)) ⟨hx,rfl⟩⟩
  · rintro ⟨i,rfl⟩
    exact (isRank_readRank M r i η (h i)).1

theorem continuous_bottomPaths {m : ℕ} (M k : ℕ) : Continuous (@bottomPaths m M k) :=
  continuous_pi (fun r => continuous_pi (fun i => continuous_readRank M r i.val))

end InhomogeneousModels.BridgeScalar
