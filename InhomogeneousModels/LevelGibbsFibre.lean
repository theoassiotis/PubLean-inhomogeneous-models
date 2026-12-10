module

public import InhomogeneousModels.LevelGibbsLink

/-! The actual fixed-top Gibbs fibre with the level-dependent links (89).
The parameter vector is restricted at each recursive prefix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set
open scoped BigOperators
namespace InhomogeneousModels

/-- The source product of normalized adjacent-row links, conditioned on the
specified top row. The one-row fibre is the literal point mass. -/
def levelGibbsFibre (a : Rates) : {n : ℕ} → (Fin (n + 1) → ℝ) → W (n + 1) → Array (n + 1) → ℝ
  | 0, _u, y, z => delta y (topRow z)
  | _n + 1, u, y, z => if topRow z = y then
      levelGibbsLink a u y (topRow (arrayPrefix z)) *
        levelGibbsFibre a (u ∘ Fin.castSucc) (topRow (arrayPrefix z)) (arrayPrefix z)
    else 0

theorem levelGibbsFibre_support (a : Rates) {n : ℕ} (u : Fin (n + 1) → ℝ)
    (y : W (n + 1)) (z : Array (n + 1)) (hz : topRow z ≠ y) :
    levelGibbsFibre a u y z = 0 := by
  cases n <;> simp [levelGibbsFibre, hz, delta, Ne.symm hz]

theorem levelGibbsFibre_one (a : Rates) (u : Fin 1 → ℝ) (y : W 1) :
    levelGibbsFibre a u y = delta (oneRowArray y) := by
  funext z
  by_cases hz : topRow z = y
  · have he : oneRowArray y = z := topRow_injective_one ((topRow_oneRowArray y).trans hz.symm)
    simp [levelGibbsFibre, delta, hz, he]
  · have he : oneRowArray y ≠ z := by
      intro h
      exact hz ((congrArg topRow h).symm.trans (topRow_oneRowArray y))
    simp [levelGibbsFibre, delta, Ne.symm hz, he]

/-- The literal recursive product at a legal final adjacent pair. -/
theorem levelGibbsFibre_succ (a : Rates) {n : ℕ} (u : Fin (n + 1 + 1) → ℝ)
    (z : Array (n + 1 + 1)) :
    levelGibbsFibre a u (topRow z) z =
      levelGibbsLink a u (topRow z) (topRow (arrayPrefix z)) *
        levelGibbsFibre a (u ∘ Fin.castSucc) (topRow (arrayPrefix z)) (arrayPrefix z) := by
  simp [levelGibbsFibre]

theorem levelGibbsFibre_nonneg (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (y : W (n + 1)) (z : Array (n + 1)) :
    0 ≤ levelGibbsFibre a u y z := by
  induction n with
  | zero => simp only [levelGibbsFibre]; unfold delta; split_ifs <;> norm_num
  | succ n ih =>
    simp only [levelGibbsFibre]
    split_ifs
    · exact mul_nonneg (levelGibbsLink_nonneg a hu _ _) (ih (fun i => hu i.castSucc) _ _)
    · exact le_rfl

/-- Normalization is proved by mixing the normalized lower fibre with the
actual normalized adjacent link, then appending the fixed upper row. -/
theorem levelGibbsFibre_hasSum_one (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (y : W (n + 1)) : HasSum (levelGibbsFibre a u y) 1 := by
  induction n with
  | zero =>
    rw [levelGibbsFibre_one]
    have he : delta (oneRowArray y) = fun z => if z = oneRowArray y then (1 : ℝ) else 0 := by
      funext z
      by_cases hz : z = oneRowArray y
      · subst z; simp [delta]
      · simp [delta, hz, Ne.symm hz]
    rw [he]
    exact hasSum_ite_eq (oneRowArray y) 1
  | succ n ih =>
    let up : Fin (n + 1) → ℝ := u ∘ Fin.castSucc
    have hup : ∀ i, 0 ≤ up i := fun i => hu i.castSucc
    let w (z : Array (n + 1)) := levelGibbsLink a u y (topRow z) *
      levelGibbsFibre a up (topRow z) z
    have hf (x : W (n + 1)) : DetStructures.CountingProbability (levelGibbsFibre a up x) :=
      ⟨levelGibbsFibre_nonneg a hup x, (ih hup x).summable, (ih hup x).tsum_eq⟩
    have hm := DetStructures.countingProbability_mixture (levelGibbsLink_countingProbability a hu y) hf
    have hcollapse (z : Array (n + 1)) :
        (∑' x : W (n + 1), levelGibbsLink a u y x * levelGibbsFibre a up x z) = w z := by
      rw [tsum_eq_single (topRow z)]
      intro x hx
      rw [levelGibbsFibre_support a up x z (Ne.symm hx), mul_zero]
    have hmix := hm.2.1.hasSum_iff.mpr hm.2.2
    have hw : HasSum w 1 := by
      simpa only [hcollapse] using hmix
    have hs : Function.support w ⊆ {z | Interlaces (topRow z).val y.val} := by
      intro z hz
      by_contra hint
      exact hz (by simp [w, levelGibbsLink_support a u y (topRow z) hint])
    have hwsub : HasSum (fun z : {z : Array (n + 1) // Interlaces (topRow z).val y.val} => w z.val) 1 := by
      simpa only [Function.comp_def, Set.coe_ofPred, Set.mem_ofPred_eq] using
        (hasSum_subtype_iff_of_support_subset hs).2 hw
    let e := arrayTopFibreEquiv y
    have htarget : HasSum (fun z : {z : Array (n + 1 + 1) // topRow z = y} =>
        levelGibbsFibre a u y z.val) 1 := by
      apply e.hasSum_iff.mp
      have he : (fun z : {z : Array (n + 1) // Interlaces (topRow z).val y.val} =>
          levelGibbsFibre a u y (e z).val) = fun z => w z.val := by
        funext z
        simp only [e, arrayTopFibreEquiv, Equiv.coe_fn_mk, levelGibbsFibre,
          topRow_arraySnoc, ite_true, arrayPrefix_arraySnoc]
        rfl
      rw [show (fun z => levelGibbsFibre a u y z.val) ∘ e = fun z => w z.val from he]
      exact hwsub
    have hsup : Function.support (levelGibbsFibre a u y) ⊆ {z | topRow z = y} := by
      intro z hz
      by_contra hne
      exact hz (levelGibbsFibre_support a u y z hne)
    exact (hasSum_subtype_iff_of_support_subset hsup).1 htarget

theorem levelGibbsFibre_countingProbability (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (y : W (n + 1)) : DetStructures.CountingProbability (levelGibbsFibre a u y) :=
  ⟨levelGibbsFibre_nonneg a hu y, (levelGibbsFibre_hasSum_one a hu y).summable,
    (levelGibbsFibre_hasSum_one a hu y).tsum_eq⟩

private theorem interlaces_packed_eq {n : ℕ} (x : W (n + 1))
    (h : Interlaces x.val (packedRow (n + 1 + 1)).val) : x = packedRow (n + 1) := by
  apply Subtype.ext
  funext i
  have hi := h i
  simp only [packedRow, Fin.val_castSucc, Fin.val_succ] at hi
  change x.val i = i.val
  omega

/-- A legal array with packed top row is the literal packed array. -/
theorem array_eq_packed_of_topRow_eq {n : ℕ} (z : Array (n + 1))
    (hz : topRow z = packedRow (n + 1)) : z = packed (n + 1) := by
  induction n with
  | zero => exact topRow_injective_one hz
  | succ n ih =>
    have hi := topRow_arrayPrefix_interlaces z
    rw [hz] at hi
    have ht := interlaces_packed_eq (topRow (arrayPrefix z)) hi
    have hp := ih (arrayPrefix z) ht
    apply Subtype.ext
    funext j i
    induction j using Fin.lastCases with
    | last => exact congrFun (congrArg Subtype.val hz) i
    | cast j => exact congrFun (congrFun (congrArg Subtype.val hp) j) i

/-- The fixed-top Gibbs fibre starts at the literal packed array for every
nonnegative level parameter vector, including coincident parameters. -/
theorem levelGibbsFibre_packed (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    levelGibbsFibre a u (packedRow (n + 1)) = delta (packed (n + 1)) := by
  have hzero (z : Array (n + 1)) (hz : z ≠ packed (n + 1)) :
      levelGibbsFibre a u (packedRow (n + 1)) z = 0 :=
    levelGibbsFibre_support a u _ z (fun ht => hz (array_eq_packed_of_topRow_eq z ht))
  have hval := (levelGibbsFibre_hasSum_one a hu (packedRow (n + 1))).tsum_eq
  rw [tsum_eq_single (packed (n + 1)) hzero] at hval
  funext z
  by_cases hz : z = packed (n + 1)
  · subst z
    simpa only [delta, ite_true] using hval
  · simp [hzero z hz, delta, Ne.symm hz]

end InhomogeneousModels
