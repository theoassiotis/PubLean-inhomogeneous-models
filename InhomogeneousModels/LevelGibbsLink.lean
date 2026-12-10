module

public import InhomogeneousModels.LevelAlternantIdentity
public import InhomogeneousModels.ArrayGibbsComposition

/-! The positive normalized links from (87) and (89). Here the column
factors are carried in the polynomial harmonic function so the recursion
works throughout the parameter domain, including coincident nodes. -/
@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct segmentProduct_concat segmentProduct_succ)

/-- The positive normalized alternant at real, sign-reversed nodes. -/
def levelWeight (a : Rates) {n : ℕ} (u : Fin n → ℝ) (x : W n) : ℝ :=
  branchingLevelWeight (fun k => (a.atSite k)⁻¹) n x u

theorem levelWeight_pos (a : Rates) {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (x : W n) :
    0 < levelWeight a u x := branchingLevelWeight_pos (fun k => inv_pos.mpr (a.atSite_pos k)) x hu

/-- The adjacent-row Gibbs link in (89), with its factors combined into
one branching coefficient and the positive alternant ratio. -/
def levelGibbsLink (a : Rates) {n : ℕ} (u : Fin (n + 1) → ℝ) (y : W (n + 1)) (x : W n) : ℝ :=
  if Interlaces x.val y.val then
    levelBranch (fun k => (a.atSite k)⁻¹) (u (Fin.last n)) y x *
      levelWeight a (u ∘ Fin.castSucc) x / levelWeight a u y
  else 0

theorem levelGibbsLink_support (a : Rates) {n : ℕ} (u : Fin (n + 1) → ℝ) (y : W (n + 1)) (x : W n)
    (hx : ¬ Interlaces x.val y.val) : levelGibbsLink a u y x = 0 := by simp [levelGibbsLink, hx]

theorem levelGibbsLink_nonneg (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (y : W (n + 1)) (x : W n) : 0 ≤ levelGibbsLink a u y x := by
  unfold levelGibbsLink
  split_ifs
  · exact div_nonneg (mul_nonneg
      (levelBranch_pos (fun k => inv_pos.mpr (a.atSite_pos k)) (hu (Fin.last n)) y x).le
      (levelWeight_pos a (fun j => hu j.castSucc) x).le) (levelWeight_pos a hu y).le
  · exact le_rfl

theorem levelGibbsLink_hasSum_one (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (y : W (n + 1)) : HasSum (levelGibbsLink a u y) 1 := by
  have hz (x : W n) (hx : x ∉ interlacingRows y) : levelGibbsLink a u y x = 0 :=
    levelGibbsLink_support a u y x ((mem_interlacingRows y x).not.mp hx)
  apply (summable_of_ne_finset_zero hz).hasSum_iff.mpr
  rw [tsum_eq_sum hz]
  have he (x : W n) (hx : x ∈ interlacingRows y) : levelGibbsLink a u y x =
      (levelBranch (fun k => (a.atSite k)⁻¹) (u (Fin.last n)) y x *
        levelWeight a (u ∘ Fin.castSucc) x) / levelWeight a u y := by
    simp only [levelGibbsLink, ite_eq_left ((mem_interlacingRows y x).mp hx)]
  rw [Finset.sum_congr rfl he, ← Finset.sum_div]
  exact div_self (levelWeight_pos a hu y).ne'

theorem levelGibbsLink_countingProbability (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (y : W (n + 1)) : DetStructures.CountingProbability (levelGibbsLink a u y) :=
  ⟨levelGibbsLink_nonneg a hu y, (levelGibbsLink_hasSum_one a hu y).summable,
    (levelGibbsLink_hasSum_one a hu y).tsum_eq⟩

/-- The product of the source's scalar eigenfunctions over a row. -/
def levelRowGauge (a : Rates) (u : ℝ) {n : ℕ} (x : W n) : ℝ :=
  ∏ i, segmentProduct (fun k => (a.atSite k)⁻¹) u 0 (x.val i)

theorem levelRowGauge_pos (a : Rates) {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (x : W n) :
    0 < levelRowGauge a u x :=
  Finset.prod_pos (fun _ _ => levelSegment_pos (fun k => (inv_pos.mpr (a.atSite_pos k)).le) hu _ _)

/-- The exact telescoping factors of (85)–(89) after removing the harmonic
weights. The scale is one for birth and the level parameter for each
of the two discrete models. -/
theorem levelBranch_eq_weightedLink {a b : Rates} {u scale : ℝ}
    (hu : 0 ≤ u) (hscale : 0 < scale) (hb : ∀ k, b.atSite k = scale * (a.atSite k + u))
    {n : ℕ} (y : W (n + 1)) (x : W n) (hxy : Interlaces x.val y.val) :
    levelBranch (fun k => (a.atSite k)⁻¹) u y x =
      scale ^ n * (levelRowGauge a u y / levelRowGauge a u x) * weightedLink b y x := by
  let r (k : ℕ) : ℝ := (a.atSite k)⁻¹
  have hslot (i : Fin n) : r (x.val i) * segmentProduct r u (x.val i + 1) (y.val i.succ) *
      segmentProduct r u 0 (x.val i) =
        (scale * (b.atSite (x.val i))⁻¹) * segmentProduct r u 0 (y.val i.succ) := by
    rw [← segmentProduct_concat r u (Nat.zero_le _) (Nat.succ_le_of_lt (hxy i).2),
      segmentProduct_succ r u (Nat.zero_le _)]
    rw [hb]
    dsimp only [r]
    field_simp [hscale.ne', (a.atSite_pos (x.val i)).ne',
      (add_pos_of_pos_of_nonneg (a.atSite_pos (x.val i)) hu).ne']
  have hcross : levelBranch r u y x * levelRowGauge a u x =
      scale ^ n * levelRowGauge a u y * weightedLink b y x := by
    calc
      _ = segmentProduct r u 0 (y.val 0) * ∏ i : Fin n,
          (r (x.val i) * segmentProduct r u (x.val i + 1) (y.val i.succ) *
            segmentProduct r u 0 (x.val i)) := by
        change (segmentProduct r u 0 (y.val 0) * (∏ i : Fin n,
          r (x.val i) * segmentProduct r u (x.val i + 1) (y.val i.succ))) *
            (∏ i : Fin n, segmentProduct r u 0 (x.val i)) = _
        rw [mul_assoc]
        exact congrArg (_ * ·) Finset.prod_mul_distrib.symm
      _ = segmentProduct r u 0 (y.val 0) * ∏ i : Fin n,
          (scale * (b.atSite (x.val i))⁻¹) * segmentProduct r u 0 (y.val i.succ) :=
        congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => hslot i))
      _ = _ := by
        rw [weightedLink, ite_eq_left hxy, levelRowGauge, Fin.prod_univ_succ]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        dsimp only [r]
        ring
  calc
    _ = (scale ^ n * levelRowGauge a u y * weightedLink b y x) / levelRowGauge a u x :=
      (eq_div_iff (levelRowGauge_pos a hu x).ne').mpr hcross
    _ = _ := by ring

theorem levelGibbsLink_eq_weightedLink {a b : Rates} {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) {scale : ℝ} (hscale : 0 < scale)
    (hb : ∀ k, b.atSite k = scale * (a.atSite k + u (Fin.last n)))
    (y : W (n + 1)) (x : W n) :
    levelGibbsLink a u y x =
      scale ^ n * (levelRowGauge a (u (Fin.last n)) y / levelRowGauge a (u (Fin.last n)) x) *
        weightedLink b y x * (levelWeight a (u ∘ Fin.castSucc) x / levelWeight a u y) := by
  by_cases h : Interlaces x.val y.val
  · rw [levelGibbsLink, ite_eq_left h, levelBranch_eq_weightedLink (hu (Fin.last n)) hscale hb y x h]
    ring
  · simp [levelGibbsLink, weightedLink, h]

end InhomogeneousModels
