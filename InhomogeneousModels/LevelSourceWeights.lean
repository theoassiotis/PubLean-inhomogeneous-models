module

public import InhomogeneousModels.LevelGibbsLink
public import InhomogeneousModels.LevelTiltScalar

/-! The recursive harmonic weights and normalized adjacent links of
Section 6.2, with the divided determinant defined at repeated parameters. -/
@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct)

/-- The negatives of the real spectral nodes in (15). -/
def levelPositiveNodes (kind : LevelTiltKind) {n : ℕ} (γ : Fin n → ℝ) (i : Fin n) : ℝ :=
  -kind.node (γ i)

theorem levelPositiveNodes_nonneg (kind : LevelTiltKind) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, kind.admissible (γ i)) (i : Fin n) : 0 ≤ levelPositiveNodes kind γ i :=
  neg_nonneg.mpr (kind.node_nonpos (hγ i))

theorem levelEigenfunction_eq_segmentProduct (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (x : ℕ) :
    levelEigenfunction kind a γ x = segmentProduct (fun k => (a.atSite k)⁻¹) (-kind.node γ) 0 x := by
  unfold levelEigenfunction segmentProduct
  rw [Nat.Ico_zero_eq_range]
  apply Finset.prod_congr rfl
  intro k _
  rw [div_eq_mul_inv]
  ring

theorem levelWeight_one (a : Rates) (u : Fin 1 → ℝ) (y : W 1) :
    levelWeight a u y = segmentProduct (fun k => (a.atSite k)⁻¹) (u 0) 0 (y.val 0) := by
  have hset : interlacingRows y = {packedRow 0} := by
    ext x
    simp only [mem_interlacingRows, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
  simp [levelWeight, branchingLevelWeight, hset, levelBranch]

/-- The product of parameter scales pulled out of the unnormalized links. -/
def levelScaleProduct (kind : LevelTiltKind) {n : ℕ} (γ : Fin n → ℝ) : ℝ :=
  ∏ i, kind.rateScale (γ i) ^ i.val

private theorem levelScaleProduct_pos (kind : LevelTiltKind) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, kind.admissible (γ i)) : 0 < levelScaleProduct kind γ :=
  Finset.prod_pos (fun i _ => pow_pos (kind.rateScale_pos (hγ i)) _)

/-- The strictly positive source harmonic function in (87), recovered
from the continuous polynomial extension of Proposition 6.9. -/
def levelSourceH (a : Rates) (kind : LevelTiltKind) : (n : ℕ) → (Fin n → ℝ) → W n → ℝ
  | 0, _, _ => 1
  | n + 1, γ, y => levelWeight a (levelPositiveNodes kind γ) y /
      (levelRowGauge a (levelPositiveNodes kind γ (Fin.last n)) y * levelScaleProduct kind γ)

theorem levelSourceH_pos (a : Rates) (kind : LevelTiltKind) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, kind.admissible (γ i)) (y : W n) : 0 < levelSourceH a kind n γ y := by
  cases n with
  | zero => exact zero_lt_one
  | succ n =>
    exact div_pos (levelWeight_pos a (levelPositiveNodes_nonneg kind hγ) y)
      (mul_pos (levelRowGauge_pos a (levelPositiveNodes_nonneg kind hγ (Fin.last n)) y)
        (levelScaleProduct_pos kind hγ))

theorem levelSourceH_one (a : Rates) (kind : LevelTiltKind) (γ : Fin 1 → ℝ)
    (hγ : kind.admissible (γ 0)) (y : W 1) : levelSourceH a kind 1 γ y = 1 := by
  have hg : levelRowGauge a (levelPositiveNodes kind γ 0) y =
      segmentProduct (fun k => (a.atSite k)⁻¹) (levelPositiveNodes kind γ 0) 0 (y.val 0) :=
    Fin.prod_univ_one _
  have hs : levelScaleProduct kind γ = 1 := by
    rw [levelScaleProduct, Fin.prod_univ_one]
    simp
  rw [levelSourceH, levelWeight_one, Fin.last_zero, hg, hs, mul_one]
  exact div_self (levelSegment_pos (fun k => (inv_pos.mpr (a.atSite_pos k)).le)
    (neg_nonneg.mpr (kind.node_nonpos hγ)) _ _).ne'

/-- The nonsingular recursion (87) itself, for every allowed level tuple. -/
theorem levelSourceH_recursion (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin (n + 1 + 1) → ℝ) (hγ : ∀ i, kind.admissible (γ i)) (y : W (n + 1 + 1)) :
    let γ₀ := γ ∘ Fin.castSucc
    let u := levelPositiveNodes kind γ
    let v := levelPositiveNodes kind γ₀ (Fin.last n)
    let b := tiltedRates kind a (γ (Fin.last (n + 1))) (hγ (Fin.last (n + 1)))
    levelSourceH a kind (n + 1 + 1) γ y =
      ∑ x ∈ interlacingRows y, weightedLink b y x *
        (levelRowGauge a v x / levelRowGauge a (u (Fin.last (n + 1))) x) *
        levelSourceH a kind (n + 1) γ₀ x := by
  let γ₀ := γ ∘ Fin.castSucc
  let u := levelPositiveNodes kind γ
  let u₀ := levelPositiveNodes kind γ₀
  let top := Fin.last (n + 1)
  let scale := kind.rateScale (γ top)
  let b := tiltedRates kind a (γ top) (hγ top)
  have hu := levelPositiveNodes_nonneg kind hγ
  have hscale : 0 < scale := kind.rateScale_pos (hγ top)
  have hb (k : ℕ) : b.atSite k = scale * (a.atSite k + u top) := by
    rw [tiltedRates_atSite, rate_eq_scale_sub_node kind a (hγ top) k]
    rfl
  have hP : levelScaleProduct kind γ = levelScaleProduct kind γ₀ * scale ^ (n + 1) := by
    rw [levelScaleProduct, Fin.prod_univ_castSucc]
    rfl
  have hG {m : ℕ} (x : W m) : levelRowGauge a (u top) x ≠ 0 :=
    (levelRowGauge_pos a (hu top) x).ne'
  have hG₀ (x : W (n + 1)) : levelRowGauge a (u₀ (Fin.last n)) x ≠ 0 :=
    (levelRowGauge_pos a (hu (Fin.last n).castSucc) x).ne'
  have hP₀ : levelScaleProduct kind γ₀ ≠ 0 :=
    (levelScaleProduct_pos kind (fun i => hγ i.castSucc)).ne'
  change levelWeight a u y / (levelRowGauge a (u top) y * levelScaleProduct kind γ) = _
  rw [hP]
  unfold levelWeight at ⊢
  rw [branchingLevelWeight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  have h := levelBranch_eq_weightedLink (hu top) hscale hb y x ((mem_interlacingRows y x).mp hx)
  rw [show u (Fin.last (n + 1)) = u top from rfl, h, levelSourceH]
  change (scale ^ (n + 1) * (levelRowGauge a (u top) y / levelRowGauge a (u top) x) *
      weightedLink b y x) * branchingLevelWeight (fun k => (a.atSite k)⁻¹) (n + 1) x u₀ /
        (levelRowGauge a (u top) y * (levelScaleProduct kind γ₀ * scale ^ (n + 1))) =
    weightedLink b y x * (levelRowGauge a (u₀ (Fin.last n)) x / levelRowGauge a (u top) x) *
      (branchingLevelWeight (fun k => (a.atSite k)⁻¹) (n + 1) x u₀ /
        (levelRowGauge a (u₀ (Fin.last n)) x * levelScaleProduct kind γ₀))
  field_simp [hG y, hG x, hG₀ x, hP₀, pow_ne_zero (n + 1) hscale.ne']
  <;> ring

end InhomogeneousModels
