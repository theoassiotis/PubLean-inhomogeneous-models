module

public import InhomogeneousModels.LevelTilt
public import InhomogeneousModels.ScalarEstimates
public import InhomogeneousModels.RowKilledDiscrete

@[expose] public section
open scoped BigOperators NNReal
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

theorem LevelTiltKind.rateScale_pos (kind : LevelTiltKind) {γ : ℝ} (hγ : kind.admissible γ) :
    0 < kind.rateScale γ := by
  cases kind with
  | pureBirth => norm_num [LevelTiltKind.rateScale]
  | bernoulli => exact hγ.1
  | geometric => change 1 ≤ γ at hγ; change 0 < γ; linarith

theorem LevelTiltKind.node_nonpos (kind : LevelTiltKind) {γ : ℝ} (hγ : kind.admissible γ) :
    kind.node γ ≤ 0 := by
  cases kind with
  | pureBirth => change 0 ≤ γ at hγ; simpa [LevelTiltKind.node] using neg_nonpos.mpr hγ
  | bernoulli =>
    change 0 < γ ∧ γ ≤ 1 at hγ
    change 1-γ⁻¹ ≤ 0
    exact sub_nonpos.mpr ((one_le_inv₀ hγ.1).mpr hγ.2)
  | geometric =>
    change 1 ≤ γ at hγ
    have hp : 0 < γ := by linarith
    change γ⁻¹-1 ≤ 0
    exact sub_nonpos.mpr ((inv_le_one₀ hp).mpr hγ)

/-- The rate identity underlying (85), uniformly including pure-birth γ=0. -/
theorem rate_eq_scale_sub_node (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) (x : ℕ) :
    kind.rate a γ x = kind.rateScale γ * (a.atSite x-kind.node γ) := by
  cases kind with
  | pureBirth => simp [LevelTiltKind.rate,LevelTiltKind.rateScale,LevelTiltKind.node]
  | bernoulli =>
    have hn : γ ≠ 0 := hγ.1.ne'
    simp only [LevelTiltKind.rate,LevelTiltKind.rateScale,LevelTiltKind.node]
    field_simp
    ring
  | geometric =>
    have hp : 0 < γ := LevelTiltKind.rateScale_pos .geometric hγ
    simp only [LevelTiltKind.rate,LevelTiltKind.rateScale,LevelTiltKind.node]
    field_simp
    ring

/-- The literal level-dependent rate field of Definition 2.23. Boundedness
uses its affine form; no geometric spread restriction is imposed here. -/
def tiltedRates (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (hγ : kind.admissible γ) : Rates where
  atSite := kind.rate a γ
  boundedBelow := by
    refine ⟨kind.rateScale γ * (a.lower-kind.node γ),?_⟩
    rintro y ⟨x,rfl⟩
    rw [rate_eq_scale_sub_node kind a hγ]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (a.lower_le x) _) (kind.rateScale_pos hγ).le
  boundedAbove := by
    refine ⟨kind.rateScale γ * (a.upper-kind.node γ),?_⟩
    rintro y ⟨x,rfl⟩
    rw [rate_eq_scale_sub_node kind a hγ]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (a.le_upper x) _) (kind.rateScale_pos hγ).le
  lowerPositive := by
    have hL : 0 < kind.rateScale γ * (a.lower-kind.node γ) :=
      mul_pos (kind.rateScale_pos hγ) (sub_pos.mpr ((kind.node_nonpos hγ).trans_lt a.lowerPositive))
    apply hL.trans_le
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨x,rfl⟩
    rw [rate_eq_scale_sub_node kind a hγ]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (a.lower_le x) _) (kind.rateScale_pos hγ).le

@[simp] theorem tiltedRates_atSite (kind : LevelTiltKind) (a : Rates) (γ : ℝ)
    (hγ : kind.admissible γ) (x : ℕ) :
    (tiltedRates kind a γ hγ).atSite x = kind.rate a γ x := rfl

/-- The source Bernoulli spatial bound guarantees valid unit-time Bernoulli
probabilities for every admissible level parameter, including γ=1. -/
theorem tiltedRates_bernoulli_admissible (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.bernoulli.admissible γ)
    (ha : LevelTiltKind.bernoulli.spatialAdmissible a) :
    BernoulliBound (tiltedRates .bernoulli a γ hγ) 1 := by
  have hu : (tiltedRates .bernoulli a γ hγ).upper ≤ 1 := by
    apply csSup_le (Set.range_nonempty _)
    rintro y ⟨x,rfl⟩
    change γ*a.atSite x+1-γ ≤ 1
    have hx : a.atSite x ≤ 1 := (a.le_upper x).trans ha
    nlinarith [hγ.1]
  refine ⟨zero_le_one,(one_le_inv₀ ?_).mpr hu⟩
  exact ((tiltedRates .bernoulli a γ hγ).atSite_pos 0).trans_le
    ((tiltedRates .bernoulli a γ hγ).le_upper 0)

/-- The real positive eigenfunctions in Lemma 6.2, at the exact source node. -/
def levelEigenfunction (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (x : ℕ) : ℝ :=
  ∏ k ∈ Finset.range x, (1-kind.node γ/a.atSite k)

@[simp] theorem levelEigenfunction_zero (kind : LevelTiltKind) (a : Rates) (γ : ℝ) :
    levelEigenfunction kind a γ 0 = 1 := by simp [levelEigenfunction]

theorem levelEigenfunction_succ (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (x : ℕ) :
    levelEigenfunction kind a γ (x+1) = levelEigenfunction kind a γ x *
      (1-kind.node γ/a.atSite x) := by simp only [levelEigenfunction,Finset.prod_range_succ]

theorem levelEigenfunction_pos (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) (x : ℕ) : 0 < levelEigenfunction kind a γ x := by
  apply Finset.prod_pos
  intro k _
  have hn := div_nonpos_of_nonpos_of_nonneg (kind.node_nonpos hγ) (a.atSite_pos k).le
  linarith

theorem levelEigenfunction_coe_eq_p (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (x : ℕ) :
    (levelEigenfunction kind a γ x : ℂ) = p a x (kind.node γ : ℂ) := by
  unfold levelEigenfunction p
  push_cast
  rfl

end InhomogeneousModels
