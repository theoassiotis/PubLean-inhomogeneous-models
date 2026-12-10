module

public import InhomogeneousModels.ConditionedBirth
public import DetStructures.Multilevel.FiniteIntertwining

/-! The finite-time pure-birth gauge in Section 8. The clocks and killing
are the independently specified frozen `ConditionedBirth` process. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator NNReal
namespace InhomogeneousModels.ConditionedBirth

/-- The particle-specific shifted rates in (14). -/
def tiltedFamily (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) : Fin n → Rates :=
  fun i => tiltedRates .pureBirth a (γ i) (hγ i)

/-- The product of the source's positive one-particle eigenfunctions. -/
def potential (a : Rates) {n : ℕ} (γ : Fin n → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∏ i, levelEigenfunction .pureBirth a (γ i) (x i)

theorem potential_pos (a : Rates) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (x : Fin n → ℕ) :
    0 < potential a γ x :=
  Finset.prod_pos (fun i _ => levelEigenfunction_pos .pureBirth a (hγ i) (x i))

theorem potential_jump_ratio (a : Rates) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (x : Fin n → ℕ) (i : Fin n) :
    potential a γ (DetStructures.KM.rowJump x i) / potential a γ x =
      (a.atSite (x i) + γ i) / a.atSite (x i) := by
  unfold potential
  rw [← Finset.prod_div_distrib]
  rw [Finset.prod_eq_single i]
  · simp only [DetStructures.KM.rowJump, Function.update_self]
    rw [levelEigenfunction_succ]
    simp only [LevelTiltKind.node, neg_div, sub_neg_eq_add]
    have he := (levelEigenfunction_pos .pureBirth a (hγ i) (x i)).ne'
    have ha := (a.atSite_pos (x i)).ne'
    field_simp
  · intro j hj hji
    rw [DetStructures.KM.rowJump, Function.update_of_ne hji]
    exact div_self (levelEigenfunction_pos .pureBirth a (hγ j) (x j)).ne'
  · simp

/-- The unrestricted generator calculation includes the full diagonal loss
of the killed process. It holds before restriction to a finite chamber. -/
theorem rawGenerator_tilt_gauge (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (x y : Fin n → ℕ) :
    rawGenerator (tiltedFamily a γ hγ) x y =
      (potential a γ y / potential a γ x) * rawGenerator (fun _ : Fin n => a) x y -
        (∑ i, γ i) * delta x y := by
  have heach (i : Fin n) :
      (a.atSite (x i)+γ i) * (delta (DetStructures.KM.rowJump x i) y-delta x y) =
      (potential a γ y / potential a γ x) *
        (a.atSite (x i) * (delta (DetStructures.KM.rowJump x i) y-delta x y)) - γ i * delta x y := by
    by_cases he : x = y
    · subst y
      have hj : DetStructures.KM.rowJump x i ≠ x := by
        intro hh
        have := congrFun hh i
        simp [DetStructures.KM.rowJump] at this
      simp only [delta, ite_true, ite_eq_right hj, div_self (potential_pos a hγ x).ne']
      ring
    · by_cases hj : DetStructures.KM.rowJump x i = y
      · rw [← hj, potential_jump_ratio a hγ]
        have hxj : x ≠ DetStructures.KM.rowJump x i := by
          intro hh
          have := congrFun hh i
          simp [DetStructures.KM.rowJump] at this
        simp only [delta, ite_true, ite_eq_right hxj, sub_zero, mul_one, mul_zero]
        field_simp [(a.atSite_pos (x i)).ne']
      · simp [delta, he, hj]
  simp only [rawGenerator, tiltedFamily, tiltedRates_atSite, LevelTiltKind.rate]
  simp_rw [heach]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The finite killed generator retains losses through both collision and
spatial-box boundaries. -/
def finiteGenerator {n : ℕ} (b : Fin n → Rates) (B : ℕ) :
    Matrix (DetStructures.KM.Chamber n B) (DetStructures.KM.Chamber n B) ℝ :=
  clock b • (chamberStep b B - 1)

theorem natConfig_eq_iff {n B : ℕ} (x y : DetStructures.KM.Chamber n B) :
    DetStructures.KM.natConfig x = DetStructures.KM.natConfig y ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun h i)
  · rintro rfl; rfl

theorem finiteGenerator_apply {n : ℕ} (b : Fin n → Rates) (B : ℕ)
    (x y : DetStructures.KM.Chamber n B) :
    finiteGenerator b B x y = rawGenerator b (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y) := by
  have hd : (delta (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y) : ℝ) =
      if x = y then 1 else 0 := by simp only [delta, natConfig_eq_iff]
  simpa only [finiteGenerator, chamberStep, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, ← hd] using
      scan_generator b (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y)

/-- The literal diagonal similarity relation for the finite killed generators. -/
theorem finiteGenerator_tilt_gauge (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (B : ℕ) :
    finiteGenerator (tiltedFamily a γ hγ) B =
      DetStructures.FiniteIntertwining.gaugeMatrix
        (fun x : DetStructures.KM.Chamber n B => potential a γ (DetStructures.KM.natConfig x))
        (finiteGenerator (fun _ : Fin n => a) B) - (∑ i, γ i) • 1 := by
  ext x y
  simp only [finiteGenerator_apply, DetStructures.FiniteIntertwining.gaugeMatrix,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [rawGenerator_tilt_gauge]
  simp only [delta, natConfig_eq_iff]

end InhomogeneousModels.ConditionedBirth
