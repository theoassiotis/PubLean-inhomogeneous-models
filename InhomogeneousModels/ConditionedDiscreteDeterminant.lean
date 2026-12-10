module

public import InhomogeneousModels.ConditionedDiscreteDeterminantAlgebra

/-! The scalar-time determinant underlying the first display of §8, p.71.
The one-strip Bernoulli/geometric LGV formulas are propagated by exact finite
Cauchy–Binet. The actual probability theorem needs only genuine scalar
stochasticity, not any spatial spread or contour bound. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

/-- Literal unshifted scalar t-step mass. -/
def baseTimeMass (a : Rates) (kind : Kind) (t : ℕ) : ℕ → ℕ → ℝ :=
  kernelPower (KilledDiscrete.mass a kind.step) t

                                                                          
                                                                     
theorem kernelPower_eq_matrixPower {S : Type*} [DecidableEq S] (p : S → S → ℝ)
    (t : ℕ) (x y : S) : kernelPower p t x y=DetStructures.matrixPower p t x y := by
  induction t generalizing x with
  | zero => by_cases he : x=y <;> simp [kernelPower,DetStructures.matrixPower,delta,DetStructures.delta,he]
  | succ t ih => simp only [kernelPower,compose,DetStructures.matrixPower,ih]

/-- Exact actual one-body time gauge, Proposition 6.3: Bernoulli multiplier
γ^t and geometric multiplier γ^(-t), without any spatial spread condition. -/
theorem scalarPower_gauge (a : Rates) (kind : Kind) {γ : ℝ}
    (hγ : kind.levelKind.admissible γ) (t x y : ℕ) :
    kernelPower (scalar a kind γ hγ) t x y=(kind.eigenvalue t γ)⁻¹ *
      (levelEigenfunction kind.levelKind a γ y/levelEigenfunction kind.levelKind a γ x) *
      baseTimeMass a kind t x y := by
  cases kind with
  | bernoulli => exact bernoulliMass_tilt_power a hγ t x y
  | geometric => exact geometricMass_tilt_power a hγ t x y

theorem scalarMatrixPower_gauge (a : Rates) (kind : Kind) {γ : ℝ}
    (hγ : kind.levelKind.admissible γ) (t x y : ℕ) :
    DetStructures.matrixPower (scalar a kind γ hγ) t x y=(kind.eigenvalue t γ)⁻¹ *
      (levelEigenfunction kind.levelKind a γ y/levelEigenfunction kind.levelKind a γ x) *
      DetStructures.matrixPower (KilledDiscrete.mass a kind.step) t x y := by
  rw [← kernelPower_eq_matrixPower,← kernelPower_eq_matrixPower]
  exact scalarPower_gauge a kind hγ t x y

theorem baseMass_upperTriangular (a : Rates) (kind : Kind) :
    Determinant.UpperTriangular (KilledDiscrete.mass a kind.step) := by
  intro x y hy
  cases kind with
  | bernoulli =>
    by_contra hn
    have h := KilledDiscrete.bernoulliMass_support a 1 x y hn
    omega
  | geometric => simp [Kind.step,KilledDiscrete.mass,geometricMass,Nat.not_le_of_lt hy]

                                                                        
                                                                   
theorem baseKilled_eq_minor (a : Rates) (kind : Kind) {n : ℕ} (x y : W n) :
    KilledDiscrete.killedMass a kind.step x.val y.val=
      Determinant.minor (KilledDiscrete.mass a kind.step) x y := by
  cases kind with
  | bernoulli =>
    have h := KilledDiscrete.det_bernoulliMass a 1 x y
    have hm : (Matrix.of fun i j => bernoulliMass a 1 (x.val i) (y.val j))=
        (fun i j => bernoulliMass a 1 (x.val i) (y.val j)) := by
      ext i j
      rfl
    rw [hm] at h
    simpa only [Kind.step,Determinant.minor,KilledDiscrete.killedMass,KilledDiscrete.SurvivesStep,
      x.property,y.property,and_self,ite_true,KilledDiscrete.independentMass,KilledDiscrete.mass] using h.symm
  | geometric => exact (KilledDiscrete.det_geometricMass a zero_le_one x y).symm

/-- Identical-base killed time powers are exactly determinants of actual
one-particle time powers. There is no spread or probability premise. -/
theorem baseKilledPower_eq_det (a : Rates) (kind : Kind) {n : ℕ} (t : ℕ) (x y : W n) :
    kernelPower (fun z w : W n => KilledDiscrete.killedMass a kind.step z.val w.val) t x y=
      Matrix.det (Matrix.of (fun i j => baseTimeMass a kind t (x.val i) (y.val j))) := by
  have he : (fun z w : W n => KilledDiscrete.killedMass a kind.step z.val w.val)=
      Determinant.minor (KilledDiscrete.mass a kind.step) :=
    funext (fun z => funext (fun w => baseKilled_eq_minor a kind z w))
  rw [he]
  exact Determinant.power_minor _ (baseMass_upperTriangular a kind) t x y

/-- The source's killed LGV/Doob formula on the actual independent row path
law, including the corrected inverse c-products from Proposition 6.3. -/
theorem independentMeasure_nonintersection_det (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (x y : W n) :
    ((independentMeasure a kind γ hγ hp x.val) (NonintersectionEvent kind t y.val)).toReal=
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        Matrix.det (Matrix.of (fun i j => baseTimeMass a kind t (x.val i) (y.val j))) := by
  rw [independentMeasure_nonintersection_gauge,baseKilledPower_eq_det]

/-- The same determinant identity on the literal product of complete scalar
particle paths, preserving the particle-specific parameter order. -/
theorem particlePathProduct_nonintersection_det (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (x y : W n) :
    ((particlePathProduct a kind γ hγ hp x.val)
      (pathRows ⁻¹' NonintersectionEvent kind t y.val)).toReal=
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        Matrix.det (Matrix.of (fun i j => baseTimeMass a kind t (x.val i) (y.val j))) := by
  rw [particlePathProduct_nonintersection_gauge,baseKilledPower_eq_det]

/-- An independently constructed killed trajectory has the same determinant
surviving endpoint law. -/
theorem cemeteryMeasure_endpoint_det (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (x y : W n) :
    ((cemeteryMeasure a kind γ hγ hp x) {ω | ω t=some y}).toReal=
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        Matrix.det (Matrix.of (fun i j => baseTimeMass a kind t (x.val i) (y.val j))) := by
  rw [cemeteryMeasure_endpoint_gauge,baseKilledPower_eq_det]

end InhomogeneousModels.ConditionedDiscrete
