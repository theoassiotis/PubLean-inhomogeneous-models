module

public import InhomogeneousModels.LevelTiltScalarBirth

@[expose] public section
open scoped BigOperators NNReal
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

theorem kernelPower_nonneg {S : Type*} [DecidableEq S] (P : S → S → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (x y : S) : 0 ≤ kernelPower P n x y := by
  induction n generalizing x with
  | zero => simp only [kernelPower,delta]; split_ifs <;> norm_num
  | succ n ih => exact tsum_nonneg (fun z => mul_nonneg (hP x z) (ih z))

/-- Finite powers of an actual nonnegative normalized scalar law remain
normalized. The product sums are justified by nonnegative summability. -/
theorem kernelPower_hasSum {S : Type*} [DecidableEq S] (P : S → S → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hs : ∀ x, HasSum (P x) 1) (n : ℕ) (x : S) :
    HasSum (kernelPower P n x) 1 := by
  induction n generalizing x with
  | zero =>
    change HasSum (delta x) 1
    apply (hasSum_ite_eq x (1 : ℝ)).congr_fun
    intro y
    by_cases h : x = y
    · subst y; simp [delta]
    · simp [delta,h,Ne.symm h]
  | succ n ih =>
    let F : S × S → ℝ := fun p => P x p.1 * kernelPower P n p.1 p.2
    have hrow (z : S) : HasSum (fun y => F (z,y)) (P x z) := by
      simpa only [F,mul_one] using (ih z).mul_left (P x z)
    have hsumrow : (fun z => ∑' y, F (z,y)) = P x := funext (fun z => (hrow z).tsum_eq)
    have hprod : Summable F := (summable_prod_of_nonneg (fun p =>
      mul_nonneg (hP x p.1) (kernelPower_nonneg P hP n p.1 p.2))).mpr
      ⟨fun z => (hrow z).summable,by
        change Summable (fun z => ∑' y, F (z,y))
        rw [hsumrow]
        exact (hs x).summable⟩
    have hswap : Summable (fun p : S × S => F (p.2,p.1)) :=
      (Equiv.summable_iff (f := F) (Equiv.prodComm S S)).mpr hprod
    have hsum : (∑' y, ∑' z, F (z,y)) = 1 := by
      have hc := Summable.tsum_comm (f := fun z y => F (z, y)) hprod
      rw [hc]
      change (∑' z, (fun z => ∑' y, F (z,y)) z) = 1
      rw [hsumrow]
      exact (hs x).tsum_eq
    have hout := hswap.prod.hasSum
    rw [hsum] at hout
    exact hout

/-- Literal scalar laws for the three unshifted models. -/
def levelBaseMass (kind : LevelTiltKind) (a : Rates) : kind.Time → ℕ → ℕ → ℝ :=
  match kind with
  | .pureBirth => fun t => birthMass a t
  | .bernoulli => fun t => kernelPower (bernoulliMass a 1) t
  | .geometric => fun t => kernelPower (geometricMass a 1) t

def levelTiltMass (kind : LevelTiltKind) (a : Rates) (γ : ℝ) (hγ : kind.admissible γ) :
    kind.Time → ℕ → ℕ → ℝ := levelBaseMass kind (tiltedRates kind a γ hγ)

/-- Proposition 6.3 for all three actual scalar semigroups. The geometric
case has no contour or spread premise for the tilted field. -/
theorem proposition63_mass (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) (t : kind.Time) (x y : ℕ) :
    levelTiltMass kind a γ hγ t x y = (kind.eigenvalue t γ)⁻¹ *
      (levelEigenfunction kind a γ y / levelEigenfunction kind a γ x) * levelBaseMass kind a t x y := by
  cases kind with
  | pureBirth => exact birthMass_tilt a hγ t x y
  | bernoulli => exact bernoulliMass_tilt_power a hγ t x y
  | geometric => exact geometricMass_tilt_power a hγ t x y

/-- The uniformized pure-birth law is nonnegative at nonnegative times. -/
theorem birthMass_nonneg (a : Rates) (t : ℝ≥0) (x y : ℕ) : 0 ≤ birthMass a t x y := by
  have hq : ∀ u v, 0 ≤ (a.atSite u/a.upper) * (delta (u+1) v : ℝ) +
      (1-a.atSite u/a.upper) * delta u v := by
    intro u v
    have hp : 0 ≤ a.atSite u/a.upper := div_nonneg (a.atSite_pos u).le a.upper_pos.le
    have hle : a.atSite u/a.upper ≤ 1 := (div_le_one₀ a.upper_pos).mpr (a.le_upper u)
    have hd (i j : ℕ) : 0 ≤ (delta i j : ℝ) := by unfold delta; split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg hp (hd _ _)) (mul_nonneg (sub_nonneg.mpr hle) (hd _ _))
  unfold birthMass uniformized
  apply tsum_nonneg
  intro k
  apply mul_nonneg
  · have hu := a.upper_pos
    have ht := t.property
    positivity
  · exact kernelPower_nonneg _ hq k x y

/-- Normalization of the actual birth law, obtained from the checked scalar
contour identity and Lemma 3.5. -/
theorem birthMass_hasSum (a : Rates) (t : ℝ≥0) (x : ℕ) : HasSum (birthMass a t x) 1 := by
  obtain ⟨C,r,hC,hzero,hr,hr',hdist⟩ := exists_newtonContour_at_zero a 1 zero_lt_one
  have h := (lemma35 zero_lt_one hC (differentiable_birthSymbol (t : ℝ)).differentiableOn x).2
  have he (y : ℕ) : toeplitz a C (birthSymbol t) x y = (birthMass a t x y : ℂ) :=
    lemma314 a 1 C zero_lt_one hC t x y
  simp only [birthSymbol,mul_zero,Complex.exp_zero] at h
  apply Complex.hasSum_ofReal.mp
  exact h.congr_fun (fun y => (he y).symm)

/-- Actual scalar laws are nonnegative and normalized under exactly the
source Bernoulli spatial bound. Geometric normalization needs no spread bound. -/
theorem levelBaseMass_stochastic (kind : LevelTiltKind) (a : Rates)
    (ha : kind.spatialAdmissible a) (t : kind.Time) (x : ℕ) :
    (∀ y, 0 ≤ levelBaseMass kind a t x y) ∧ HasSum (levelBaseMass kind a t x) 1 := by
  cases kind with
  | pureBirth => exact ⟨birthMass_nonneg a t x,birthMass_hasSum a t x⟩
  | bernoulli =>
    have hbound : BernoulliBound a 1 := by
      refine ⟨zero_le_one,(one_le_inv₀ a.upper_pos).mpr ha⟩
    exact ⟨kernelPower_nonneg _ (KilledDiscrete.bernoulliMass_nonneg a hbound) t x,
      kernelPower_hasSum _ (KilledDiscrete.bernoulliMass_nonneg a hbound)
        (KilledDiscrete.bernoulliMass_hasSum a 1) t x⟩
  | geometric =>
    exact ⟨kernelPower_nonneg _ (KilledDiscrete.geometricMass_nonneg a zero_le_one) t x,
      kernelPower_hasSum _ (KilledDiscrete.geometricMass_nonneg a zero_le_one)
        (KilledDiscrete.geometricMass_hasSum a zero_le_one) t x⟩

theorem LevelTiltKind.eigenvalue_pos (kind : LevelTiltKind) {γ : ℝ}
    (hγ : kind.admissible γ) (t : kind.Time) : 0 < kind.eigenvalue t γ := by
  cases kind with
  | pureBirth => exact Real.exp_pos _
  | bernoulli => exact inv_pos.mpr (pow_pos hγ.1 _)
  | geometric => exact pow_pos (LevelTiltKind.rateScale_pos .geometric hγ) _

/-- Tilted scalar laws remain probabilities. The only spatial condition is
the ORIGINAL Bernoulli bound; geometric tilted spread is unrestricted. -/
theorem levelTiltMass_stochastic (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) (ha : kind.spatialAdmissible a) (t : kind.Time) (x : ℕ) :
    (∀ y, 0 ≤ levelTiltMass kind a γ hγ t x y) ∧ HasSum (levelTiltMass kind a γ hγ t x) 1 := by
  cases kind with
  | pureBirth => exact ⟨birthMass_nonneg _ t x,birthMass_hasSum _ t x⟩
  | bernoulli =>
    have hb := tiltedRates_bernoulli_admissible a hγ ha
    exact ⟨kernelPower_nonneg _ (KilledDiscrete.bernoulliMass_nonneg _ hb) t x,
      kernelPower_hasSum _ (KilledDiscrete.bernoulliMass_nonneg _ hb)
        (KilledDiscrete.bernoulliMass_hasSum _ 1) t x⟩
  | geometric =>
    exact ⟨kernelPower_nonneg _ (KilledDiscrete.geometricMass_nonneg _ zero_le_one) t x,
      kernelPower_hasSum _ (KilledDiscrete.geometricMass_nonneg _ zero_le_one)
        (KilledDiscrete.geometricMass_hasSum _ zero_le_one) t x⟩

/-- Lemma 6.2 for the actual scalar mass laws. In particular the geometric
argument is elementary at every admissible γ, as prescribed by the source. -/
theorem lemma62_mass_hasSum (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) (ha : kind.spatialAdmissible a) (t : kind.Time) (x : ℕ) :
    HasSum (fun y => levelBaseMass kind a t x y * levelEigenfunction kind a γ y)
      (kind.eigenvalue t γ * levelEigenfunction kind a γ x) := by
  have hs := (levelTiltMass_stochastic kind a hγ ha t x).2.mul_left
    (kind.eigenvalue t γ * levelEigenfunction kind a γ x)
  simp only [mul_one] at hs
  apply hs.congr_fun
  intro y
  rw [proposition63_mass kind a hγ]
  field_simp [(kind.eigenvalue_pos hγ t).ne',(levelEigenfunction_pos kind a hγ x).ne']

end InhomogeneousModels
