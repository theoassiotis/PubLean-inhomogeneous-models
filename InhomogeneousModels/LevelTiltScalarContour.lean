module

public import InhomogeneousModels.LevelTiltScalarLaws

@[expose] public section
open scoped BigOperators NNReal
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

theorem kernelPower_coe {S : Type*} [DecidableEq S] (P : S → S → ℝ)
    (n : ℕ) (x y : S) :
    ((kernelPower P n x y : ℝ) : ℂ) = kernelPower (fun u v => (P u v : ℂ)) n x y := by
  induction n generalizing x y with
  | zero => simp only [kernelPower,delta]; split_ifs <;> rfl
  | succ n ih => simp only [kernelPower,compose,Complex.ofReal_tsum,Complex.ofReal_mul,ih]

private theorem toeplitz_one {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (x y : ℕ) :
    toeplitz a C (fun _ => 1) x y = (delta x y : ℂ) := by
  have h := lemma314 a R C hR hC 0 x y
  change toeplitz a C (birthSymbol 0) x y = (birthMass a 0 x y : ℂ) at h
  rw [birthMass_zero] at h
  have hf : birthSymbol 0 = (fun _ : ℂ => 1) := by funext w; simp [birthSymbol]
  rw [hf] at h
  by_cases hxy : x = y <;> simpa only [delta,hxy,ite_true,ite_false,Complex.ofReal_one,Complex.ofReal_zero] using h

/-- Checked scalar composition identifies finite powers with the symbol
powers on the original contour. -/
theorem toeplitz_kernelPower {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (n x y : ℕ) :
    kernelPower (toeplitz a C f) n x y = toeplitz a C (fun w => f w ^ n) x y := by
  induction n generalizing x y with
  | zero => simpa only [kernelPower,pow_zero] using (toeplitz_one (a.spread_nonneg.trans_lt hR) hC x y).symm
  | succ n ih =>
    change compose (toeplitz a C f) (kernelPower (toeplitz a C f) n) x y = _
    have hk : kernelPower (toeplitz a C f) n = toeplitz a C (fun w => f w ^ n) :=
      funext (fun x => funext (fun y => ih x y))
    rw [hk,lemma34 a R C hR hC f (fun w => f w ^ n) hf (hf.pow n)]
    congr 1
    funext w
    ring

/-- Base scalar transition laws equal the literal Section 6.2 symbols.
Only the ORIGINAL geometric contour is restricted to its holomorphic side. -/
theorem levelBaseMass_eq_toeplitz (kind : LevelTiltKind) (a : Rates) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hgeom : kind = .geometric → R ≤ 1) (t : kind.Time) (x y : ℕ) :
    (levelBaseMass kind a t x y : ℂ) = toeplitz a C (kind.symbol t) x y := by
  have hp : 0 < R := a.spread_nonneg.trans_lt hR
  cases kind with
  | pureBirth => exact (lemma314 a R C hp hC t x y).symm
  | bernoulli =>
    have hmass : (fun u v => (bernoulliMass a 1 u v : ℂ)) = toeplitz a C (bernoulliSymbol 1) :=
      funext (fun u => funext (fun v => (lemma312 a R C hp hC 1 u v).symm))
    change ((kernelPower (bernoulliMass a 1) t x y : ℝ) : ℂ) = _
    rw [kernelPower_coe,hmass,toeplitz_kernelPower hR hC (differentiable_bernoulliSymbol 1).differentiableOn]
    rfl
  | geometric =>
    have hR1 : R ≤ 1 := hgeom rfl
    have hmass : (fun u v => (geometricMass a 1 u v : ℂ)) = toeplitz a C (geometricSymbol 1) :=
      funext (fun u => funext (fun v => (lemma313 a R C hp hC 1 zero_le_one (by simpa using hR1) u v).symm))
    change ((kernelPower (geometricMass a 1) t x y : ℝ) : ℂ) = _
    rw [kernelPower_coe,hmass,toeplitz_kernelPower hR hC (differentiableOn_geometricSymbol zero_le_one (by simpa using hR1))]
    rfl

/-- Proposition 6.3 with the source contour operator on the right and the
actual tilted scalar law on the left; no tilted contour is postulated. -/
theorem proposition63 (kind : LevelTiltKind) (a : Rates) {γ R : ℝ} {C : Contour}
    (hγ : kind.admissible γ) (hR : a.spread < R) (hC : RateContour a R C)
    (hgeom : kind = .geometric → R ≤ 1) (t : kind.Time) (x y : ℕ) :
    (levelTiltMass kind a γ hγ t x y : ℂ) = (kind.eigenvalue t γ : ℂ)⁻¹ *
      (p a y (kind.node γ : ℂ)/p a x (kind.node γ : ℂ)) * toeplitz a C (kind.symbol t) x y := by
  rw [proposition63_mass kind a hγ]
  push_cast
  rw [levelEigenfunction_coe_eq_p,levelEigenfunction_coe_eq_p,
    levelBaseMass_eq_toeplitz kind a hR hC hgeom]

private theorem birthSymbol_at_level_node (t : ℝ≥0) (γ : ℝ) :
    birthSymbol t (LevelTiltKind.pureBirth.node γ : ℂ) =
      (LevelTiltKind.pureBirth.eigenvalue t γ : ℂ) := by
  simp only [birthSymbol,LevelTiltKind.node,LevelTiltKind.eigenvalue,Complex.ofReal_neg,neg_mul_neg]
  rw [← Complex.ofReal_mul]
  exact (Complex.ofReal_exp _).symm

private theorem bernoulliSymbol_at_level_node (n : ℕ) (γ : ℝ) :
    (bernoulliSymbol 1 (LevelTiltKind.bernoulli.node γ : ℂ))^n =
      (LevelTiltKind.bernoulli.eigenvalue n γ : ℂ) := by
  simp only [bernoulliSymbol,Complex.ofReal_one,one_mul,LevelTiltKind.node,
    Complex.ofReal_sub,Complex.ofReal_inv,LevelTiltKind.eigenvalue,Complex.ofReal_pow]
  rw [show (1 : ℂ)-(1-(γ : ℂ)⁻¹) = (γ : ℂ)⁻¹ by ring,inv_pow]

/-- Lemma 6.2, with convergence and positivity at the exact source nodes.
Birth and Bernoulli follow Lemma 3.7 for entire symbols; geometric uses the
explicit all-γ Doob mass relation and normalization. -/
theorem lemma62 (kind : LevelTiltKind) (a : Rates) {γ R : ℝ} {C : Contour}
    (hγ : kind.admissible γ) (ha : kind.spatialAdmissible a)
    (hR : a.spread < R) (hC : RateContour a R C)
    (hgeom : kind = .geometric → R ≤ 1) (t : kind.Time) (x : ℕ) :
    0 < levelEigenfunction kind a γ x ∧
    Summable (fun y => ‖toeplitz a C (kind.symbol t) x y * p a y (kind.node γ : ℂ)‖) ∧
    HasSum (fun y => toeplitz a C (kind.symbol t) x y * p a y (kind.node γ : ℂ))
      ((kind.eigenvalue t γ : ℂ) * p a x (kind.node γ : ℂ)) := by
  refine ⟨levelEigenfunction_pos kind a hγ x,?_⟩
  cases kind with
  | pureBirth =>
    have h := lemma37_entire hC (differentiable_birthSymbol t) x (LevelTiltKind.pureBirth.node γ : ℂ)
    simpa only [LevelTiltKind.symbol,birthSymbol_at_level_node] using h
  | bernoulli =>
    have h := lemma37_entire (f := fun w => (bernoulliSymbol 1 w)^t) hC
      ((differentiable_bernoulliSymbol 1).pow t) x (LevelTiltKind.bernoulli.node γ : ℂ)
    simpa only [LevelTiltKind.symbol,bernoulliSymbol_at_level_node] using h
  | geometric =>
    have hs := Complex.ofRealCLM.hasSum (lemma62_mass_hasSum .geometric a hγ ha t x)
    have he (y : ℕ) : toeplitz a C (LevelTiltKind.geometric.symbol t) x y *
        p a y (LevelTiltKind.geometric.node γ : ℂ) =
        Complex.ofRealCLM (levelBaseMass .geometric a t x y * levelEigenfunction .geometric a γ y) := by
      rw [← levelBaseMass_eq_toeplitz .geometric a hR hC hgeom,← levelEigenfunction_coe_eq_p]
      exact Complex.ofReal_mul _ _ |>.symm
    have ht : HasSum (fun y => toeplitz a C (LevelTiltKind.geometric.symbol t) x y *
        p a y (LevelTiltKind.geometric.node γ : ℂ))
        ((LevelTiltKind.geometric.eigenvalue t γ : ℂ) * p a x (LevelTiltKind.geometric.node γ : ℂ)) := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,levelEigenfunction_coe_eq_p] using
        hs.congr_fun he
    exact ⟨ht.summable.norm,ht⟩

/-- The source geometric spread bound supplies a compatible ORIGINAL
contour for every admissible level tilt; no tilted-rate contour is needed. -/
theorem exists_levelTiltContour (kind : LevelTiltKind) (a : Rates)
    (ha : kind.spatialAdmissible a) :
    ∃ (R : ℝ) (C : Contour), a.spread < R ∧ RateContour a R C ∧
      (kind = .geometric → R ≤ 1) := by
  have hex : ∃ R : ℝ, a.spread < R ∧ (kind = .geometric → R ≤ 1) := by
    cases kind with
    | pureBirth => exact ⟨a.spread+1,by linarith,by intro h; cases h⟩
    | bernoulli => exact ⟨a.spread+1,by linarith,by intro h; cases h⟩
    | geometric =>
      change a.spread < 1 at ha
      exact ⟨(a.spread+1)/2,by linarith,by intro _; linarith⟩
  obtain ⟨R,hR,hgeom⟩ := hex
  obtain ⟨C,r,hC,h0,hr,hr',hdist⟩ :=
    exists_newtonContour_at_zero a R (a.spread_nonneg.trans_lt hR)
  exact ⟨R,C,hR,hC,hgeom⟩

/-- Equation (84), the relative tilt between two admissible level parameters.
All denominators are proved positive by the scalar rate/eigenfunction bounds. -/
theorem levelTiltMass_relative (kind : LevelTiltKind) (a : Rates) {γ₁ γ₂ : ℝ}
    (hγ₁ : kind.admissible γ₁) (hγ₂ : kind.admissible γ₂)
    (t : kind.Time) (x y : ℕ) :
    levelTiltMass kind a γ₁ hγ₁ t x y =
      (kind.eigenvalue t γ₂ / kind.eigenvalue t γ₁) *
        (levelEigenfunction kind a γ₁ y * levelEigenfunction kind a γ₂ x /
          (levelEigenfunction kind a γ₂ y * levelEigenfunction kind a γ₁ x)) *
            levelTiltMass kind a γ₂ hγ₂ t x y := by
  rw [proposition63_mass kind a hγ₁,proposition63_mass kind a hγ₂]
  field_simp [(kind.eigenvalue_pos hγ₁ t).ne',(kind.eigenvalue_pos hγ₂ t).ne',
    (levelEigenfunction_pos kind a hγ₁ x).ne',(levelEigenfunction_pos kind a hγ₂ x).ne',
    (levelEigenfunction_pos kind a hγ₂ y).ne']

end InhomogeneousModels
