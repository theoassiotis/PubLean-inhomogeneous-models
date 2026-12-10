module

public import InhomogeneousModels.LevelTiltScalarLaws

/-! Section 8, the discrete Doob gauge before (102). The inverse c-products
follow Proposition 6.3, correcting the printed proof-line multiplier on p.71.
No probability premise is required for these pointwise algebraic identities. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.ConditionedDiscrete

inductive Kind where
  | bernoulli | geometric
  deriving DecidableEq

def Kind.levelKind : Kind → LevelTiltKind
  | .bernoulli => .bernoulli
  | .geometric => .geometric

def Kind.step : Kind → DiscreteStep
  | .bernoulli => .bernoulli 1
  | .geometric => .geometric 1

def Kind.eigenvalue : Kind → ℕ → ℝ → ℝ
  | .bernoulli => LevelTiltKind.bernoulli.eigenvalue
  | .geometric => LevelTiltKind.geometric.eigenvalue

def stepMultiplier : Kind → ℝ → ℝ
  | .bernoulli, γ => γ
  | .geometric, γ => γ⁻¹

def scalar (a : Rates) (kind : Kind) (γ : ℝ) (hγ : kind.levelKind.admissible γ) : ℕ → ℕ → ℝ :=
  KilledDiscrete.mass (tiltedRates kind.levelKind a γ hγ) kind.step

/-- The exact single-particle Doob gauge, Proposition 6.3 at one step. -/
theorem scalar_gauge (a : Rates) (kind : Kind) {γ : ℝ}
    (hγ : kind.levelKind.admissible γ) (x y : ℕ) :
    scalar a kind γ hγ x y = stepMultiplier kind γ *
      (levelEigenfunction kind.levelKind a γ y / levelEigenfunction kind.levelKind a γ x) *
      KilledDiscrete.mass a kind.step x y := by
  cases kind with
  | bernoulli => exact bernoulliMass_tilt a hγ x y
  | geometric => exact geometricMass_tilt a hγ x y

def potential (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ) (x : KilledDiscrete.Config n) : ℝ :=
  ∏ i, levelEigenfunction kind.levelKind a (γ i) (x i)

theorem potential_pos (a : Rates) (kind : Kind) {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x : KilledDiscrete.Config n) :
    0 < potential a kind γ x :=
  Finset.prod_pos (fun i _ => levelEigenfunction_pos kind.levelKind a (hγ i) (x i))

def multiplier (kind : Kind) {n : ℕ} (γ : Fin n → ℝ) (t : ℕ) : ℝ :=
  (∏ i, stepMultiplier kind (γ i))^t

/-- This is precisely ∏ᵢ (c_{t,γᵢ})⁻¹, with the source's c convention. -/
theorem multiplier_eq_inverse_c (kind : Kind) {n : ℕ} (γ : Fin n → ℝ) (t : ℕ) :
    multiplier kind γ t = ∏ i, (kind.eigenvalue t (γ i))⁻¹ := by
  cases kind <;> simp [multiplier,stepMultiplier,Kind.eigenvalue,LevelTiltKind.eigenvalue,
    Finset.prod_pow,Finset.prod_inv_distrib,inv_pow]

def independentMass (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x y : KilledDiscrete.Config n) : ℝ :=
  ∏ i, scalar a kind (γ i) (hγ i) (x i) (y i)

theorem independentMass_gauge (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x y : KilledDiscrete.Config n) :
    independentMass a kind γ hγ x y = multiplier kind γ 1 *
      (potential a kind γ y / potential a kind γ x) * KilledDiscrete.independentMass a kind.step x y := by
  unfold independentMass
  simp_rw [scalar_gauge]
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,multiplier,pow_one,potential,
    KilledDiscrete.independentMass]

/-- The exact source path test: strict integer-time endpoint rows for
Bernoulli; disjoint closed horizontal staircase segments for geometric. -/
def killedMass (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x y : KilledDiscrete.Config n) : ℝ :=
  if KilledDiscrete.SurvivesStep kind.step x y then independentMass a kind γ hγ x y else 0

theorem killedMass_gauge (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x y : KilledDiscrete.Config n) :
    killedMass a kind γ hγ x y = multiplier kind γ 1 *
      (potential a kind γ y / potential a kind γ x) * KilledDiscrete.killedMass a kind.step x y := by
  unfold killedMass KilledDiscrete.killedMass
  by_cases hs : KilledDiscrete.SurvivesStep kind.step x y
  · simp only [hs,ite_true,independentMass_gauge]
  · simp only [hs,ite_false,mul_zero]

/-- Every intermediate eigenfunction cancels along the same killed path
convolution, so no summation interchange is needed. -/
theorem killedPower_gauge (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (t : ℕ) (x y : W n) :
    kernelPower (fun x y : W n => killedMass a kind γ hγ x.val y.val) t x y =
      multiplier kind γ t * (potential a kind γ y.val / potential a kind γ x.val) *
        kernelPower (fun x y : W n => KilledDiscrete.killedMass a kind.step x.val y.val) t x y := by
  have h := kernelPower_doob
    (fun x y : W n => KilledDiscrete.killedMass a kind.step x.val y.val)
    (fun x y : W n => killedMass a kind γ hγ x.val y.val)
    (fun x : W n => potential a kind γ x.val) (fun x => (potential_pos a kind hγ x.val).ne')
    (multiplier kind γ 1) (fun x y => killedMass_gauge a kind γ hγ x.val y.val) t x y
  simpa only [multiplier,pow_one] using h

end InhomogeneousModels.ConditionedDiscrete
