module

public import InhomogeneousModels.ConditionedDiscreteProbability
public import DetStructures.Path.BirthGeometry

/-! Actual infinite countable trajectories for Section 8. Each cemetery
transition samples an independent tilted update and applies the exact source
collision test; the cemetery is absorbing. Surviving endpoints are identified
with the checked killed-power gauge, before any asymptotic conditioning. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

instance cemeteryMeasurableSpace (n : ℕ) : MeasurableSpace (Option (W n)) := ⊤
instance cemeteryMeasurableSingletonClass (n : ℕ) : MeasurableSingletonClass (Option (W n)) :=
  ⟨fun _ => trivial⟩

/-- Actual independent row Markov trajectory, with independent scalar updates
at each step. A product-of-whole-particle-path realization is proved separately. -/
def independentMeasure (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : Measure (ℕ → KilledDiscrete.Config n) :=
  DetStructures.Path.trajectoryMeasure (independentMass a kind γ hγ)
    (independentMass_probability a kind γ hγ hp) x

instance independentMeasure_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : IsProbabilityMeasure (independentMeasure a kind γ hγ hp x) := by
  unfold independentMeasure
  infer_instance

/-- Actual infinite killed path law, from genuinely independent scalar
updates with the source's Bernoulli or geometric pathwise killing. -/
def cemeteryMeasure (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) : Measure (ℕ → Option (W n)) :=
  DetStructures.Path.trajectoryMeasure (cemeteryMass a kind γ hγ hp)
    (cemeteryMass_probability a kind γ hγ hp) (some x)

instance cemeteryMeasure_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) : IsProbabilityMeasure (cemeteryMeasure a kind γ hγ hp x) := by
  unfold cemeteryMeasure
  infer_instance

theorem cemeteryPower_none_some (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (y : W n) :
    DetStructures.matrixPower (cemeteryMass a kind γ hγ hp) t none (some y)=0 := by
  induction t with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta]
  | succ t ih =>
    simp only [DetStructures.matrixPower]
    rw [tsum_eq_single none]
    · rw [cemeteryMass_none,DetStructures.delta,ite_eq_left rfl,one_mul,ih]
    · intro z hz
      rw [cemeteryMass_none]
      simp [DetStructures.delta,Ne.symm hz]

theorem cemeteryPower_some (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    DetStructures.matrixPower (cemeteryMass a kind γ hγ hp) t (some x) (some y)=
      kernelPower (fun x y : W n => killedMass a kind γ hγ x.val y.val) t x y := by
  induction t generalizing x with
  | zero =>
    by_cases he : x=y <;> simp [DetStructures.matrixPower,kernelPower,DetStructures.delta,delta,he]
  | succ t ih =>
    simp only [DetStructures.matrixPower,kernelPower,compose]
    rw [← (Option.some_injective (W n)).tsum_eq (by
      intro z hz
      cases z with
      | none =>
        exfalso
        apply hz
        dsimp only
        rw [cemeteryPower_none_some,mul_zero]
      | some z => exact ⟨z,rfl⟩)]
    apply tsum_congr
    intro z
    rw [cemeteryMass_some,ih]

/-- A surviving endpoint of the actual killed trajectory has the exact
algebraic killed-power mass. -/
theorem cemeteryMeasure_endpoint (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((cemeteryMeasure a kind γ hγ hp x) {ω | ω t=some y}).toReal =
      kernelPower (fun x y : W n => killedMass a kind γ hγ x.val y.val) t x y := by
  have h := DetStructures.Path.trajectoryMeasure_fdd_real (cemeteryMass a kind γ hγ hp)
    (cemeteryMass_probability a kind γ hγ hp) (some x) (n := 0)
    (fun _ => t) monotone_const (fun _ => some y)
  have he : DetStructures.Path.FDDEvent (fun _ : Fin 1 => t) (fun _ => some y)=
      {ω : ℕ → Option (W n) | ω t=some y} := by
    ext ω
    simp [DetStructures.Path.FDDEvent]
  rw [he] at h
  simpa only [measureReal_def,Fin.prod_univ_zero,mul_one,cemeteryMeasure,cemeteryPower_some] using h

/-- Section 8's first displayed identity, with the corrected inverse
c-products. It concerns an actual probability law, not a formal determinant. -/
theorem cemeteryMeasure_endpoint_gauge (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((cemeteryMeasure a kind γ hγ hp x) {ω | ω t=some y}).toReal =
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        kernelPower (fun x y : W n => KilledDiscrete.killedMass a kind.step x.val y.val) t x y := by
  rw [cemeteryMeasure_endpoint,killedPower_gauge,multiplier_eq_inverse_c]

/-- Never having entered the collision cemetery up to and including t. -/
def SurvivesThrough {n : ℕ} (t : ℕ) (ω : ℕ → Option (W n)) : Prop :=
  ∀ k, k≤t → ω k≠none

theorem cemeteryMeasure_ae_absorbing (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) :
    ∀ᵐ ω ∂cemeteryMeasure a kind γ hγ hp x, ∀ k l, k≤l → ω k=none → ω l=none := by
  filter_upwards [DetStructures.Path.trajectoryMeasure_ae_transitions (cemeteryMass a kind γ hγ hp)
    (cemeteryMass_probability a kind γ hγ hp) (some x)] with ω hω k l hkl hk
  induction l, hkl using Nat.le_induction with
  | base => exact hk
  | succ l hl ih =>
    by_contra hn
    apply hω l
    rw [ih,cemeteryMass_none]
    simp [DetStructures.delta,Ne.symm hn]

/-- The literal endpoint-and-survival event is the same almost surely as the
some-y terminal event, because collision killing is genuinely absorbing. -/
theorem cemeteryMeasure_surviving_endpoint (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((cemeteryMeasure a kind γ hγ hp x) {ω | SurvivesThrough t ω ∧ ω t=some y}).toReal =
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        kernelPower (fun x y : W n => KilledDiscrete.killedMass a kind.step x.val y.val) t x y := by
  have he : {ω : ℕ → Option (W n) | SurvivesThrough t ω ∧ ω t=some y} =ᵐ[
      cemeteryMeasure a kind γ hγ hp x] {ω | ω t=some y} := by
    filter_upwards [cemeteryMeasure_ae_absorbing a kind γ hγ hp x] with ω hω
    apply propext
    constructor
    · exact And.right
    · intro hy
      refine ⟨?_,hy⟩
      intro k hk hn
      have h := hω k t hk hn
      rw [hy] at h
      cases h
  rw [measure_congr he]
  exact cemeteryMeasure_endpoint_gauge a kind γ hγ hp t x y

end InhomogeneousModels.ConditionedDiscrete
