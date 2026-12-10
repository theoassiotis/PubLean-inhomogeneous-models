module

public import InhomogeneousModels.ConditionedDiscretePath
public import InhomogeneousModels.ConditionedDiscreteIndependent

/-! An exponential-moment form of the one-time comparison used in §8.
The moment iteration is on the actual matrix powers of the trajectory law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ENNReal
open Filter Set MeasureTheory

namespace InhomogeneousModels.ConditionedSeparation

open ConditionedDiscrete

/-- Iterating a nonnegative one-step moment bound. -/
theorem ennPower_weight_le {S : Type*} (q : S → S → ℝ≥0∞) (w : S → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x, (∑' y, q x y * w y) ≤ c * w x) (t : ℕ) (x : S) :
    (∑' y, DetStructures.Path.ennPower q t x y * w y) ≤ c ^ t * w x := by
  classical
  induction t generalizing x with
  | zero => simp [DetStructures.Path.ennPower, ite_mul]
  | succ t ih =>
    calc
      _ = ∑' z, q x z * (∑' y, DetStructures.Path.ennPower q t z y * w y) := by
        simp only [DetStructures.Path.ennPower]
        simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
        exact ENNReal.tsum_comm
      _ ≤ ∑' z, q x z * (c ^ t * w z) := ENNReal.tsum_le_tsum (fun z => mul_le_mul_right (ih z) _)
      _ = c ^ t * (∑' z, q x z * w z) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro z
        ac_rfl
      _ ≤ c ^ (t + 1) * w x := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_right (h x) _

/-- Probability bound on an actual time marginal from a nonnegative
weight dominating the bad-event indicator. -/
theorem trajectory_bad_le_of_stepMoment {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (p : S → S → ℝ) (hp : ∀ x, DetStructures.CountingProbability (p x))
    (w : S → ℝ≥0∞) (c : ℝ≥0∞)
    (hstep : ∀ x, (∑' y, ENNReal.ofReal (p x y) * w y) ≤ c * w x)
    (B : Set S) (hw : ∀ y ∈ B, 1 ≤ w y) (x : S) (t : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x {ω | ω t ∈ B} ≤ c ^ t * w x := by
  let K := DetStructures.Path.ennPower (fun x y => ENNReal.ofReal (p x y)) t x
  have he : {ω : ℕ → S | ω t ∈ B} = ⋃ y : B, {ω | ω t = y.val} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨ω t, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [DetStructures.Path.trajectoryMeasure_marginal]
  change (∑' y : B, K y.val) ≤ _
  calc
    _ ≤ ∑' y : B, K y.val * w y.val := ENNReal.tsum_le_tsum (fun y => by
      simpa only [mul_one] using mul_le_mul_right (hw y.val y.property) (K y.val))
    _ ≤ ∑' y : S, K y * w y :=
      ENNReal.tsum_comp_le_tsum_of_injective (f := (Subtype.val : B → S)) Subtype.val_injective
        (fun y => K y * w y)
    _ ≤ _ := ennPower_weight_le _ w c hstep t x

/-- The one-step exponential moment of the actual scalar transition. -/
def stepMoment (p : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ) : ℝ≥0∞ :=
  ∑' y, ENNReal.ofReal (p x y) * ENNReal.ofReal (r ^ y)

/-- The two coordinates ordered as in the source, with no restriction on
their initial ordering. -/
def OrderedAt (t : ℕ) : Set (ℕ → KilledDiscrete.Config 2) := {ω | ω t 0 < ω t 1}

/-- A forward exponential bound on the slower walk and a reciprocal one
on the faster walk give an exponential bound for the wrong ordering. -/
theorem discrete_order_bad_le (a : Rates) (kind : Kind) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    {r c₀ c₁ : ℝ} (hr : 1 ≤ r) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h₀ : ∀ u, stepMoment (scalar a kind (γ 0) (hγ 0)) r u ≤ ENNReal.ofReal (c₀ * r ^ u))
    (h₁ : ∀ u, stepMoment (scalar a kind (γ 1) (hγ 1)) r⁻¹ u ≤ ENNReal.ofReal (c₁ * (r⁻¹) ^ u))
    (x : KilledDiscrete.Config 2) (t : ℕ) :
    (independentMeasure a kind γ hγ hp x).real (OrderedAt t)ᶜ ≤
      (c₀ * c₁) ^ t * (r ^ x 0 * (r⁻¹) ^ x 1) := by
  let B : Set (KilledDiscrete.Config 2) := {y | y 1 ≤ y 0}
  let rs : Fin 2 → ℝ := fun i => if i = 0 then r else r⁻¹
  let w (y : KilledDiscrete.Config 2) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (rs i ^ y i)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hone : (1 : Fin 2) ≠ 0 := by decide
  have hw (y : KilledDiscrete.Config 2) : w y = ENNReal.ofReal (r ^ y 0 * (r⁻¹) ^ y 1) := by
    rw [show w y = ∏ i, ENNReal.ofReal (rs i ^ y i) from rfl, Fin.prod_univ_two]
    simp only [rs, ite_eq_left rfl, ite_eq_right hone]
    rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
  have hb (y : KilledDiscrete.Config 2) (hy : y ∈ B) : 1 ≤ w y := by
    rw [hw, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hy' : y 1 ≤ y 0 := hy
    rw [inv_pow, ← div_eq_mul_inv, one_le_div₀ (pow_pos hr0 _)]
    exact pow_le_pow_right₀ hr hy'
  have hstep (u : KilledDiscrete.Config 2) :
      (∑' v, ENNReal.ofReal (independentMass a kind γ hγ u v) * w v) ≤
        ENNReal.ofReal (c₀ * c₁) * w u := by
    have he (v : KilledDiscrete.Config 2) : ENNReal.ofReal (independentMass a kind γ hγ u v) * w v =
        ∏ i, ENNReal.ofReal (scalar a kind (γ i) (hγ i) (u i) (v i)) *
          ENNReal.ofReal (rs i ^ v i) := by
      rw [independentMass, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i (u i)).1 (v i))]
      exact (Finset.prod_mul_distrib).symm
    simp_rw [he]
    let f (i : Fin 2) (v : ℕ) := ENNReal.ofReal (scalar a kind (γ i) (hγ i) (u i) v) *
      ENNReal.ofReal (rs i ^ v)
    change (∑' v : Fin 2 → ℕ, ∏ i, f i (v i)) ≤ _
    rw [DetStructures.Path.ContinuousFDD.tsum_fin_prod f, Fin.prod_univ_two, hw,
      ENNReal.ofReal_mul hc₀, ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    change stepMoment (scalar a kind (γ 0) (hγ 0)) r (u 0) *
        stepMoment (scalar a kind (γ 1) (hγ 1)) r⁻¹ (u 1) ≤ _
    refine (mul_le_mul' (h₀ _) (h₁ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hc₀, ENNReal.ofReal_mul hc₁]
    ring
  have he : (OrderedAt t)ᶜ = {ω : ℕ → KilledDiscrete.Config 2 | ω t ∈ B} := by
    ext ω
    change (¬ ω t 0 < ω t 1) ↔ ω t 1 ≤ ω t 0
    exact not_lt
  have hE := trajectory_bad_le_of_stepMoment _ (independentMass_probability a kind γ hγ hp)
    w (ENNReal.ofReal (c₀ * c₁)) hstep B hb x t
  rw [← he, hw, ← ENNReal.ofReal_pow (mul_nonneg hc₀ hc₁),
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc₀ hc₁) _)] at hE
  have hE' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  have hnonneg : 0 ≤ (c₀ * c₁) ^ t * (r ^ x 0 * (r⁻¹) ^ x 1) := by positivity
  simpa only [Measure.real, independentMeasure, ENNReal.toReal_ofReal hnonneg] using hE'

/-- The exponential bound implies the strict-order limit (103) on the actual
independent walk law. -/
theorem discrete_order_tendsto_of_stepMoments (a : Rates) (kind : Kind) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    {r c₀ c₁ : ℝ} (hr : 1 ≤ r) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc : c₀ * c₁ < 1)
    (h₀ : ∀ u, stepMoment (scalar a kind (γ 0) (hγ 0)) r u ≤ ENNReal.ofReal (c₀ * r ^ u))
    (h₁ : ∀ u, stepMoment (scalar a kind (γ 1) (hγ 1)) r⁻¹ u ≤ ENNReal.ofReal (c₁ * (r⁻¹) ^ u))
    (x : KilledDiscrete.Config 2) :
    Tendsto (fun t => (independentMeasure a kind γ hγ hp x).real (OrderedAt t)) atTop (𝓝 1) := by
  let μ := independentMeasure a kind γ hγ hp x
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hc₀ hc₁) hc).mul_const
    (r ^ x 0 * (r⁻¹) ^ x 1)
  rw [zero_mul] at hlim
  have hbad : Tendsto (fun t => μ.real (OrderedAt t)ᶜ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (discrete_order_bad_le a kind γ hγ hp hr hc₀ hc₁ h₀ h₁ x) hlim
  have hmeas (t : ℕ) : MeasurableSet (OrderedAt t) := by
    change MeasurableSet ((fun ω : ℕ → KilledDiscrete.Config 2 => ω t) ⁻¹' {y | y 0 < y 1})
    exact (measurable_pi_apply t) ((Set.to_countable _).measurableSet)
  have he (t : ℕ) : μ.real (OrderedAt t) = 1 - μ.real (OrderedAt t)ᶜ := by
    rw [measureReal_compl (hmeas t)]
    have hμ : IsProbabilityMeasure μ := independentMeasure_probability a kind γ hγ hp x
    rw [probReal_univ]
    ring
  simp_rw [show (independentMeasure a kind γ hγ hp x) = μ from rfl, he]
  simpa only [sub_zero] using tendsto_const_nhds.sub hbad

end InhomogeneousModels.ConditionedSeparation
