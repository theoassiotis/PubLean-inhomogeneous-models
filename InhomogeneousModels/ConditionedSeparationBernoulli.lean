module

public import InhomogeneousModels.ConditionedSeparationCore

/-! The Bernoulli case of (103), with the literal inequality (17) and the
source premise that the scalar transitions are genuine probabilities. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory

namespace InhomogeneousModels.ConditionedSeparation

open ConditionedDiscrete

/-- Even one genuine source tilted Bernoulli walk forces the spatial
upper bound. -/
theorem bernoulli_upper_le_one_of_scalarProbability (a : Rates) {γ : ℝ}
    (hγ : Kind.bernoulli.levelKind.admissible γ)
    (hp : ∀ x, DetStructures.CountingProbability (scalar a .bernoulli γ hγ x)) : a.upper ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro u ⟨x, rfl⟩
  have hstay := (hp x).1 x
  change 0 ≤ bernoulliMass (tiltedRates .bernoulli a γ hγ) 1 x x at hstay
  have hzero : γ * a.atSite x ≤ γ * 1 := by
    simp [bernoulliMass, LevelTiltKind.rate] at hstay
    linarith
  exact (mul_le_mul_iff_right₀ hγ.1).mp hzero

/-- The source Bernoulli transition premise implies the spatial bound,
including the endpoint of the genuine transition domain. -/
theorem bernoulli_upper_le_one_of_probability (a : Rates) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, Kind.bernoulli.levelKind.admissible (γ i))
    (hp : ScalarProbability a .bernoulli γ hγ) : a.upper ≤ 1 :=
  bernoulli_upper_le_one_of_scalarProbability a (hγ 0) (hp 0)

/-- Cross-multiplying (17) is valid on the genuine Bernoulli domain.
The strict condition itself rules out the endpoint `1-a.lower=0`. -/
theorem bernoulli_gap_of_source (a : Rates) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, Kind.bernoulli.levelKind.admissible (γ i)) (ha : a.upper ≤ 1)
    (hgap : γ 1 / γ 0 < (1 - a.upper) / (1 - a.lower)) :
    a.lower < 1 ∧ γ 0 * a.upper + 1 - γ 0 < γ 1 * a.lower + 1 - γ 1 := by
  have hl₀ : a.lower ≤ 1 := ((a.lower_le 0).trans (a.le_upper 0)).trans ha
  have hn : a.lower ≠ 1 := by
    intro hn
    rw [hn, sub_self, div_zero] at hgap
    exact (not_lt_of_ge (div_pos (hγ 1).1 (hγ 0).1).le) hgap
  have hlo : a.lower < 1 := lt_of_le_of_ne hl₀ hn
  refine ⟨hlo, ?_⟩
  have h := (div_lt_div_iff₀ (hγ 0).1 (sub_pos.mpr hlo)).mp hgap
  nlinarith

/-- The homogeneous Bernoulli one-step generating polynomial. -/
def bernoulliMoment (p r : ℝ) : ℝ := 1 - p + p * r

private theorem bernoulliMoment_nonneg {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r) :
    0 ≤ bernoulliMoment p r := add_nonneg (sub_nonneg.mpr hp₁) (mul_nonneg hp hr)

/-- Exact single-step moment at the actual site-dependent Bernoulli rate. -/
theorem stepMoment_bernoulli (b : Rates) {r : ℝ} (hr : 0 ≤ r) (x : ℕ)
    (hx : b.atSite x ≤ 1) : stepMoment (bernoulliMass b 1) r x =
      ENNReal.ofReal (bernoulliMoment (b.atSite x) r * r ^ x) := by
  have hxs : x ≠ x + 1 := by omega
  have hp := (b.atSite_pos x).le
  have h₀ := sub_nonneg.mpr hx
  unfold stepMoment
  rw [tsum_eq_sum (s := ({x, x + 1} : Finset ℕ))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hxs), Finset.sum_singleton]
    simp only [bernoulliMass, ite_eq_right hxs, eq_self, ite_true, one_mul]
    rw [← ENNReal.ofReal_mul h₀, ← ENNReal.ofReal_mul hp,
      ← ENNReal.ofReal_add (mul_nonneg h₀ (pow_nonneg hr _)) (mul_nonneg hp (pow_nonneg hr _))]
    congr 1
    unfold bernoulliMoment
    rw [pow_succ]
    ring
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [bernoulliMass, hy.1, hy.2]

/-- A strict gap between homogeneous Bernoulli drifts gives a contracting
pair of reciprocal moments. -/
theorem bernoulliMoment_separation {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p < q) :
    ∃ r : ℝ, 1 < r ∧ bernoulliMoment p r * bernoulliMoment q r⁻¹ < 1 := by
  let ε := (q - p) / 2
  let r := 1 + ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hr : 1 < r := by dsimp [r]; linarith
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hs : p * (1-q) ≤ 1 := by
    calc
      _ ≤ 1 * (1-q) := mul_le_mul_of_nonneg_right (hpq.le.trans hq) (sub_nonneg.mpr hq)
      _ ≤ 1 := by linarith [hp.trans hpq.le]
  have hi : p - q + ε * (p * (1-q)) < 0 := by
    have h := mul_le_mul_of_nonneg_left hs hε.le
    dsimp [ε] at h ⊢
    linarith
  have he : (bernoulliMoment p r * bernoulliMoment q r⁻¹) * r =
      r + ε * (p - q + ε * (p * (1-q))) := by
    unfold bernoulliMoment
    field_simp [hr₀.ne']
    dsimp only [r]
    ring
  refine ⟨r, hr, (mul_lt_mul_iff_left₀ hr₀).mp ?_⟩
  rw [he, one_mul]
  linarith [mul_neg_of_pos_of_neg hε hi]

/-- Bernoulli separation (103) from the source parameter condition (17),
under the literal stochasticity premise of Theorem 2.28. -/
theorem bernoulli_order_tendsto (a : Rates) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, Kind.bernoulli.levelKind.admissible (γ i))
    (hp : ScalarProbability a .bernoulli γ hγ)
    (hgap : γ 1 / γ 0 < (1 - a.upper) / (1 - a.lower)) (x : KilledDiscrete.Config 2) :
    Tendsto (fun t => (independentMeasure a .bernoulli γ hγ hp x).real (OrderedAt t)) atTop (𝓝 1) := by
  have ha := bernoulli_upper_le_one_of_probability a γ hγ hp
  have hgap' := (bernoulli_gap_of_source a γ hγ ha hgap).2
  let p := γ 0 * a.upper + 1 - γ 0
  let q := γ 1 * a.lower + 1 - γ 1
  have hp₀ : 0 ≤ p := by
    have hu := (a.atSite_pos 0).trans_le (a.le_upper 0)
    dsimp [p]
    linarith [mul_nonneg (hγ 0).1.le hu.le, (hγ 0).2]
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    have hl := ((a.lower_le 0).trans (a.le_upper 0)).trans ha
    linarith [mul_le_mul_of_nonneg_left hl (hγ 1).1.le]
  have hpq : p < q := hgap'
  obtain ⟨r, hr, hrpq⟩ := bernoulliMoment_separation hp₀ hq₁ hpq
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hpM := bernoulliMoment_nonneg hp₀ (hpq.le.trans hq₁) hr₀.le
  have hqM := bernoulliMoment_nonneg (hp₀.trans hpq.le) hq₁ (inv_nonneg.mpr hr₀.le)
  refine discrete_order_tendsto_of_stepMoments a .bernoulli γ hγ hp hr.le hpM hqM hrpq ?_ ?_ x
  · intro y
    let b := tiltedRates .bernoulli a (γ 0) (hγ 0)
    change stepMoment (bernoulliMass b 1) r y ≤ _
    have hy : b.atSite y ≤ p := by
      change γ 0 * a.atSite y + 1 - γ 0 ≤ _
      dsimp [p]
      linarith [mul_le_mul_of_nonneg_left (a.le_upper y) (hγ 0).1.le]
    rw [stepMoment_bernoulli b hr₀.le y (hy.trans (hpq.le.trans hq₁))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀.le _)
    unfold bernoulliMoment
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hr.le)]
  · intro y
    let b := tiltedRates .bernoulli a (γ 1) (hγ 1)
    change stepMoment (bernoulliMass b 1) r⁻¹ y ≤ _
    have hy : q ≤ b.atSite y := by
      change _ ≤ γ 1 * a.atSite y + 1 - γ 1
      dsimp [q]
      linarith [mul_le_mul_of_nonneg_left (a.lower_le y) (hγ 1).1.le]
    have hy₁ : b.atSite y ≤ 1 := by
      change γ 1 * a.atSite y + 1 - γ 1 ≤ 1
      linarith [mul_le_mul_of_nonneg_left ((a.le_upper y).trans ha) (hγ 1).1.le]
    rw [stepMoment_bernoulli b (inv_nonneg.mpr hr₀.le) y hy₁]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr hr₀.le) _)
    unfold bernoulliMoment
    have hr₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hr₁)]

end InhomogeneousModels.ConditionedSeparation
