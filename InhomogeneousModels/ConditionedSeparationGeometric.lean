module

public import InhomogeneousModels.ConditionedSeparationCore

/-! The geometric case of (103). The comparison uses each site's actual
continuation probability and the two homogeneous endpoint parameters. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory

namespace InhomogeneousModels.ConditionedSeparation

open ConditionedDiscrete

/-- Single-site continuation probability for unit-parameter geometric jumps. -/
def geometricPass (p : ℝ) : ℝ := p / (1 + p)

/-- The homogeneous geometric generating function at an exponential argument. -/
def geometricMoment (p r : ℝ) : ℝ := (1 - p) / (1 - p * r)

private theorem geometricPass_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ geometricPass p :=
  div_nonneg hp (by positivity)

private theorem geometricPass_lt_one {p : ℝ} (hp : 0 ≤ p) : geometricPass p < 1 :=
  (div_lt_one (by positivity : 0 < 1 + p)).mpr (by linarith)

private theorem geometricPass_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    geometricPass p ≤ geometricPass q := by
  have hq := hp.trans hpq
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + p) (by positivity : 0 < 1 + q)).mpr
  nlinarith

private theorem geometricPass_strictMono {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    geometricPass p < geometricPass q := by
  have hq := hp.trans hpq.le
  apply (div_lt_div_iff₀ (by positivity : 0 < 1 + p) (by positivity : 0 < 1 + q)).mpr
  nlinarith

private theorem geometricMass_diag (b : Rates) (x : ℕ) :
    geometricMass b 1 x x = 1 - geometricPass (b.atSite x) := by
  have hden : 0 < 1 + b.atSite x := by have := b.atSite_pos x; positivity
  simp only [geometricMass, le_refl, ite_true, geometricTail, Finset.Ico_self,
    Finset.prod_empty, one_mul, geometricPass]
  field_simp [hden.ne']
  ring

private theorem geometricMass_cons (b : Rates) (x k : ℕ) :
    geometricMass b 1 x (x + (k + 1)) =
      geometricPass (b.atSite x) * geometricMass b 1 (x + 1) ((x + 1) + k) := by
  have he : x + (k + 1) = (x + 1) + k := by omega
  rw [he]
  simp only [geometricMass, show x ≤ (x + 1) + k by omega,
    show x + 1 ≤ (x + 1) + k by omega, ite_true, geometricTail]
  rw [Finset.prod_eq_prod_Ico_succ_bot (show x < (x + 1) + k by omega)]
  simp only [geometricPass, one_mul, mul_div_assoc]

/-- The actual geometric exponential moment is bounded by any uniform
supersolution of the one-site continuation recursion. -/
theorem stepMoment_geometric_le (b : Rates) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hcmp : ∀ x, 1 - geometricPass (b.atSite x) + geometricPass (b.atSite x) * r * B ≤ B)
    (x : ℕ) : stepMoment (geometricMass b 1) r x ≤ ENNReal.ofReal (B * r ^ x) := by
  have hcoef (x k : ℕ) : 0 ≤ geometricMass b 1 x (x + k) * r ^ (x + k) :=
    mul_nonneg (KilledDiscrete.geometricMass_nonneg b zero_le_one _ _) (pow_nonneg hr _)
  have hsum (m x : ℕ) : ∑ k ∈ Finset.range m, geometricMass b 1 x (x + k) * r ^ (x + k) ≤
      B * r ^ x := by
    induction m generalizing x with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, geometricMass_diag, geometricMass_cons]
      have he : (∑ k ∈ Finset.range m,
          (geometricPass (b.atSite x) * geometricMass b 1 (x + 1) ((x + 1) + k)) * r ^ (x + (k + 1))) =
          geometricPass (b.atSite x) *
            ∑ k ∈ Finset.range m, geometricMass b 1 (x + 1) ((x + 1) + k) * r ^ ((x + 1) + k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [show x+(k+1)=(x+1)+k by omega, mul_assoc]
      rw [he]
      have hp := geometricPass_nonneg (b.atSite_pos x).le
      calc
        _ ≤ geometricPass (b.atSite x) * (B * r ^ (x + 1)) +
            (1 - geometricPass (b.atSite x)) * r ^ x :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih (x + 1)) hp) _
        _ = (1 - geometricPass (b.atSite x) + geometricPass (b.atSite x) * r * B) * r ^ x := by
          rw [pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcmp x) (pow_nonneg hr _)
  let f (y : ℕ) := ENNReal.ofReal (geometricMass b 1 x y) * ENNReal.ofReal (r ^ y)
  have hz : (∑ y ∈ Finset.range x, f y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hxy : ¬ x ≤ y := Nat.not_le.mpr (Finset.mem_range.mp hy)
    simp [f, geometricMass, hxy]
  change (∑' y, f y) ≤ _
  rw [ENNReal.tsum_eq_iSup_nat' (f := f) (tendsto_add_atTop_nat x)]
  apply iSup_le
  intro m
  rw [Nat.add_comm m x, Finset.sum_range_add f x m, hz, zero_add]
  have he : (∑ k ∈ Finset.range m, f (x + k)) =
      ENNReal.ofReal (∑ k ∈ Finset.range m, geometricMass b 1 x (x + k) * r ^ (x + k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hcoef x k)]
    apply Finset.sum_congr rfl
    intro k _
    exact (ENNReal.ofReal_mul (KilledDiscrete.geometricMass_nonneg b zero_le_one _ _)).symm
  rw [he]
  exact ENNReal.ofReal_le_ofReal (hsum m x)

private theorem geometricMoment_nonneg {p r : ℝ} (hp : p ≤ 1) (hpr : p * r < 1) :
    0 ≤ geometricMoment p r := div_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr hpr).le

private theorem geometricMoment_fixed {p r : ℝ} (hpr : p * r < 1) :
    1 - p + p * r * geometricMoment p r = geometricMoment p r := by
  unfold geometricMoment
  field_simp [(sub_pos.mpr hpr).ne']
  ring

private theorem geometricMoment_cmp_upper {s p r : ℝ} (hsp : s ≤ p) (hr : 1 ≤ r)
    (hpr : p * r < 1) : 1 - s + s * r * geometricMoment p r ≤ geometricMoment p r := by
  have hsign : 0 ≤ r * geometricMoment p r - 1 := by
    rw [sub_nonneg, geometricMoment, ← mul_div_assoc,
      le_div_iff₀ (sub_pos.mpr hpr)]
    nlinarith
  calc
    _ ≤ 1 - p + p * r * geometricMoment p r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsp) hsign]
    _ = _ := geometricMoment_fixed hpr

private theorem geometricMoment_cmp_lower {s p r : ℝ} (hps : p ≤ s) (hr : r ≤ 1)
    (hpr : p * r < 1) : 1 - s + s * r * geometricMoment p r ≤ geometricMoment p r := by
  have hsign : 0 ≤ 1 - r * geometricMoment p r := by
    rw [sub_nonneg, geometricMoment, ← mul_div_assoc,
      div_le_iff₀ (sub_pos.mpr hpr)]
    nlinarith
  calc
    _ ≤ 1 - p + p * r * geometricMoment p r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hps) hsign]
    _ = _ := geometricMoment_fixed hpr

/-- For strictly ordered homogeneous geometric drifts the reciprocal
one-step moment product is strictly below one. -/
theorem geometricMoment_separation {p q : ℝ} (hp : 0 ≤ p) (hq : q < 1) (hpq : p < q) :
    ∃ r : ℝ, 1 < r ∧ p * r < 1 ∧ q * r⁻¹ < 1 ∧
      geometricMoment p r * geometricMoment q r⁻¹ < 1 := by
  let e := (q - p) / 2
  let r := 1 + e
  have he : 0 < e := by dsimp [e]; linarith
  have hr : 1 < r := by dsimp [r]; linarith
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hq₀ := hp.trans hpq.le
  have hprq : p * r < q := by
    have hpe := mul_le_mul_of_nonneg_right ((hpq.trans hq).le) he.le
    dsimp [r, e] at hpe ⊢
    nlinarith
  have hpr : p * r < 1 := hprq.trans hq
  have hri : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr.le
  have hqr : q * r⁻¹ < 1 := (mul_le_of_le_one_right hq₀ hri).trans_lt hq
  have hab : p < q * r⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hr₀]
    exact hprq
  refine ⟨r, hr, hpr, hqr, ?_⟩
  rw [geometricMoment, geometricMoment, div_mul_div_comm, div_lt_one (mul_pos (sub_pos.mpr hpr) (sub_pos.mpr hqr))]
  have hdiff : (1 - p * r) * (1 - q * r⁻¹) - (1-p) * (1-q) =
      (r-1) * (q*r⁻¹ - p) := by
    field_simp [hr₀.ne']
    ring
  linarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hab)]

/-- Geometric separation (103) under exactly the source gap (18). -/
theorem geometric_order_tendsto (a : Rates) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, Kind.geometric.levelKind.admissible (γ i))
    (hgap : (1 + a.upper) / (1 + a.lower) < γ 1 / γ 0)
    (x : KilledDiscrete.Config 2) :
    Tendsto (fun t => (independentMeasure a .geometric γ hγ
      (geometric_scalarProbability a γ hγ) x).real (OrderedAt t)) atTop (𝓝 1) := by
  let hi := γ 0 * (1 + a.upper) - 1
  let lo := γ 1 * (1 + a.lower) - 1
  have hγ₀ : 1 ≤ γ 0 := hγ 0
  have hγ₁ : 1 ≤ γ 1 := hγ 1
  have hhi : 0 ≤ hi := by
    have hau := (a.atSite_pos 0).trans_le (a.le_upper 0)
    dsimp [hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ₀) hau.le]
  have hhil : hi < lo := by
    have hl : 0 < 1 + a.lower := add_pos zero_lt_one a.lowerPositive
    have hg : 0 < γ 0 := zero_lt_one.trans_le hγ₀
    have h := (div_lt_div_iff₀ hl hg).mp hgap
    dsimp [hi, lo]
    nlinarith
  let p := geometricPass hi
  let q := geometricPass lo
  have hp₀ : 0 ≤ p := geometricPass_nonneg hhi
  have hq₁ : q < 1 := geometricPass_lt_one (hhi.trans hhil.le)
  have hpq : p < q := geometricPass_strictMono hhi hhil
  obtain ⟨r, hr, hpr, hqr, hprod⟩ := geometricMoment_separation hp₀ hq₁ hpq
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hpM := geometricMoment_nonneg (hpq.le.trans hq₁.le) hpr
  have hqM := geometricMoment_nonneg hq₁.le hqr
  refine discrete_order_tendsto_of_stepMoments a .geometric γ hγ (geometric_scalarProbability a γ hγ)
    hr.le hpM hqM hprod ?_ ?_ x
  · intro y
    let b := tiltedRates .geometric a (γ 0) (hγ 0)
    change stepMoment (geometricMass b 1) r y ≤ _
    refine stepMoment_geometric_le b hr₀.le hpM ?_ y
    intro k
    have hb : b.atSite k ≤ hi := by
      change γ 0 * (1 + a.atSite k) - 1 ≤ _
      dsimp [hi]
      nlinarith [mul_le_mul_of_nonneg_left (a.le_upper k) (zero_le_one.trans hγ₀)]
    exact geometricMoment_cmp_upper (geometricPass_mono (b.atSite_pos k).le hb) hr.le hpr
  · intro y
    let b := tiltedRates .geometric a (γ 1) (hγ 1)
    change stepMoment (geometricMass b 1) r⁻¹ y ≤ _
    refine stepMoment_geometric_le b (inv_nonneg.mpr hr₀.le) hqM ?_ y
    intro k
    have hb : lo ≤ b.atSite k := by
      change _ ≤ γ 1 * (1 + a.atSite k) - 1
      dsimp [lo]
      nlinarith [mul_le_mul_of_nonneg_left (a.lower_le k) (zero_le_one.trans hγ₁)]
    exact geometricMoment_cmp_lower (geometricPass_mono (hhi.trans hhil.le) hb)
      ((inv_le_one₀ hr₀).mpr hr.le) hqr

end InhomogeneousModels.ConditionedSeparation
