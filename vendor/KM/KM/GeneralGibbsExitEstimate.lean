module
public import KM.GeneralGibbsBoundedPaths
public import DetStructures.Path.Survival
public import Mathlib.Probability.Distributions.Poisson.Basic
public import KM.GeneralGibbsPoissonMoment

/-! A finite-clock Lyapunov estimate for competing safety exits. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal
namespace KM.GeneralGibbs.ExitEstimate
open DetStructures
variable {L : Lattice} {A : Layout} {d : ℕ}

def action (E : BoundedArrayRates L A d) (f : LegalState L A d → ℝ)
    (a : LegalState L A d) : ℝ :=
  (1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock) * f a +
    ∑ c : Clock d, clockRate A E.rates a.val c / E.clock * f (legalMove a c)

theorem action_mono (E : BoundedArrayRates L A d) {f g : LegalState L A d → ℝ}
    (h : ∀ z, f z ≤ g z) (a : LegalState L A d) : action E f a ≤ action E g a := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h a)
      (sub_nonneg.mpr ((div_le_one E.clock_pos).mpr (E.total_le a)))
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _)
      (div_nonneg (E.nonnegative a c) E.clock_pos.le)

theorem action_const (E : BoundedArrayRates L A d) (v : ℝ) (a : LegalState L A d) :
    action E (fun _ => v) a = v := by
  simp only [action, ← Finset.sum_mul, ← Finset.sum_div]
  ring_nf

theorem action_add (E : BoundedArrayRates L A d) (f g : LegalState L A d → ℝ)
    (a : LegalState L A d) :
    action E (fun z => f z + g z) a = action E f a + action E g a := by
  simp only [action, mul_add, Finset.sum_add_distrib]
  ring_nf

theorem action_div (E : BoundedArrayRates L A d) (f : LegalState L A d → ℝ)
    (v : ℝ) (a : LegalState L A d) :
    action E (fun z => f z / v) a = action E f a / v := by
  unfold action
  rw [add_div]
  congr 1
  · ring_nf
  · calc
      _ = ∑ c : Clock d, (clockRate A E.rates a.val c / E.clock * f (legalMove a c)) / v := by
        apply Finset.sum_congr rfl
        intro c hc
        ring_nf
      _ = _ := (Finset.sum_div ..).symm

theorem action_generator (E : BoundedArrayRates L A d) (f : LegalState L A d → ℝ)
    (a : LegalState L A d) : action E f a = f a +
      (∑ c : Clock d, clockRate A E.rates a.val c * (f (legalMove a c) - f a)) / E.clock := by
  have hs : (∑ c : Clock d, clockRate A E.rates a.val c / E.clock * f (legalMove a c)) =
      (∑ c : Clock d, clockRate A E.rates a.val c * f (legalMove a c)) / E.clock := by
    simp_rw [div_mul_eq_mul_div]
    exact (Finset.sum_div ..).symm
  rw [action, hs]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring_nf

def survivalRec (E : BoundedArrayRates L A d) (S : LegalState L A d → Prop) :
    ℕ → LegalState L A d → ℝ
  | 0, a => if S a then 1 else 0
  | n + 1, a => if S a then action E (survivalRec E S n) a else 0

theorem survivalRec_bounds (E : BoundedArrayRates L A d) (S : LegalState L A d → Prop)
    (n : ℕ) (a : LegalState L A d) : 0 ≤ survivalRec E S n a ∧ survivalRec E S n a ≤ 1 := by
  induction n generalizing a with
  | zero => simp only [survivalRec]; split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    simp only [survivalRec]
    split_ifs
    · constructor
      · simpa only [action_const] using action_mono E (fun z => (ih z).1) a
      · simpa only [action_const] using action_mono E (fun z => (ih z).2) a
    · constructor <;> norm_num

theorem survivalRec_comparison (E : BoundedArrayRates L A d)
    (P S : LegalState L A d → Prop) (V : LegalState L A d → ℝ)
    (hV : ∀ z, 0 ≤ V z) (M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (hbarrier : ∀ z, P z → ¬ S z → M ≤ V z)
    (hdrift : ∀ z, P z → S z →
      (∑ c : Clock d, clockRate A E.rates z.val c *
        ((if P (legalMove z c) then V (legalMove z c) else 0) - V z)) ≤ C)
    (n : ℕ) (a : LegalState L A d) :
    survivalRec E P n a ≤ survivalRec E S n a +
      ((if P a then V a else 0) + (n : ℝ) * C / E.clock) / M := by
  let W : LegalState L A d → ℝ := fun z => if P z then V z else 0
  have hW : ∀ z, 0 ≤ W z := by
    intro z
    dsimp [W]
    split_ifs
    · exact hV z
    · exact le_rfl
  have hb : 0 ≤ C / E.clock := div_nonneg hC E.clock_pos.le
  change survivalRec E P n a ≤ survivalRec E S n a + (W a + (n : ℝ) * C / E.clock) / M
  induction n generalizing a with
  | zero =>
    dsimp only [survivalRec]
    by_cases hp : P a
    · by_cases hs : S a
      · simp only [hp, hs, ite_true, Nat.cast_zero, zero_mul, zero_div, add_zero]
        exact le_add_of_nonneg_right (div_nonneg (hW a) hM.le)
      · simp only [hp, hs, ite_true, ite_false, Nat.cast_zero, zero_mul, zero_div, add_zero]
        simpa only [W, hp, ite_true, zero_add] using (one_le_div hM).mpr (hbarrier a hp hs)
    · simp only [hp, ite_false]
      have hz := survivalRec_bounds E S 0 a |>.1
      simpa only [survivalRec, Nat.cast_zero, zero_mul, zero_div, add_zero] using
        add_nonneg hz (div_nonneg (hW a) hM.le)
  | succ n ih =>
    by_cases hp : P a
    · by_cases hs : S a
      · simp only [survivalRec, hp, hs, ite_true]
        have hd : action E W a ≤ V a + C / E.clock := by
          rw [action_generator]
          dsimp only [W]
          simp only [hp, ite_true]
          exact add_le_add le_rfl ((div_le_div_iff_of_pos_right E.clock_pos).mpr
            (hdrift a hp hs))
        calc
          action E (survivalRec E P n) a ≤ action E
              (fun z => survivalRec E S n z + (W z + (n : ℝ) * C / E.clock) / M) a :=
            action_mono E ih a
          _ = action E (survivalRec E S n) a +
              (action E W a + (n : ℝ) * C / E.clock) / M := by
            rw [action_add, action_div, action_add, action_const]
          _ ≤ action E (survivalRec E S n) a +
              (V a + C / E.clock + (n : ℝ) * C / E.clock) / M := by
            exact add_le_add le_rfl ((div_le_div_iff_of_pos_right hM).mpr
              (add_le_add hd le_rfl))
          _ = _ := by simp only [W, hp, ite_true, Nat.cast_add, Nat.cast_one]; ring_nf
      · have hl := (survivalRec_bounds E P (n + 1) a).2
        have hg : 1 ≤ (W a + ((n + 1 : ℕ) : ℝ) * C / E.clock) / M := by
          apply (one_le_div hM).mpr
          have hv := hbarrier a hp hs
          have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) * C / E.clock :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) E.clock_pos.le
          simpa only [W, hp, ite_true] using hv.trans (le_add_of_nonneg_right hn)
        exact hl.trans ((le_add_of_nonneg_left (survivalRec_bounds E S (n + 1) a).1).trans' hg)
    · have hz : survivalRec E P (n + 1) a = 0 := by simp [survivalRec, hp]
      rw [hz]
      exact add_nonneg (survivalRec_bounds E S (n + 1) a).1
        (div_nonneg (add_nonneg (hW a)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) E.clock_pos.le)) hM.le)

theorem hold_action_hasSum (E : BoundedArrayRates L A d)
    (f : LegalState L A d → ℝ) (a : LegalState L A d) :
    HasSum (fun b => hold E a b * f b) (action E f a) := by
  have hd (z : LegalState L A d) (v : ℝ) :
      HasSum (fun b => v * delta z b * f b) (v * f z) := by
    convert hasSum_single z (fun b hb => ?_) using 1
    · simp [delta]
    · simp [delta, Ne.symm hb]
  have hs := (hd a (1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock)).add
    (hasSum_sum (s := (Finset.univ : Finset (Clock d))) fun c _ =>
      hd (legalMove a c) (clockRate A E.rates a.val c / E.clock))
  simpa only [hold, add_mul, Finset.sum_mul, action] using hs

theorem hold_action_enn (E : BoundedArrayRates L A d)
    (f : LegalState L A d → ℝ) (hf : ∀ z, 0 ≤ f z) (a : LegalState L A d) :
    (∑' b, ENNReal.ofReal (hold E a b) * ENNReal.ofReal (f b)) =
      ENNReal.ofReal (action E f a) := by
  have hs := hold_action_hasSum E f a
  calc
    _ = ∑' b, ENNReal.ofReal (hold E a b * f b) := by
      apply tsum_congr
      intro b
      exact (ENNReal.ofReal_mul (hold_probability E a |>.1 b)).symm
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun b => mul_nonneg (hold_probability E a |>.1 b) (hf b)) hs.summable, hs.tsum_eq]

theorem survivalRec_zero (E : BoundedArrayRates L A d) (S : LegalState L A d → Prop)
    (n : ℕ) (a : LegalState L A d) (ha : ¬ S a) : survivalRec E S n a = 0 := by
  cases n <;> simp [survivalRec, ha]

theorem killedPower_row (E : BoundedArrayRates L A d) (S : LegalState L A d → Prop)
    (n : ℕ) (a : {z : LegalState L A d // S z}) :
    (∑' b : {z : LegalState L A d // S z}, DetStructures.Path.ennPower
      (fun x y : {z : LegalState L A d // S z} => ENNReal.ofReal (hold E x.val y.val)) n a b) =
      ENNReal.ofReal (survivalRec E S n a.val) := by
  induction n generalizing a with
  | zero =>
    simp only [DetStructures.Path.ennPower, survivalRec, a.property, ite_true, ENNReal.ofReal_one]
    convert (hasSum_ite_eq a (1 : ℝ≥0∞)).tsum_eq using 1
    congr 1
    funext b
    by_cases h : a = b
    · subst b; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    simp only [DetStructures.Path.ennPower]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ih]
    have hsupport : Function.support (fun z : LegalState L A d =>
        ENNReal.ofReal (hold E a.val z) * ENNReal.ofReal (survivalRec E S n z)) ⊆ {z | S z} := by
      intro z hz
      by_contra hn
      exact hz (by simp [survivalRec_zero E S n z hn])
    calc
      _ = ∑' z : LegalState L A d, ENNReal.ofReal (hold E a.val z) *
          ENNReal.ofReal (survivalRec E S n z) := tsum_subtype_eq_of_support_subset hsupport
      _ = ENNReal.ofReal (action E (survivalRec E S n) a.val) :=
        hold_action_enn E _ (fun z => (survivalRec_bounds E S n z).1) a.val
      _ = _ := by simp [survivalRec, a.property]

theorem prefixSafe_measure (E : BoundedArrayRates L A d) (S : LegalState L A d → Prop)
    (n : ℕ) (a : {z : LegalState L A d // S z}) :
    DetStructures.Path.trajectoryMeasure (hold E) (hold_probability E) a.val
      (DetStructures.Path.PrefixSafe S n) = ENNReal.ofReal (survivalRec E S n a.val) := by
  have he : DetStructures.Path.PrefixSafe S n =
      ⋃ b : {z : LegalState L A d // S z}, DetStructures.Path.PrefixEvent S n b.val := by
    ext Z
    constructor
    · intro hZ
      exact mem_iUnion.mpr ⟨⟨Z n, hZ n le_rfl⟩, rfl, hZ⟩
    · intro hZ
      obtain ⟨b, hb⟩ := mem_iUnion.mp hZ
      exact hb.2
  rw [he, measure_iUnion]
  · simp_rw [DetStructures.Path.trajectoryMeasure_prefixEvent_eq_ennPower]
    exact killedPower_row E S n a
  · intro b c hbc
    exact Set.disjoint_left.mpr (fun Z hb hc => hbc (Subtype.ext (hb.1.symm.trans hc.1)))
  · intro b
    exact DetStructures.Path.measurableSet_prefixEvent S n b.val

theorem survival_measure_mixture (E : BoundedArrayRates L A d)
    (S : LegalState L A d → Prop) (t : ℝ) (ht : 0 ≤ t) (a : {z : LegalState L A d // S z}) :
    sampleLaw E a.val (DetStructures.Path.SurvivalEvent S t) =
      ∑' n : ℕ, DetStructures.Path.Clock.clockMeasure E.clock
        {ζ | DetStructures.Path.Clock.count t ζ = n} * ENNReal.ofReal (survivalRec E S n a.val) := by
  have he : DetStructures.Path.SurvivalEvent S t =
      ⋃ b : {z : LegalState L A d // S z}, DetStructures.Path.JointEvent S t b.val := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.mpr ⟨⟨DetStructures.Path.timeState t ω, hω t ht le_rfl⟩, rfl, hω⟩
    · intro hω
      obtain ⟨b, hb⟩ := mem_iUnion.mp hω
      exact hb.2
  rw [he, measure_iUnion]
  · simp_rw [sampleLaw, DetStructures.Path.jointEvent_measure_eq_tsum E.clock_pos
      (hold E) (hold_probability E) S t ht]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    congr 1
    simp_rw [DetStructures.Path.trajectoryMeasure_prefixEvent_eq_ennPower]
    exact killedPower_row E S n a
  · intro b c hbc
    exact Set.disjoint_left.mpr (fun ω hb hc => hbc (Subtype.ext (hb.1.symm.trans hc.1)))
  · intro b
    exact DetStructures.Path.measurableSet_jointEvent S t ht b.val

theorem survival_real_mixture (E : BoundedArrayRates L A d)
    (S : LegalState L A d → Prop) (t : ℝ) (ht : 0 ≤ t) (a : {z : LegalState L A d // S z}) :
    (sampleLaw E a.val).real (DetStructures.Path.SurvivalEvent S t) =
      ∑' n : ℕ, (Real.exp (-(E.clock * t)) * ((E.clock * t)^n / (n.factorial : ℝ))) *
        survivalRec E S n a.val := by
  let := DetStructures.Path.Clock.clockMeasure_probability E.clock_pos
  have hclock := E.clock_pos
  rw [measureReal_def, survival_measure_mixture E S t ht a, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro n
    rw [ENNReal.toReal_mul, DetStructures.Path.Clock.measure_count E.clock_pos n ht,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (survivalRec_bounds E S n a.val).1]
    ring_nf
  · intro n
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

theorem survival_weighted_hasSum (E : BoundedArrayRates L A d)
    (S : LegalState L A d → Prop) (t : ℝ) (ht : 0 ≤ t) (a : {z : LegalState L A d // S z}) :
    HasSum (fun n : ℕ => (Real.exp (-(E.clock * t)) * ((E.clock * t)^n / (n.factorial : ℝ))) *
      survivalRec E S n a.val) ((sampleLaw E a.val).real (DetStructures.Path.SurvivalEvent S t)) := by
  rw [survival_real_mixture E S t ht a]
  apply Summable.hasSum
  have hw := DetStructures.poissonWeights_countingProbability (E.clock * t)
    (mul_nonneg E.clock_pos.le ht)
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hw.1 n) (survivalRec_bounds E S n a.val).1)
    (fun n => mul_le_of_le_one_right (hw.1 n) (survivalRec_bounds E S n a.val).2) hw.2.1

/-- Quantitative comparison of two genuine all-real-times survival events.
The drift is killed on leaving P; no stopped-law or integrability assumption
is supplied. The holding matrix has finite clock support, and the proof uses
the actual Poisson count and actual infinite skeleton. -/
theorem survival_comparison (E : BoundedArrayRates L A d)
    (P S : LegalState L A d → Prop) (V : LegalState L A d → ℝ)
    (hV : ∀ z, 0 ≤ V z) (M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (hbarrier : ∀ z, P z → ¬ S z → M ≤ V z)
    (hdrift : ∀ z, P z → S z →
      (∑ c : Clock d, clockRate A E.rates z.val c *
        ((if P (legalMove z c) then V (legalMove z c) else 0) - V z)) ≤ C)
    (a : LegalState L A d) (haP : P a) (haS : S a) (t : ℝ) (ht : 0 ≤ t) :
    (sampleLaw E a).real (DetStructures.Path.SurvivalEvent P t) ≤
      (sampleLaw E a).real (DetStructures.Path.SurvivalEvent S t) + (V a + C * t) / M := by
  let w : ℕ → ℝ := fun n => Real.exp (-(E.clock * t)) * ((E.clock * t)^n / (n.factorial : ℝ))
  have hwP := DetStructures.poissonWeights_countingProbability (E.clock * t)
    (mul_nonneg E.clock_pos.le ht)
  have hw : HasSum w 1 := by
    have hh := hwP.2.1.hasSum
    rw [hwP.2.2] at hh
    exact hh
  have hn : HasSum (fun n => w n * (n : ℝ)) (E.clock * t) :=
    KM.GeneralGibbs.poisson_weights_mean_hasSum (E.clock * t) (mul_nonneg E.clock_pos.le ht)
  have hb : HasSum (fun n => w n * ((V a + (n : ℝ) * C / E.clock) / M))
      ((V a + C * t) / M) := by
    have hh := ((hw.mul_right (V a)).add (hn.mul_right (C / E.clock))).mul_right (1 / M)
    convert hh using 1
    · funext n
      ring_nf
    · field_simp [E.clock_pos.ne']
  have hs := survival_weighted_hasSum E S t ht ⟨a, haS⟩
  have hp := survival_weighted_hasSum E P t ht ⟨a, haP⟩
  have hright : HasSum (fun n => w n *
      (survivalRec E S n a + (V a + (n : ℝ) * C / E.clock) / M))
      ((sampleLaw E a).real (DetStructures.Path.SurvivalEvent S t) + (V a + C * t) / M) := by
    convert hs.add hb using 1
    funext n
    dsimp only [w]
    ring_nf
  rw [← hp.tsum_eq, ← hright.tsum_eq]
  apply Summable.tsum_le_tsum _ hp.summable hright.summable
  intro n
  apply mul_le_mul_of_nonneg_left _ (hwP.1 n)
  simpa only [haP, ite_true] using survivalRec_comparison E P S V hV M C hM hC
    hbarrier hdrift n a

/-- The first-loss estimate in the real subtraction form used for the
finite-depth nonexplosion induction. -/
theorem exit_bound (E : BoundedArrayRates L A d)
    (P S : LegalState L A d → Prop) (V : LegalState L A d → ℝ)
    (hV : ∀ z, 0 ≤ V z) (M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (hbarrier : ∀ z, P z → ¬ S z → M ≤ V z)
    (hdrift : ∀ z, P z → S z →
      (∑ c : Clock d, clockRate A E.rates z.val c *
        ((if P (legalMove z c) then V (legalMove z c) else 0) - V z)) ≤ C)
    (a : LegalState L A d) (haP : P a) (haS : S a) (t : ℝ) (ht : 0 ≤ t) :
    1 - (sampleLaw E a).real (DetStructures.Path.SurvivalEvent S t) ≤
      (1 - (sampleLaw E a).real (DetStructures.Path.SurvivalEvent P t)) + (V a + C * t) / M := by
  have h := survival_comparison E P S V hV M C hM hC hbarrier hdrift a haP haS t ht
  linarith

#print axioms survivalRec_comparison
#print axioms survival_measure_mixture
#print axioms survival_real_mixture
#print axioms survival_comparison
#print axioms exit_bound

end KM.GeneralGibbs.ExitEstimate
