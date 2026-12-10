module

public import KM.TwoRowGibbsEvolution
public import KM.DoobPaths

/-! A transparent generator-to-semigroup transfer for actual Gibbs fibres.
This module does not assert the all-depth Gibbs generator identity: that identity
is an explicit input to the final adapter. The clocks, stochastic skeletons,
Doob kernels and array kernels are the existing concrete objects.

Provenance: `DiscreteDuality.weighted_summable` proves all countable signed-sum
splitting obligations from actual stochastic rows; `poisson_intertwining` uses
Tonelli powers; `UniformizationClock.clock_thinning` removes dummy holds;
`DoobPaths.poisson_eq_doobKernel` identifies the actual Doob semigroup.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators

namespace KM.GibbsPoissonTransfer
open DiscreteDuality DiscreteDuality.Extended

theorem left_generator_action {α β : Type*} {p : α → α → ℝ} {L : α → β → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hL : ∀ x, DetStructures.CountingProbability (L x)) (c : ℝ) (x : α) (b : β) :
    (∑' z, (c * (p x z - DetStructures.delta x z)) * L z b) =
      c * ((∑' z, p x z * L z b) - L x b) := by
  have hs := weighted_summable (hp x) (fun z ↦ (hL z).1 b)
    (fun z ↦ DetStructures.countingProbability_le_one (hL z) b)
  have hd := weighted_summable (DetStructures.delta_countingProbability x)
    (fun z ↦ (hL z).1 b) (fun z ↦ DetStructures.countingProbability_le_one (hL z) b)
  calc
    _ = ∑' z, c * (p x z * L z b - DetStructures.delta x z * L z b) := by
      apply tsum_congr; intro z; ring
    _ = c * (∑' z, (p x z * L z b - DetStructures.delta x z * L z b)) := tsum_mul_left
    _ = _ := by rw [hs.tsum_sub hd]; simp [DetStructures.delta, ite_mul]

theorem right_generator_action {α β : Type*} {q : β → β → ℝ} {L : α → β → ℝ}
    (hq : ∀ a, DetStructures.CountingProbability (q a))
    (hL : ∀ x, DetStructures.CountingProbability (L x)) (C : ℝ) (x : α) (b : β) :
    (∑' a, L x a * (C * (q a b - DetStructures.delta a b))) =
      C * ((∑' a, L x a * q a b) - L x b) := by
  have hs := weighted_summable (hL x) (fun a ↦ (hq a).1 b)
    (fun a ↦ DetStructures.countingProbability_le_one (hq a) b)
  have hd := weighted_summable (hL x) (fun a ↦ DetStructures.delta_nonneg a b)
    (fun a ↦ DetStructures.countingProbability_le_one (DetStructures.delta_countingProbability a) b)
  calc
    _ = ∑' a, C * (L x a * q a b - L x a * DetStructures.delta a b) := by
      apply tsum_congr; intro a; ring
    _ = C * (∑' a, (L x a * q a b - L x a * DetStructures.delta a b)) := tsum_mul_left
    _ = _ := by rw [hs.tsum_sub hd]; simp [DetStructures.delta, mul_ite]

/-- A literal signed generator identity implies the common-clock holding
identity. Actual stochasticity justifies all real sums before converting them
to extended-nonnegative convolutions. -/
theorem holding_intertwining_of_generators {α β : Type*}
    {p : α → α → ℝ} {q : β → β → ℝ} {L : α → β → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ a, DetStructures.CountingProbability (q a))
    (hL : ∀ x, DetStructures.CountingProbability (L x))
    (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hgen : ∀ x b,
      (∑' z, (c * (p x z - DetStructures.delta x z)) * L z b) =
      ∑' a, L x a * (C * (q a b - DetStructures.delta a b))) :
    comp (fun x z ↦ ENNReal.ofReal (UniformizationClock.lazify (c / C) p x z))
      (fun x a ↦ ENNReal.ofReal (L x a)) =
    comp (fun x a ↦ ENNReal.ofReal (L x a)) (fun a b ↦ ENNReal.ofReal (q a b)) := by
  have hC : 0 < C := hc.trans_le hcC
  have ha : 0 ≤ c / C := div_nonneg hc.le hC.le
  have ha1 : c / C ≤ 1 := (div_le_one hC).2 hcC
  have hlazy := UniformizationClock.lazify_countingProbability hp ha ha1
  funext x b
  unfold comp
  rw [← ofReal_weighted_tsum (hlazy x) (fun z ↦ (hL z).1 b)
    (fun z ↦ DetStructures.countingProbability_le_one (hL z) b),
    ← ofReal_weighted_tsum (hL x) (fun a ↦ (hq a).1 b)
    (fun a ↦ DetStructures.countingProbability_le_one (hq a) b)]
  apply congrArg ENNReal.ofReal
  have hs := weighted_summable (hp x) (fun z ↦ (hL z).1 b)
    (fun z ↦ DetStructures.countingProbability_le_one (hL z) b)
  have hd := weighted_summable (DetStructures.delta_countingProbability x)
    (fun z ↦ (hL z).1 b) (fun z ↦ DetStructures.countingProbability_le_one (hL z) b)
  have hg := hgen x b
  rw [left_generator_action hp hL, right_generator_action hq hL] at hg
  have he : (∑' z, UniformizationClock.lazify (c / C) p x z * L z b) =
      (c / C) * (∑' z, p x z * L z b) + (1 - c / C) * L x b := by
    simp only [UniformizationClock.lazify, add_mul, mul_assoc]
    rw [(hs.mul_left _).tsum_add (hd.mul_left _), tsum_mul_left, tsum_mul_left]
    simp [DetStructures.delta, ite_mul]
  rw [he]
  field_simp [hC.ne']
  nlinarith only [hg]

/-- The source top-row clock fits inside the actual array clock whenever
the top row has at most the array's number of levels. -/
theorem topClock_le_arrayClock (E : BoundedPaths.Environment) {n d : ℕ}
    (hnd : n + 1 ≤ d) :
    BoundedNoncolliding.jointClock E n ≤ BoundedAlternating.clock E d := by
  have hdirection : Fintype.card Direction = 2 := by decide
  unfold BoundedNoncolliding.jointClock BoundedAlternating.clock
  simp only [Clock, Fintype.card_prod, Fintype.card_fin, hdirection,
    Nat.cast_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ E.clock_pos.le
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnd
  nlinarith [sq_nonneg ((d : ℝ) - 1), sq_nonneg (d : ℝ)]

/-- Actual holding intertwining, with the honest top-row step lazified to
the literal array clock. The generator relation is an explicit input. -/
theorem actual_holding_intertwining_of_generator
    (E : BoundedPaths.Environment) (dual : Bool) (n d : ℕ) (hnd : n + 1 ≤ d)
    (L : Chamber E.rates.lattice (n + 1) → State d → ℝ)
    (hL : ∀ x, DetStructures.CountingProbability (L x))
    (hgen : ∀ x b,
      (∑' z, (BoundedNoncolliding.jointClock E n *
        (DoobPaths.step E dual n x z - DetStructures.delta x z)) * L z b) =
      ∑' a, L x a * arrayGenerator E.rates d a b) :
    comp (fun x z ↦ ENNReal.ofReal (UniformizationClock.lazify
      (BoundedNoncolliding.jointClock E n / BoundedAlternating.clock E d)
      (DoobPaths.step E dual n) x z)) (fun x a ↦ ENNReal.ofReal (L x a)) =
    comp (fun x a ↦ ENNReal.ofReal (L x a))
      (fun a b ↦ ENNReal.ofReal (BoundedAlternating.holding E a b)) := by
  apply holding_intertwining_of_generators (DoobPaths.step_countingProbability E dual n)
    (BoundedAlternating.holding_countingProbability E) hL
    (BoundedNoncolliding.jointClock E n) (BoundedAlternating.clock E d)
    (BoundedNoncolliding.jointClock_pos E n) (topClock_le_arrayClock E hnd)
  intro x b
  simpa only [BoundedAlternating.generator_eq_holding] using hgen x b

/-- A supplied actual Gibbs generator identity gives the actual Doob/array
semigroup intertwining. This theorem assumes no preservation statement.
Finite Gibbs-fibre support is not needed: stochasticity proves summability. -/
theorem kernel_intertwining_of_generator
    (E : BoundedPaths.Environment) (dual : Bool) (n d : ℕ) (hnd : n + 1 ≤ d)
    (L : Chamber E.rates.lattice (n + 1) → State d → ℝ)
    (hL : ∀ x, DetStructures.CountingProbability (L x))
    (hgen : ∀ x b,
      (∑' z, (BoundedNoncolliding.jointClock E n *
        (DoobPaths.step E dual n x z - DetStructures.delta x z)) * L z b) =
      ∑' a, L x a * arrayGenerator E.rates d a b)
    (t : ℝ) (ht : 0 ≤ t) :
    comp (fun x z ↦ ENNReal.ofReal (DoobPaths.doobKernel E dual n t x z))
      (fun x a ↦ ENNReal.ofReal (L x a)) =
    comp (fun x a ↦ ENNReal.ofReal (L x a))
      (fun a b ↦ ENNReal.ofReal (BoundedAlternating.kernel E d t a b)) := by
  have hclock := topClock_le_arrayClock E hnd
  have hc := BoundedNoncolliding.jointClock_pos E n
  have hC := BoundedAlternating.clock_pos E d
  have hlazy := UniformizationClock.lazify_countingProbability
    (DoobPaths.step_countingProbability E dual n)
    (div_nonneg hc.le hC.le) ((div_le_one hC).2 hclock)
  have h := TwoRowGibbsEvolution.poisson_intertwining hlazy
    (BoundedAlternating.holding_countingProbability E)
    (fun x a ↦ ENNReal.ofReal (L x a))
    (actual_holding_intertwining_of_generator E dual n d hnd L hL hgen)
    (BoundedAlternating.clock E d) t (mul_nonneg hC.le ht)
  simp_rw [UniformizationClock.clock_thinning
    (DoobPaths.step_countingProbability E dual n)
    (BoundedNoncolliding.jointClock E n) (BoundedAlternating.clock E d) hc hclock t ht,
    DoobPaths.poisson_eq_doobKernel E dual n t ht] at h
  exact h

end KM.GibbsPoissonTransfer
