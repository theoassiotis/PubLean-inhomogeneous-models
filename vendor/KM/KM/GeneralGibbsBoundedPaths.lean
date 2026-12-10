module

public import KM.GeneralGibbsValidity
public import KM.PathSpace
public import DetStructures.Path.PoissonClock.FDD.Ordered
public import DetStructures.Uniformization.Generator

/-! Actual càdlàg paths for the level-dependent push-block generator when
the total clock rate has a common bound. The exact unbounded source claim
requires a separate regularity argument. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open DetStructures (CountingProbability delta fdd)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

abbrev LegalState (L : Lattice) (A : Layout) (d : ℕ) := {a : Grid d // Valid L A a}

instance (L : Lattice) (A : Layout) (d : ℕ) : TopologicalSpace (LegalState L A d) := ⊥
instance (L : Lattice) (A : Layout) (d : ℕ) : DiscreteTopology (LegalState L A d) := ⟨rfl⟩
instance (L : Lattice) (A : Layout) (d : ℕ) : MeasurableSpace (LegalState L A d) := ⊤
instance (L : Lattice) (A : Layout) (d : ℕ) : MeasurableSingletonClass (LegalState L A d) :=
  ⟨fun _ => trivial⟩

def legalMove {L : Lattice} {A : Layout} {d : ℕ} (a : LegalState L A d) (c : Clock d) :
    LegalState L A d := ⟨clockMove L A a.val c, clockMove_valid a.prop c⟩

/-- The uniformization bound is an explicit numerical rate inequality
on the actual finite-depth clocks, for both shapes and lattices. -/
structure BoundedArrayRates (L : Lattice) (A : Layout) (d : ℕ) where
  rates : Fin d → Rates
  clock : ℝ
  clock_pos : 0 < clock
  nonnegative : ∀ (a : LegalState L A d) (c : Clock d), 0 ≤ clockRate A rates a.val c
  total_le : ∀ a : LegalState L A d, (∑ c : Clock d, clockRate A rates a.val c) ≤ clock

section BoundedPaths

variable {L : Lattice} {A : Layout} {d : ℕ} (E : BoundedArrayRates L A d)

abbrev Sample := DetStructures.Path.Sample (LegalState L A d)

def hold (a b : LegalState L A d) : ℝ :=
  (1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock) * delta a b +
    ∑ c : Clock d, (clockRate A E.rates a.val c / E.clock) * delta (legalMove a c) b

theorem hold_probability (a : LegalState L A d) : CountingProbability (hold E a) := by
  have hd (b : LegalState L A d) : HasSum (delta b) 1 := by
    have hp := DetStructures.delta_countingProbability b
    have hs := hp.2.1.hasSum
    rwa [hp.2.2] at hs
  have hconst : 0 ≤ 1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock :=
    sub_nonneg.mpr ((div_le_one E.clock_pos).2 (E.total_le a))
  have hsum :
      HasSum (hold E a) 1 := by
    have h := ((hd a).mul_left (1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock)).add
      (hasSum_sum (s := (Finset.univ : Finset (Clock d))) fun c _ =>
        (hd (legalMove a c)).mul_left (clockRate A E.rates a.val c / E.clock))
    have hweight :
        (1 - (∑ c : Clock d, clockRate A E.rates a.val c) / E.clock) * 1 +
          ∑ c : Clock d, (clockRate A E.rates a.val c / E.clock) * 1 = 1 := by
      simp only [mul_one, ← Finset.sum_div, sub_add_cancel]
    rw [hweight] at h
    exact h
  refine ⟨fun b => ?_, hsum.summable, hsum.tsum_eq⟩
  unfold hold
  exact add_nonneg (mul_nonneg hconst ((DetStructures.delta_countingProbability a).1 b))
    (Finset.sum_nonneg fun c _ => mul_nonneg (div_nonneg (E.nonnegative a c) E.clock_pos.le)
      ((DetStructures.delta_countingProbability (legalMove a c)).1 b))

def kernel : ℝ → LegalState L A d → LegalState L A d → ℝ :=
  DetStructures.poissonEvolution E.clock (hold E)

theorem kernel_stochasticSemigroup : DetStructures.StochasticSemigroup (kernel E) :=
  DetStructures.poissonEvolution_stochasticSemigroup (hold_probability E) E.clock E.clock_pos.le

private theorem delta_grid (a b : LegalState L A d) :
    delta a.val b.val = delta a b := by
  classical
  by_cases h : a = b
  · subst b
    simp [delta]
  · have h' : a.val ≠ b.val := fun he => h (Subtype.ext he)
    simp [delta, h, h']

theorem generator_eq_hold (a b : LegalState L A d) :
    clockGenerator L A E.rates a.val b.val = E.clock * (hold E a b - delta a b) := by
  let c₀ := E.clock
  let r (c : Clock d) := clockRate A E.rates a.val c
  let S := ∑ c, r c
  let T := ∑ c, r c * delta (legalMove a c) b
  have hgen : clockGenerator L A E.rates a.val b.val = T - S * delta a b := by
    unfold clockGenerator
    simp only [← show ∀ c, (legalMove a c).val = clockMove L A a.val c from fun _ => rfl,
      delta_grid, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hh : hold E a b = (1-S/c₀)*delta a b + T/c₀ := by
    unfold hold
    congr 1
    unfold T
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    dsimp [r, c₀]
    ring
  rw [hgen, hh]
  change T - S * delta a b = c₀ * ((1-S/c₀)*delta a b + T/c₀ - delta a b)
  field_simp [show c₀ ≠ 0 from E.clock_pos.ne']
  ring

theorem kernel_hasDerivAt_zero (a b : LegalState L A d) :
    HasDerivAt (fun t => kernel E t a b) (clockGenerator L A E.rates a.val b.val) 0 :=
  generator_eq_hold E a b ▸
    DetStructures.poissonEvolution_hasDerivAt_zero (hold_probability E) E.clock a b

def sampleLaw (a : LegalState L A d) : Measure (Sample (L := L) (A := A) (d := d)) :=
  DetStructures.Path.pathMeasure E.clock (hold E) (hold_probability E) a

instance sampleLaw_probability (a : LegalState L A d) : IsProbabilityMeasure (sampleLaw E a) :=
  DetStructures.Path.pathMeasure_probability E.clock_pos _ _ a

def samplePath (ω : Sample (L := L) (A := A) (d := d)) : PathSpace.Space (LegalState L A d) :=
  ⟨fun t => DetStructures.Path.timeState t ω, DetStructures.Path.timeState_isCadlag ω⟩

theorem measurable_samplePath :
    Measurable (samplePath (L := L) (A := A) (d := d)) :=
  (measurable_pi_iff.2 fun t => DetStructures.Path.measurable_timeState t).subtype_mk

/-- The bounded level-dependent process lives on the càdlàg evaluation
path space, including both push directions and the blocked wall. -/
def boundedPathLaw (a : LegalState L A d) : Measure (PathSpace.Space (LegalState L A d)) :=
  (sampleLaw E a).map samplePath

instance boundedPathLaw_probability (a : LegalState L A d) :
    IsProbabilityMeasure (boundedPathLaw E a) :=
  (Measure.isProbabilityMeasure_map_iff measurable_samplePath.aemeasurable).2 inferInstance

theorem boundedPathLaw_fdd (a : LegalState L A d) {m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (z : Fin (m+1) → LegalState L A d) :
    boundedPathLaw E a {f | (fun j => PathSpace.eval (u j) f) = z} =
      ENNReal.ofReal (fdd (kernel E) (delta a) (fun i => (u i : ℝ)) z) := by
  have hM : MeasurableSet {f : PathSpace.Space (LegalState L A d) |
      (fun j => PathSpace.eval (u j) f) = z} :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun j => PathSpace.measurable_eval _) measurable_const
  rw [boundedPathLaw, Measure.map_apply measurable_samplePath hM]
  exact DetStructures.Path.pathMeasure_fdd E.clock_pos _ _ a u hu z

end BoundedPaths

end KM.GeneralGibbs
