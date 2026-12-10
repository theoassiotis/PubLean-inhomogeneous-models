module

public import KM.GeneralGibbsConservativity
public import KM.Graphical.FiniteGraphicalExpansion

/-! The right derivative of the actual minimal array semigroup at zero.
A single spatial box contains the initial state and every one-clock
destination. The discrepancy from its bounded local driver is bounded by
the Poisson probability of two or more ticks. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open DetStructures (delta)
open DetStructures.Path (SurvivalEvent)
open scoped BigOperators ENNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

private theorem survival_lower_one_clock (E : BoundedArrayRates L A d)
    (S : LegalState L A d → Prop) (a : LegalState L A d)
    (ha : S a) (hmove : ∀ c, S (legalMove a c)) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(E.clock*t)) * (1 + E.clock*t) ≤ (sampleLaw E a).real (SurvivalEvent S t) := by
  classical
  open ExitEstimate in
  have hz : survivalRec E S 0 a = 1 := by simp [survivalRec, ha]
  open ExitEstimate in
  have ho : survivalRec E S 1 a = 1 := by
    rw [survivalRec, ite_eq_left ha, action_generator, hz]
    have h (c : Clock d) : survivalRec E S 0 (legalMove a c) = 1 := by
      simp [survivalRec, hmove c]
    simp only [h, sub_self, mul_zero, Finset.sum_const_zero, zero_div, add_zero]
  let w (n : ℕ) := Real.exp (-(E.clock*t)) * ((E.clock*t)^n / (n.factorial : ℝ))
  let f (n : ℕ) := w n * ExitEstimate.survivalRec E S n a
  have hf : HasSum f ((sampleLaw E a).real (SurvivalEvent S t)) :=
    ExitEstimate.survival_weighted_hasSum E S t ht ⟨a,ha⟩
  have hsum := hf.summable.sum_le_tsum ({0,1} : Finset ℕ)
    (fun i _ => mul_nonneg (by
      dsimp [w]
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg E.clock_pos.le ht) _) (Nat.cast_nonneg _)))
      (ExitEstimate.survivalRec_bounds E S i a).1)
  rw [hf.tsum_eq, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
  have hw : f 0 + f 1 = Real.exp (-(E.clock*t)) * (1 + E.clock*t) := by
    simp only [f, hz, ho, mul_one, w, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one]
    ring
  rwa [hw] at hsum

private theorem row_difference_le_lost {α : Type*} (f g : α → ℝ)
    (hf : Summable f) (hg : DetStructures.CountingProbability g)
    (hfg : ∀ z, f z ≤ g z) (b : α) :
    g b - f b ≤ 1 - ∑' z, f z := by
  have h := (hg.2.1.sub hf).le_tsum b (fun z _ => sub_nonneg.mpr (hfg z))
  simpa only [hg.2.1.tsum_sub hf, hg.2.2] using h

theorem minimalKernel_hasDerivWithinAt_zero (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (a b : LegalState L A d) :
    HasDerivWithinAt (fun t => minimalKernel R t a b) (clockGenerator L A R a.val b.val)
      (Ici (0 : ℝ)) 0 := by
  classical
  obtain ⟨B,hB⟩ := exists_box_bound (fun v : Option (Clock d) => v.elim a (legalMove a))
  have ha : boxSafe B a := hB none
  have hc (c : Clock d) : boxSafe B (legalMove a c) := hB (some c)
  let E : BoundedArrayRates L A d := boxEnvironment R hR B
  let err (t : ℝ) := 1 - Real.exp (-(E.clock*t)) * (1+E.clock*t)
  have hd : HasDerivAt (fun t => kernel E t a b) (clockGenerator L A R a.val b.val) 0 := by
    have he : clockGenerator L A E.rates a.val b.val = clockGenerator L A R a.val b.val := by
      unfold clockGenerator
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      unfold clockRate
      simp only [E, boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates, ha c.1 c.2.1, ite_true]
    exact he ▸ kernel_hasDerivAt_zero E a b
  have herr : HasDerivAt err 0 0 := by
    have h₁ := (hasDerivAt_id (0 : ℝ)).const_mul E.clock
    have h₂ := h₁.neg.exp
    have h₃ := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add h₁
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h₂.mul h₃) using 1
    · rfl
    · simp
  apply Graphical.FiniteGraphicalExpansion.hasDerivWithinAt_of_error_bound
    (fun t => minimalKernel R t a b) (fun t => kernel E t a b) err _ hd herr (by simp [err])
  · classical
    rw [(kernel_stochasticSemigroup E).2.2.1 a b]
    by_cases h : a = b <;> simp [minimalKernel, minimalMass_zero, delta, h]
  · intro t ht
    let V (z : LegalState L A d) := finiteKilledMass R B t a z
    let v (z : LegalState L A d) := (V z).toReal
    have hf : (∑' z, V z) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (finiteKilledMass_row_le_one R hR B t ht a)
    have hv : Summable v := ENNReal.summable_toReal hf
    have hV (z : LegalState L A d) : V z ≤ minimalMass R t a z :=
      le_iSup (fun n => finiteKilledMass R n t a z) B
    have hK (z : LegalState L A d) : V z ≤ ENNReal.ofReal (kernel E t a z) := by
      by_cases hz : boxSafe B z
      · rw [show V z = sampleLaw E a (DetStructures.Path.JointEvent (boxSafe B) t z) from
          finiteKilledMass_eq_jointEvent R hR le_rfl t ht ⟨a,ha⟩ ⟨z,hz⟩,
          ← minimalMass_eq_boundedKernel E t ht a z]
        have he : finiteKilledMass E.rates B t a z = sampleLaw E a
            (DetStructures.Path.JointEvent (boxSafe B) t z) :=
          finiteKilledMass_eq_jointEvent_of_local_rates E.rates E B
            (fun _ _ _ => ⟨rfl,rfl⟩) t ht ⟨a,ha⟩ ⟨z,hz⟩
        rw [← he]
        exact le_iSup (fun n => finiteKilledMass E.rates n t a z) B
      · simp [V, finiteKilledMass, ha, hz]
    have hmini (z : LegalState L A d) : v z ≤ minimalKernel R t a z :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum z).trans (minimalMass_row_le_one R hR t ht a))) (hV z)
    have hbounded (z : LegalState L A d) : v z ≤ kernel E t a z := by
      simpa only [ENNReal.toReal_ofReal ((kernel_stochasticSemigroup E).1 t ht a z)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK z)
    have hmin := minimalKernel_stochasticSemigroup (A := A) R hR P
    have hke := kernel_stochasticSemigroup E
    have hminv := row_difference_le_lost v _ hv ⟨hmin.1 t ht a, hmin.2.1 t ht a⟩ hmini b
    have hkev := row_difference_le_lost v _ hv ⟨hke.1 t ht a, hke.2.1 t ht a⟩ hbounded b
    have hsurv : (∑' z, v z) = (sampleLaw E a).real (SurvivalEvent (boxSafe B) t) := by
      change (∑' z, (V z).toReal) = _
      rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf), measureReal_def]
      rw [sampleLaw_survival_box R hR le_rfl t ht a ha]
    have he : 1 - ∑' z, v z ≤ err t := by
      rw [hsurv]
      exact sub_le_sub_left (survival_lower_one_clock E (boxSafe B) a ha hc t ht) 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hminv, hkev, hmini b, hbounded b, he]

end KM.GeneralGibbs
