module

public import KM.RateRowSubMarkov
public import KM.Graphical.FiniteLyapunov

/-! Conservativity of the literal original minimal half-line kernel under
its source natural-boundary series. The actual finite killed graphical
survival estimate, the exact source finite-kernel dictionary and monotone
counting-measure exhaustion supply every mass premise. No global rate bound
or process nonexplosion theorem is assumed. Constructing the corresponding
unbounded path law remains a separate obligation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace KM.MinimalConservativity
open Graphical.FiniteLyapunov BoundedRateLocalization

theorem finite_row_tendsto_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun B : ℕ => ∑' m : ℕ, ENNReal.ofReal (finiteTransition R false B t n m))
      atTop (𝓝 1) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (survival_tendsto_one R hR hL hN t ht n)
  simp only [ENNReal.ofReal_one] at h
  apply (tendsto_congr' (f₂ := fun B => ENNReal.ofReal (survival R B t n)) ?_).2 h
  filter_upwards [eventually_ge_atTop n] with B hn
  exact finiteTransition_tsum_nat_eq_survival R hR hL B t ht n hn

theorem minimal_row_eq_one_nat {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑' m : ℕ, ⨆ B : ℕ, ENNReal.ofReal (finiteTransition R false B t n m)) = 1 := by
  apply CountableKernelExhaustion.conservative_of_exhaustion
  · intro B C hBC m
    exact finiteTransition_mass_monotone hR hL false t ht n m hBC
  · exact finite_row_tendsto_one hR hL hN t ht n

/-- The exact source original minimal kernel has total mass one for all
positive natural reflecting half-line rates, including unbounded arrays. -/
theorem transitionMass_row_eq_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y : Site R.lattice, transitionMass R false t x y) = 1 := by
  rw [← (RateRowSubMarkov.halfLineSiteEquiv R hL).tsum_eq
    (fun y => transitionMass R false t x y)]
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val :=
    Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  change (∑' m : ℕ, ⨆ B : ℕ, ENNReal.ofReal (finiteTransition R false B t x.val m)) = 1
  simpa only [hx] using minimal_row_eq_one_nat hR hL hN t ht x.val.toNat

theorem transition_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    HasSum (transition R false t x) 1 := by
  have hrow := transitionMass_row_eq_one hR hL hN t ht x
  have hs := ENNReal.hasSum_toReal
    (show (∑' y, transitionMass R false t x y) ≠ ∞ by rw [hrow]; simp)
  have hv : (∑' y, (transitionMass R false t x y).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y => transition_finite hR hL false t ht x y),hrow]
    rfl
  exact hv ▸ hs

theorem transition_countingProbability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    DetStructures.CountingProbability (transition R false t x) :=
  ⟨fun _ => ENNReal.toReal_nonneg,(transition_hasSum hR hL hN t ht x).summable,
    (transition_hasSum hR hL hN t ht x).tsum_eq⟩

/-- Source-rate formulation with the literal admissibility predicate. -/
theorem admissible_original_countingProbability {R : Rates}
    (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    DetStructures.CountingProbability (transition R false t x) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  exact transition_countingProbability hA.1 hL hN t ht x

end KM.MinimalConservativity
