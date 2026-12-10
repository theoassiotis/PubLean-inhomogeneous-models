module
public import KM.BoundedRateLocalization
public import KM.CountableKernelExhaustion

                                                                     
                                                                         

                                                                     
                                                                         
                                                                      
                                                                          
                                                
                                                                         
                                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
namespace KM.RateRowSubMarkov
open BoundedRateLocalization

/-- A finite killed entry is bounded by an actual bounded-path endpoint
probability, after the numerical localization is constructed. -/
theorem localized_finite_entry_le_endpoint (E : BoundedPaths.Environment) (dual : Bool) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    ENNReal.ofReal (finiteTransition E.rates dual B t n m) ≤
      ENNReal.ofReal (BoundedPaths.kernel E dual t (some n) (some m)) := by
  rw [FiniteBoxComparison.ofReal_finiteTransition_eq_pathLaw_box E dual B t ht,
    ← FiniteBoxComparison.pathLaw_endpoint E dual t ht]
  exact measure_mono fun ω hω => hω.1

/-- The actual complete finite-box row has mass at most one. The original
rates may be unbounded; their bounded extension is used only inside this box. -/
theorem finite_row_mass_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (finiteTransition R dual B t n m)) ≤ 1 := by
  simp_rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  let E := environment R hR hL (B+1)
  change (∑' m : ℕ, ENNReal.ofReal (finiteTransition E.rates dual B t n m)) ≤ 1
  calc
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (BoundedPaths.kernel E dual t (some n) (some m)) :=
      ENNReal.tsum_le_tsum fun m => localized_finite_entry_le_endpoint E dual B t ht n m
    _ ≤ 1 := by
      have h := FiniteBoxComparison.pathLaw_live_event E dual t ht (some n) (fun _ => True)
      simp only [ite_true] at h
      rw [← h]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ

/-- Actual minimal row subprobability on natural coordinates, proved by
counting-measure monotone convergence of the actual finite killed rows. -/
theorem minimal_row_mass_le_one_nat {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑' m : ℕ, ⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B t n m)) ≤ 1 := by
  apply CountableKernelExhaustion.subMarkov_of_exhaustion
  · intro B C hBC m
    exact finiteTransition_mass_monotone hR hL dual t ht n m hBC
  · intro B
    exact finite_row_mass_le_one hR hL dual B t ht n

/-- Natural coordinates enumerate exactly the source reflecting half-line
site type, with an actual inverse and no environment witness. -/
def halfLineSiteEquiv (R : Rates) (hL : R.lattice = .halfLine) : ℕ ≃ Site R.lattice where
  toFun n := ⟨n,Or.inr (Int.natCast_nonneg n)⟩
  invFun x := x.val.toNat
  left_inv n := Int.toNat_natCast n
  right_inv x := by
    apply Subtype.ext
    exact Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)

/-- The literal source minimal kernel is sub-Markov for every positive
reflecting half-line array and both parities. No natural-boundary or global
rate bound is assumed, and no total-mass-one conclusion is asserted. -/
theorem transitionMass_row_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y : Site R.lattice, transitionMass R dual t x y) ≤ 1 := by
  rw [← (halfLineSiteEquiv R hL).tsum_eq (fun y => transitionMass R dual t x y)]
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  change (∑' m : ℕ, ⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B t x.val m)) ≤ 1
  simpa only [hx] using minimal_row_mass_le_one_nat hR hL dual t ht x.val.toNat

end KM.RateRowSubMarkov
