module
public import KM.MinimalSemigroup
public import KM.MinimalConservativity

                                                                      
                                                                         
                                                                            
                                                                            
                                                                              
                                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator
namespace KM.MinimalRealSemigroup
open BoundedRateLocalization FiniteBoxComparison

/-- Actual finite killed transition at zero, with its box restriction. -/
theorem bounded_finiteTransition_zero (E : BoundedPaths.Environment) (dual : Bool) (B n m : ℕ) :
    finiteTransition E.rates dual B 0 n m = if n=m then if n≤B then 1 else 0 else 0 := by
  by_cases hn : n ≤ B
  · by_cases hm : m ≤ B
    · let i : Fin (B+1) := ⟨n,by omega⟩
      let j : Fin (B+1) := ⟨m,by omega⟩
      change finiteTransition E.rates dual B 0 i.val j.val = _
      rw [finiteTransition_live,box_exp_live,zero_smul,NormedSpace.exp_zero,Matrix.one_apply]
      simp [i,j,Fin.ext_iff,hn]
    · rw [finiteTransition_zero_outside E dual B 0 n m (Or.inr (by omega))]
      have hnm : n ≠ m := by omega
      simp [hnm]
  · rw [finiteTransition_zero_outside E dual B 0 n m (Or.inl (by omega))]
    simp [hn]

/-- Localization supplies the actual zero-time identity for any rate array. -/
theorem finiteTransition_zero {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B n m : ℕ) :
    finiteTransition R dual B 0 n m = if n=m then if n≤B then 1 else 0 else 0 := by
  rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  exact bounded_finiteTransition_zero (environment R hR hL (B+1)) dual B n m

/-- Minimal zero-time identity in natural coordinates. -/
theorem transitionMass_zero_nat {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n m : ℕ) :
    (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B 0 n m)) = if n=m then 1 else 0 := by
  by_cases hnm : n=m
  · subst m
    simp only [ite_true]
    apply le_antisymm
    · apply iSup_le
      intro B
      exact ENNReal.ofReal_le_one.mpr (finiteTransition_le_one hR hL dual B 0 le_rfl n n)
    · apply le_iSup_of_le n
      simp [finiteTransition_zero hR hL]
  · simp [finiteTransition_zero hR hL,hnm]

/-- The literal minimal kernel starts at the source identity on its site type. -/
theorem transitionMass_zero {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (x y : Site R.lattice) :
    transitionMass R dual 0 x y = if x=y then 1 else 0 := by
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  have hy : ((y.val.toNat : ℕ) : ℤ) = y.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using y.property)
  have he : x.val.toNat = y.val.toNat ↔ x=y := by
    constructor
    · intro h
      apply Subtype.ext
      simpa only [hx,hy] using congrArg (fun n : ℕ => (n : ℤ)) h
    · rintro rfl
      rfl
  simpa only [transitionMass,hx,hy,he] using transitionMass_zero_nat hR hL dual x.val.toNat y.val.toNat

/-- Nonnegative real minimal entries, both parities. -/
theorem transition_nonneg (R : Rates) (dual : Bool) (t : ℝ) (x y : Site R.lattice) :
    0 ≤ transition R dual t x y := ENNReal.toReal_nonneg

/-- Genuine real zero-time identity. -/
theorem transition_zero {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (x y : Site R.lattice) :
    transition R dual 0 x y = DetStructures.delta x y := by
  rw [transition,transitionMass_zero hR hL]
  by_cases h : x=y <;> simp [h,DetStructures.delta]

/-- Summability of the full real minimal row, without conservativity. -/
theorem transition_summable {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    Summable (transition R dual t x) :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (RateRowSubMarkov.transitionMass_row_le_one hR hL dual t ht x))

/-- Complete real minimal rows have total mass at most one, with killed loss
allowed for both explosive original and killed-dual rates. -/
theorem transition_row_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y, transition R dual t x y) ≤ 1 := by
  have hrow := RateRowSubMarkov.transitionMass_row_le_one hR hL dual t ht x
  simp only [transition]
  rw [← ENNReal.tsum_toReal_eq (fun y => transition_finite hR hL dual t ht x y)]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hrow)
    ENNReal.one_ne_top).2 hrow

/-- Genuine real Chapman--Kolmogorov with the required summability, deduced
from actual ENNReal composition and the proved finite minimal entry. -/
theorem transition_comp_hasSum {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Site R.lattice) :
    HasSum (fun z => transition R dual s x z * transition R dual t z y)
      (transition R dual (s+t) x y) := by
  have hCK := MinimalSemigroup.transitionMass_comp hR hL dual s t hs ht x y
  have hfin : (∑' z, transitionMass R dual s x z * transitionMass R dual t z y) ≠ ⊤ := by
    rw [← hCK]
    exact transition_finite hR hL dual (s+t) (add_nonneg hs ht) x y
  have h := ENNReal.hasSum_toReal hfin
  have hv : (∑' z, (transitionMass R dual s x z * transitionMass R dual t z y).toReal) =
      transition R dual (s+t) x y := by
    rw [← ENNReal.tsum_toReal_eq]
    · rw [← hCK]
      rfl
    · intro z
      exact ENNReal.mul_ne_top (transition_finite hR hL dual s hs x z)
        (transition_finite hR hL dual t ht z y)
  rw [hv] at h
  simpa only [ENNReal.toReal_mul,transition] using h

/-- The original literal minimal kernel is an honest stochastic semigroup
for arbitrary positive reflecting natural-boundary rates, including unbounded
arrays. Every source probability and summability premise is proved. -/
theorem original_stochasticSemigroup {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) :
    DetStructures.StochasticSemigroup (transition R false) := by
  refine ⟨fun t ht x y => transition_nonneg R false t x y,?_,?_,?_⟩
  · intro t ht x
    exact ⟨(MinimalConservativity.transition_hasSum hR hL hN t ht x).summable,
      (MinimalConservativity.transition_hasSum hR hL hN t ht x).tsum_eq⟩
  · exact transition_zero hR hL false
  · intro s t hs ht x y
    exact ⟨(transition_comp_hasSum hR hL false s t hs ht x y).summable,
      (transition_comp_hasSum hR hL false s t hs ht x y).tsum_eq.symm⟩

/-- Exact source-admissibility formulation of the original stochastic
semigroup; no additional analytic witness is assumed. -/
theorem admissible_original_stochasticSemigroup {R : Rates}
    (hL : R.lattice = .halfLine) (hA : AdmissibleRates R) :
    DetStructures.StochasticSemigroup (transition R false) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  exact original_stochasticSemigroup hA.1 hL hN

end KM.MinimalRealSemigroup
