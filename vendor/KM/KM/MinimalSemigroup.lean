module
public import KM.RateRowSubMarkov

                                                                           
                                                                           
                                                                           
                                                                               
                                                                         
                                            
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator
namespace KM.MinimalSemigroup
open BoundedRateLocalization FiniteBoxComparison

/-- Genuine composition of the actual finite killed live matrix exponential. -/
theorem bounded_finiteTransition_comp (E : BoundedPaths.Environment) (dual : Bool) (B : ℕ)
    (s t : ℝ) (n m : ℕ) :
    finiteTransition E.rates dual B (s+t) n m =
      ∑ z : Fin (B+1), finiteTransition E.rates dual B s n z.val *
        finiteTransition E.rates dual B t z.val m := by
  by_cases hn : n ≤ B
  · by_cases hm : m ≤ B
    · let i : Fin (B+1) := ⟨n,by omega⟩
      let j : Fin (B+1) := ⟨m,by omega⟩
      change finiteTransition E.rates dual B (s+t) i.val j.val = _
      rw [finiteTransition_live,box_exp_live,add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t),Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [finiteTransition_live E dual B s i z,finiteTransition_live E dual B t z j,
        box_exp_live,box_exp_live]
    · rw [finiteTransition_zero_outside E dual B (s+t) n m (Or.inr (by omega))]
      symm
      apply Finset.sum_eq_zero
      intro z _
      rw [finiteTransition_zero_outside E dual B t z.val m (Or.inr (by omega)),mul_zero]
  · rw [finiteTransition_zero_outside E dual B (s+t) n m (Or.inl (by omega))]
    symm
    apply Finset.sum_eq_zero
    intro z _
    rw [finiteTransition_zero_outside E dual B s n z.val (Or.inl (by omega)),zero_mul]

/-- Finite composition transferred through an actual bounded localization;
the original rate array need not have a global bound. -/
theorem finiteTransition_comp {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (s t : ℝ) (n m : ℕ) :
    finiteTransition R dual B (s+t) n m =
      ∑ z : Fin (B+1), finiteTransition R dual B s n z.val *
        finiteTransition R dual B t z.val m := by
  simp_rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  exact bounded_finiteTransition_comp (environment R hR hL (B+1)) dual B s t n m

/-- The natural-coordinate extension of each finite killed kernel vanishes
outside its box. -/
theorem finiteTransition_zero_above {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (n m : ℕ) (hout : B < n ∨ B < m) :
    finiteTransition R dual B t n m = 0 := by
  rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  exact finiteTransition_zero_outside (environment R hR hL (B+1)) dual B t n m hout

/-- Exact nonnegative finite killed Chapman--Kolmogorov law, including the
zero extension to the entire natural half-line. -/
theorem finiteTransition_mass_comp {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n m : ℕ) :
    ENNReal.ofReal (finiteTransition R dual B (s+t) n m) =
      ∑' z : ℕ, ENNReal.ofReal (finiteTransition R dual B s n z) *
        ENNReal.ofReal (finiteTransition R dual B t z m) := by
  rw [finiteTransition_comp hR hL dual B s t n m]
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg
    (finiteTransition_nonneg hR hL dual B s hs n z.val)
    (finiteTransition_nonneg hR hL dual B t ht z.val m))]
  simp_rw [ENNReal.ofReal_mul (finiteTransition_nonneg hR hL dual B s hs n _)]
  rw [Fin.sum_univ_eq_sum_range (fun z : ℕ => ENNReal.ofReal (finiteTransition R dual B s n z) *
    ENNReal.ofReal (finiteTransition R dual B t z m)) (B+1)]
  symm
  apply tsum_eq_sum
  intro z hz
  have hzB : B < z := by simp only [Finset.mem_range,not_lt] at hz; omega
  rw [finiteTransition_zero_above hR hL dual B s n z (Or.inr hzB),ENNReal.ofReal_zero,zero_mul]

/-- Monotone common-index products exhaust the product of two minimal
entries. This explicitly supplies the directed diagonal argument. -/
theorem iSup_mul_diagonal (f g : ℕ → ℝ≥0∞) (hf : Monotone f) (hg : Monotone g) :
    (⨆ B, f B) * (⨆ B, g B) = ⨆ B, f B * g B := by
  rw [ENNReal.iSup_mul]
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup₂_le
    intro B C
    exact (mul_le_mul' (hf (le_max_left B C)) (hg (le_max_right B C))).trans (le_iSup (fun D => f D * g D) (max B C))
  · apply iSup_le
    intro B
    exact le_iSup_of_le B (le_iSup_of_le B le_rfl)

/-- Genuine Chapman--Kolmogorov identity for the literal minimal kernel in
natural half-line coordinates. Both original and killed-dual parities are
included, without conservativity or any natural-boundary assumption. -/
theorem transitionMass_comp_nat {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n m : ℕ) :
    (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B (s+t) n m)) =
      ∑' z : ℕ, (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B s n z)) *
        (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B t z m)) := by
  simp_rw [iSup_mul_diagonal _ _ (finiteTransition_mass_monotone hR hL dual s hs n _)
    (finiteTransition_mass_monotone hR hL dual t ht _ m)]
  rw [CountableKernelExhaustion.tsum_iSup_of_monotone]
  · congr 1
    funext B
    exact finiteTransition_mass_comp hR hL dual B s t hs ht n m
  · intro B C hBC z
    exact mul_le_mul' (finiteTransition_mass_monotone hR hL dual s hs n z hBC)
      (finiteTransition_mass_monotone hR hL dual t ht z m hBC)

/-- Genuine minimal sub-Markov semigroup composition on the exact source
site type. The killed dual retains its loss at the wall; no total mass one
conclusion is inserted in this theorem. -/
theorem transitionMass_comp {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Site R.lattice) :
    transitionMass R dual (s+t) x y =
      ∑' z : Site R.lattice, transitionMass R dual s x z * transitionMass R dual t z y := by
  rw [← (RateRowSubMarkov.halfLineSiteEquiv R hL).tsum_eq
    (fun z => transitionMass R dual s x z * transitionMass R dual t z y)]
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  have hy : ((y.val.toNat : ℕ) : ℤ) = y.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using y.property)
  change (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B (s+t) x.val y.val)) =
    ∑' z : ℕ, (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B s x.val z)) *
      (⨆ B : ℕ, ENNReal.ofReal (finiteTransition R dual B t z y.val))
  simpa only [hx,hy] using transitionMass_comp_nat hR hL dual s t hs ht x.val.toNat y.val.toNat

end KM.MinimalSemigroup
