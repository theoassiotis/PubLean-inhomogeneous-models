module
public import KM.BoundedKarlinMcGregor

                                                                        
                                                                          
                                                                           

                                                                             
                                                                       
                                                                          
                                                                           
                                                                           
                                                                           
                                                                           
                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator
namespace KM.BoundedRateLocalization

/-- Actual localized rates, equal to the original rates on [0,N], with
unit tail rates. The original reflecting wall is preserved. -/
def localizedRates (R : Rates) (N : ℕ) : Rates where
  lattice := .halfLine
  birth x := if 0 ≤ x ∧ x ≤ N then R.birth x else 1
  death x := if 0 ≤ x ∧ x ≤ N then R.death x else 1

@[simp] theorem localizedRates_halfLine (R : Rates) (N : ℕ) :
    (localizedRates R N).lattice = .halfLine := rfl

theorem localizedRates_birth (R : Rates) (N : ℕ) (x : ℤ) (hx : 0 ≤ x) (hN : x ≤ N) :
    (localizedRates R N).birth x = R.birth x := ite_eq_left ⟨hx,hN⟩

theorem localizedRates_death (R : Rates) (N : ℕ) (x : ℤ) (hx : 0 ≤ x) (hN : x ≤ N) :
    (localizedRates R N).death x = R.death x := ite_eq_left ⟨hx,hN⟩

private theorem death_nat_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) (n : ℕ) :
    0 ≤ R.death n := by
  cases n with
  | zero => simpa only [Nat.cast_zero,hR.2.2 hL] using (le_refl (0 : ℝ))
  | succ n => exact (hR.2.1 _ (Or.inr (by omega)) (Or.inr (by omega))).le

theorem localizedRates_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) (N : ℕ) :
    PositiveRates (localizedRates R N) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hx0 : 0 ≤ x := by simpa [InLattice,localizedRates] using hx
    unfold localizedRates
    dsimp only
    split_ifs with h
    · exact hR.1 x (Or.inr hx0)
    · norm_num
  · intro x hx hne
    have hx0 : 0 ≤ x := by simpa [InLattice,localizedRates] using hx
    have hxne : x ≠ 0 := by simpa [localizedRates] using hne
    unfold localizedRates
    dsimp only
    split_ifs with h
    · exact hR.2.1 x (Or.inr hx0) (Or.inr hxne)
    · norm_num
  · intro _h
    rw [localizedRates_death R N 0 le_rfl (by positivity)]
    exact hR.2.2 hL

/-- Explicit finite localization clock. -/
def localizationClock (R : Rates) (N : ℕ) : ℝ :=
  2 + (∑ i ∈ Finset.range (N+1), R.birth i) + ∑ i ∈ Finset.range (N+1), R.death i

private theorem birth_sum_nonneg {R : Rates} (hR : PositiveRates R) (N : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (N+1), R.birth i :=
  Finset.sum_nonneg fun i _hi => (hR.1 i (Or.inr (Int.natCast_nonneg i))).le

private theorem death_sum_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) (N : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (N+1), R.death i :=
  Finset.sum_nonneg fun i _hi => death_nat_nonneg hR hL i

theorem localizationClock_pos {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) (N : ℕ) :
    0 < localizationClock R N := by
  unfold localizationClock
  linarith [birth_sum_nonneg hR N,death_sum_nonneg hR hL N]

private theorem localized_birth_bound {R : Rates} (hR : PositiveRates R) (N n : ℕ) :
    (localizedRates R N).birth n ≤ 1 + ∑ i ∈ Finset.range (N+1), R.birth i := by
  by_cases hn : n ≤ N
  · rw [localizedRates_birth R N n (by positivity) (by exact_mod_cast hn)]
    have h := Finset.single_le_sum (s := Finset.range (N+1))
      (fun i _hi => (hR.1 i (Or.inr (Int.natCast_nonneg i))).le) (show n ∈ Finset.range (N+1) by simp; omega)
    linarith
  · simp only [localizedRates,Int.natCast_nonneg,true_and,Int.ofNat_le,hn,ite_false]
    linarith [birth_sum_nonneg hR N]

private theorem localized_death_bound {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) (N n : ℕ) :
    (localizedRates R N).death n ≤ 1 + ∑ i ∈ Finset.range (N+1), R.death i := by
  by_cases hn : n ≤ N
  · rw [localizedRates_death R N n (by positivity) (by exact_mod_cast hn)]
    have h := Finset.single_le_sum (s := Finset.range (N+1))
      (fun i _hi => death_nat_nonneg hR hL i) (show n ∈ Finset.range (N+1) by simp; omega)
    linarith
  · simp only [localizedRates,Int.natCast_nonneg,true_and,Int.ofNat_le,hn,ite_false]
    linarith [death_sum_nonneg hR hL N]

/-- Actual bounded positive environment constructed from each finite prefix. -/
def environment (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine) (N : ℕ) :
    BoundedPaths.Environment where
  rates := localizedRates R N
  halfLine := rfl
  positive := localizedRates_positive hR hL N
  clock := localizationClock R N
  clock_pos := localizationClock_pos hR hL N
  original_bound n := by
    unfold localizationClock
    linarith [localized_birth_bound hR N n,localized_death_bound hR hL N n]
  dual_bound n := by
    have hd := localized_death_bound hR hL N (n+1)
    have hb := localized_birth_bound hR N n
    simp only [Nat.cast_add,Nat.cast_one] at hd
    unfold localizationClock
    linarith

/-- Exact agreement of every finite-box generator, including the one-step
shift in dual birth rates. -/
theorem boxGenerator_eq_localized (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (B N : ℕ) (hBN : B+1 ≤ N) :
    boxGenerator R dual B = boxGenerator (localizedRates R N) dual B := by
  ext i j
  change generator R dual (boxSite B i) (boxSite B j) =
    generator (localizedRates R N) dual (boxSite B i) (boxSite B j)
  have hi : boxSite B i ≤ (B : ℤ) := by have := i.isLt; dsimp [boxSite]; omega
  by_cases hx : 0 ≤ boxSite B i
  · have hN : boxSite B i ≤ (N : ℤ) := by omega
    have hN1 : boxSite B i+1 ≤ (N : ℤ) := by omega
    have hb : (activeRates (localizedRates R N) dual).birth (boxSite B i) =
        (activeRates R dual).birth (boxSite B i) := by
      cases dual
      · exact localizedRates_birth R N _ hx hN
      · exact localizedRates_death R N _ (by omega) hN1
    have hd : (activeRates (localizedRates R N) dual).death (boxSite B i) =
        (activeRates R dual).death (boxSite B i) := by
      cases dual
      · exact localizedRates_death R N _ hx hN
      · exact localizedRates_birth R N _ hx hN
    simp only [generator,hL,localizedRates_halfLine,InLattice,reduceCtorEq,false_or]
    rw [hb,hd]
  · simp [generator,hL,localizedRates_halfLine,InLattice,hx]

/-- Exact actual finite transition equality for both parities and all real
times and endpoints. -/
theorem finiteTransition_eq_localized (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (B N : ℕ) (hBN : B+1 ≤ N) (t : ℝ) (x y : ℤ) :
    finiteTransition R dual B t x y = finiteTransition (localizedRates R N) dual B t x y := by
  simp only [finiteTransition,boxGenerator_eq_localized R hL dual B N hBN]

/-- Every actual finite-box entry is nonnegative without a global rate bound. -/
theorem finiteTransition_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    0 ≤ finiteTransition R dual B t n m := by
  rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  exact BoundedKarlinMcGregor.finiteTransition_nonneg_nat (environment R hR hL (B+1)) dual B t ht n m

/-- Every actual finite-box entry is at most one, by an actual bounded
extension and its finite path-law comparison. -/
theorem finiteTransition_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    finiteTransition R dual B t n m ≤ 1 := by
  rw [finiteTransition_eq_localized R hL dual B (B+1) le_rfl]
  let E := environment R hR hL (B+1)
  change finiteTransition E.rates dual B t n m ≤ 1
  by_cases hn : n ≤ B
  · by_cases hm : m ≤ B
    · rw [FiniteBoxComparison.finiteTransition_eq_pathLaw_box E dual B t ht ⟨n,by omega⟩ ⟨m,by omega⟩]
      exact measureReal_le_one
    · rw [FiniteBoxComparison.finiteTransition_zero_outside E dual B t n m (Or.inr (by omega))]
      norm_num
  · rw [FiniteBoxComparison.finiteTransition_zero_outside E dual B t n m (Or.inl (by omega))]
    norm_num

/-- Two finite boxes are compared inside the same actual bounded extension. -/
theorem finiteTransition_mass_monotone {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    Monotone (fun B : ℕ => ENNReal.ofReal (finiteTransition R dual B t n m)) := by
  intro B C hBC
  dsimp only
  rw [finiteTransition_eq_localized R hL dual B (C+1) (by omega),
    finiteTransition_eq_localized R hL dual C (C+1) le_rfl]
  let E := environment R hR hL (C+1)
  change ENNReal.ofReal (finiteTransition E.rates dual B t n m) ≤
    ENNReal.ofReal (finiteTransition E.rates dual C t n m)
  rw [FiniteBoxComparison.ofReal_finiteTransition_eq_pathLaw_box E dual B t ht,
    FiniteBoxComparison.ofReal_finiteTransition_eq_pathLaw_box E dual C t ht]
  exact measure_mono (FiniteBoxComparison.jointEvent_box_monotone t m hBC)

/-- Every entry of the actual minimal kernel is finite, for any positive
reflecting half-line rates. No natural-boundary condition is needed. -/
theorem transitionMass_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    transitionMass R dual t x y ≤ 1 := by
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  have hy : ((y.val.toNat : ℕ) : ℤ) = y.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using y.property)
  apply iSup_le
  intro B
  rw [← hx,← hy]
  exact ENNReal.ofReal_le_one.mpr (finiteTransition_le_one hR hL dual B t ht x.val.toNat y.val.toNat)

theorem transition_finite {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) :
    TransitionFinite R := by
  intro dual t ht x y
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (transitionMass_le_one hR hL dual t ht x y)

/-- Actual finite entries converge monotonically to the finite minimal
transition, without a global bound on the original rate array. -/
theorem finiteTransition_tendsto {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Tendsto (fun B : ℕ => finiteTransition R dual B t x.val y.val) atTop
      (𝓝 (transition R dual t x y)) := by
  have hx : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using x.property)
  have hy : ((y.val.toNat : ℕ) : ℤ) = y.val := Int.toNat_of_nonneg (by simpa [InLattice,hL] using y.property)
  have hm : Monotone (fun B : ℕ => ENNReal.ofReal (finiteTransition R dual B t x.val y.val)) := by
    simpa only [hx,hy] using finiteTransition_mass_monotone hR hL dual t ht x.val.toNat y.val.toNat
  have h := (ENNReal.tendsto_toReal (transition_finite hR hL dual t ht x y)).comp (tendsto_atTop_iSup hm)
  change Tendsto (fun B : ℕ => (ENNReal.ofReal (finiteTransition R dual B t x.val y.val)).toReal) atTop
    (𝓝 (transition R dual t x y)) at h
  have hn (B : ℕ) : 0 ≤ finiteTransition R dual B t x.val y.val := by
    simpa only [hx,hy] using finiteTransition_nonneg hR hL dual B t ht x.val.toNat y.val.toNat
  simpa only [ENNReal.toReal_ofReal (hn _)] using h

end KM.BoundedRateLocalization
