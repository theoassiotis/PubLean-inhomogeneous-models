module

public import KM.MixedLevelKernel
public import KM.CompactSameLevelCorrelations
public import KM.TwoRowGibbsEvolution

                                                                          
                                                                            
                                                                     
                                                                              
                                                                            
                                                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace KM.LowestMixedCorrelations
open BoundedPaths SpectralCoefficients MixedLevelKernel

@[simp] theorem dualCoeff_zero (E : Environment) (dual : Bool) (t : ℝ) (k : ℕ) :
    dualCoeff E dual t 0 k = (Q E.rates dual k).eval 0 := by
  simp [dualCoeff, ← coeff_zero_eq_eval_zero]

theorem moment_one_eq_kernel (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    moment E dual t 1 k = BoundedPaths.kernel E dual t (some 0) (some k) := by
  rw [SpectralTransition.kernel_eq_integral E dual
    (BoundedSpectralMeasure.active_specification E dual)
    (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual) t ht 0 k]
  simp [moment, Q_zero]

theorem crossIntegral_original_dual_zero (E : Environment) (x y : ℕ) :
    crossIntegral E false true 0 x y =
      if x ≤ y then (weight E.rates x : ℂ) else 0 := by
  have hp (dual : Bool) (n : ℕ) (s : ℝ) :
      polyValue E.rates dual n (s : ℂ) = (((Q E.rates dual n).eval s : ℝ) : ℂ) :=
    Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) s
  simp only [crossIntegral, activeRates, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one,
    hp, BoundedSpectralMeasure.activeMeasure]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have he : (fun s => (Q E.rates false x).eval s * (Q E.rates true y).eval s) =
      (fun s => (Q E.rates true y).eval s * (Q E.rates false x).eval s) := by
    funext s
    ring
  rw [he, integral_Q_true_mul_Q_false E.positive E.halfLine (BoundedSpectralMeasure.specification E)]
  split_ifs <;> simp

theorem finiteSum_one (E : Environment) (rowDual colDual : Bool) (t : ℝ) (x y : ℕ) :
    finiteSum E rowDual colDual t 1 1 x y =
      moment E rowDual t 1 x * (Q E.rates colDual y).eval 0 := by
  simp [finiteSum]

/-- The original diagonal is the actual reflecting transition from zero. -/
theorem kernel_original_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.original 0,x) (.original 0,x) =
      (BoundedPaths.kernel E false t (some 0) (some x) : ℂ) := by
  rw [kernel_down_eq_finiteSum E (.original 0) (.original 0) t x x (by rfl) hr]
  change (finiteSum E false false t 1 1 x x : ℂ) = _
  rw [finiteSum_one, Q_false_eval_zero E.positive E.halfLine, mul_one, moment_one_eq_kernel E false t ht]

/-- The dual diagonal is the actual killed transition multiplied by its
positive harmonic function, rather than a second transform of that law. -/
theorem kernel_dual_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.dual 0,y) (.dual 0,y) =
      ((BoundedPaths.kernel E true t (some 0) (some y) * (Q E.rates true y).eval 0 : ℝ) : ℂ) := by
  rw [kernel_down_eq_finiteSum E (.dual 0) (.dual 0) t y y (by rfl) hr]
  change (finiteSum E true true t 1 1 y y : ℂ) = _
  rw [finiteSum_one, moment_one_eq_kernel E true t ht]

theorem kernel_original_dual_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.original 0,x) (.dual 0,y) =
      ((BoundedPaths.kernel E false t (some 0) (some x) * (Q E.rates true y).eval 0 : ℝ) : ℂ) -
        if x ≤ y then (weight E.rates x : ℂ) else 0 := by
  rw [kernel_adjacent_up_eq E 0 t x y hr, finiteSum_one,
    moment_one_eq_kernel E false t ht, crossIntegral_original_dual_zero]

theorem kernel_dual_original_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r (.dual 0,y) (.original 0,x) =
      (BoundedPaths.kernel E true t (some 0) (some y) : ℂ) := by
  rw [kernel_down_eq_finiteSum E (.dual 0) (.original 0) t y x (by decide) hr]
  change (finiteSum E true false t 1 1 y x : ℂ) = _
  rw [finiteSum_one, Q_false_eval_zero E.positive E.halfLine, mul_one, moment_one_eq_kernel E true t ht]

/-- The two observations occupy different source levels, even when x=y. -/
def pairPoints (x y : ℕ) : Fin 2 → Point := ![(.original 0,x), (.dual 0,y)]

theorem pair_kernel_determinant (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    (Matrix.of fun i j : Fin 2 => KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
      (pairPoints x y i) (pairPoints x y j)).det =
      if x ≤ y then ((weight E.rates x * BoundedPaths.kernel E true t (some 0) (some y) : ℝ) : ℂ) else 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, pairPoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [kernel_original_zero E t ht x hr, kernel_dual_zero E t ht y hr,
    kernel_original_dual_zero E t ht x y hr, kernel_dual_original_zero E t ht x y hr]
  split_ifs <;> push_cast <;> ring

/-- Exact two-coordinate event mass under the actual canonical depth-two law.
The diagonal, wall and forbidden x>y cases are inherited from the proved
actual push-block evolution, not posited as a Gibbs preservation premise. -/
theorem canonical_pair_mass (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    CanonicalGibbsLaw.dualMeasure E 0 t ht {a | a 0 0 = x ∧ a 1 0 = y} =
      if x ≤ y then ENNReal.ofReal (BoundedPaths.kernel E true t (some 0) (some y)) *
        ENNReal.ofReal (weight E.rates x) else 0 := by
  let μ := CanonicalGibbsLaw.dualMeasure E 0 t ht
  have ha : ∀ᵐ a ∂μ, Admissible a :=
    (mem_ae_iff_prob_eq_one (Set.to_countable {a : State 2 | Admissible a}).measurableSet).2
      (CanonicalGibbsLaw.dualMeasure_admissible E 0 t ht)
  have he : {a : State 2 | a 0 0 = x ∧ a 1 0 = y} =ᵐ[μ]
      {TwoRowGibbsGenerator.twoRowState x y} := by
    filter_upwards [ha] with a ha
    apply propext
    change (a 0 0 = x ∧ a 1 0 = y) ↔ a = TwoRowGibbsGenerator.twoRowState x y
    constructor
    · rintro ⟨hx, hy⟩
      have h := TwoRowGibbsEvolution.twoRowState_of_admissible a ha
      rw [hx, hy] at h
      exact h.symm
    · rintro rfl
      simp
  change μ _ = _
  rw [measure_congr he]
  change (CanonicalGibbsLaw.dual E 0 t ht).toMeasure {TwoRowGibbsGenerator.twoRowState x y} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← MultilevelCanonicalGibbs.dual_mass E 0 t ht,
    TwoRowGibbsEvolution.packed_kernel_twoRow E t ht x y]

/-- Literal occupied-point event of the actual infinite process has the
untransformed killed-dual two-row density. -/
theorem infinite_pair_mass (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    InfiniteAlternating.fixedTimeLaw E t {a | ∀ i : Fin 2, Occupied a (pairPoints x y i)} =
      if x ≤ y then ENNReal.ofReal (BoundedPaths.kernel E true t (some 0) (some y)) *
        ENNReal.ofReal (weight E.rates x) else 0 := by
  have he : (restrictArray 2) ⁻¹' {a : State 2 | a 0 0 = x ∧ a 1 0 = y} =
      {a | ∀ i : Fin 2, Occupied a (pairPoints x y i)} := by
    ext a
    simp [pairPoints, Fin.forall_fin_two, Occupied, Level.second, Level.height,
      restrictArray]
  have h := congrArg (fun μ : Measure (State 2) => μ {a | a 0 0 = x ∧ a 1 0 = y})
    (CountableGibbsCorrelations.dual_restriction_measure E 0 t ht)
  rw [Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _)
    (Set.to_countable _).measurableSet, he, canonical_pair_mass E t ht x y] at h
  exact h

/-- Actual lowest mixed two-point correlation: both observation directions,
the wall x=0 or y=0, time zero and the forbidden x>y sector are included. -/
theorem process_correlations (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    ((InfiniteAlternating.fixedTimeLaw E t).real
      {a | ∀ i : Fin 2, Occupied a (pairPoints x y i)} : ℂ) =
      (Matrix.of fun i j : Fin 2 => KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
        (pairPoints x y i) (pairPoints x y j)).det := by
  rw [Measure.real, infinite_pair_mass E t ht x y, pair_kernel_determinant E t ht x y hr]
  have hq := (BoundedPaths.kernel_stochasticSemigroup E true).1 t ht (some 0) (some y)
  have hp := (E.positive.weight_nat_pos x).le
  split_ifs <;> simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp, mul_comm]

                                                                       
                                                                       
                                                                         
theorem compact_packedLaw_correlations {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) {r : ℝ} (hr : GoodRadius w r)
    {μ : Measure InfiniteState} (hμ : PackedLaw R t μ) :
    (μ.real {a | ∀ i : Fin 2, Occupied a (pairPoints x y i)} : ℂ) =
      (Matrix.of fun i j : Fin 2 => KM.kernel R w t r
        (pairPoints x y i) (pairPoints x y j)).det := by
  let E := CompactPaths.environment hR hL hw hc
  have hew : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : GoodRadius (BoundedSpectralMeasure.measure E) r := by rwa [← hew]
  have h := process_correlations E t ht x y hr'
  rw [← hew] at h
  have heμ := CompactCorrelationLimits.packedLaw_eq_fixedTimeLaw hR hL hw hc t ht hμ
  rw [← heμ] at h
  exact h

#print axioms crossIntegral_original_dual_zero
#print axioms pair_kernel_determinant
#print axioms canonical_pair_mass
#print axioms infinite_pair_mass
#print axioms process_correlations
#print axioms compact_packedLaw_correlations
end KM.LowestMixedCorrelations
