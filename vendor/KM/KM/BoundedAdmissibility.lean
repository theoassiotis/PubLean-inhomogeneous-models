module

public import KM.CompactPaths
public import KM.RateLemmas

                                                                            
                                                                           
                                   

                                                                            
                                                                            
                                                                           
                                                                      
                                                         
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM.BoundedPaths

private theorem birth_le_clock (E : Environment) (n : ℕ) : E.rates.birth n ≤ E.clock := by
  linarith [E.original_bound n, original_death_nonneg E n]

private theorem death_succ_le_clock (E : Environment) (n : ℕ) :
    E.rates.death ((n : ℤ) + 1) ≤ E.clock := by
  linarith [E.dual_bound n, (original_birth_pos E n).le]

/-- Every summand in the first natural-boundary series dominates 1/clock. -/
theorem natural_first_summand_lower (E : Environment) (j : ℕ) :
    ENNReal.ofReal E.clock⁻¹ ≤
      ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹) *
        ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal (weight E.rates i) := by
  have hb := E.positive.birth_nat_pos j
  have hp := E.positive.weight_nat_pos j
  have hr : E.clock⁻¹ ≤ (E.rates.birth j * weight E.rates j)⁻¹ * weight E.rates j := by
    have he : (E.rates.birth j * weight E.rates j)⁻¹ * weight E.rates j =
        (E.rates.birth j)⁻¹ := by field_simp
    rw [he]
    exact inv_anti₀ hb (birth_le_clock E j)
  calc
    ENNReal.ofReal E.clock⁻¹ ≤
        ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹ * weight E.rates j) :=
      ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹) *
        ENNReal.ofReal (weight E.rates j) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hb hp).le)
    _ ≤ _ := by
      apply mul_le_mul_right
      exact Finset.single_le_sum (f := fun i : ℕ => ENNReal.ofReal (weight E.rates i)) (fun i _ => (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (weight E.rates i) from bot_le))
        (show j ∈ Finset.range (j + 1) by simp)

/-- The infinite inner tail in the second boundary series already contains
the next weight, and detailed balance cancels it against the denominator. -/
theorem natural_second_summand_lower (E : Environment) (j : ℕ) :
    ENNReal.ofReal E.clock⁻¹ ≤
      ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹) *
        ∑' i : ℕ, if j < i then ENNReal.ofReal (weight E.rates i) else 0 := by
  have hb := E.positive.birth_nat_pos j
  have hp := E.positive.weight_nat_pos (j + 1)
  have hd := E.positive.death_nat_succ_pos j
  have hbal : E.rates.birth j * weight E.rates j =
      E.rates.death ((j : ℤ) + 1) * weight E.rates (j + 1) := by
    have h := E.positive.weight_nat_detailed_balance j
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  have hr : E.clock⁻¹ ≤
      (E.rates.birth j * weight E.rates j)⁻¹ * weight E.rates (j + 1) := by
    rw [hbal]
    have he : (E.rates.death ((j : ℤ) + 1) * weight E.rates (j + 1))⁻¹ *
        weight E.rates (j + 1) = (E.rates.death ((j : ℤ) + 1))⁻¹ := by
      field_simp
      apply div_self
      simpa only [Nat.cast_add, Nat.cast_one] using ne_of_gt hp
    rw [he]
    exact inv_anti₀ hd (death_succ_le_clock E j)
  calc
    ENNReal.ofReal E.clock⁻¹ ≤
        ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹ * weight E.rates (j + 1)) :=
      ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal ((E.rates.birth j * weight E.rates j)⁻¹) *
        ENNReal.ofReal (weight E.rates (j + 1)) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hb (E.positive.weight_nat_pos j)).le)
    _ ≤ _ := by
      apply mul_le_mul_right
      simpa using (ENNReal.le_tsum (f := fun i : ℕ =>
        if j < i then ENNReal.ofReal (weight E.rates i) else 0) (j + 1))

private theorem tsum_eq_top_of_uniform_lower {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : 0 < c) (h : ∀ j, c ≤ f j) : ∑' j, f j = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc.ne').symm
    _ ≤ ∑' j, f j := ENNReal.tsum_le_tsum h

/-- Bounded positive reflecting rates satisfy both literal positive-series
natural-boundary conditions (8),(9), without using a process criterion. -/
theorem Environment.naturalHalfLine (E : Environment) : NaturalHalfLine E.rates := by
  constructor
  · exact tsum_eq_top_of_uniform_lower (ENNReal.ofReal_pos.mpr (inv_pos.mpr E.clock_pos))
      (natural_first_summand_lower E)
  · exact tsum_eq_top_of_uniform_lower (ENNReal.ofReal_pos.mpr (inv_pos.mpr E.clock_pos))
      (natural_second_summand_lower E)

/-- The numerical bounded environment discharges the actual source
admissibility predicate, rather than assuming an admissibility package. -/
theorem Environment.admissibleRates (E : Environment) : AdmissibleRates E.rates := by
  refine ⟨E.positive, ?_⟩
  simpa only [E.halfLine] using E.naturalHalfLine

/-- Every dual-determinacy summand has the explicit positive lower bound
λ(0)/clock, using the prefix terms at indices zero and j. -/
theorem dual_determinate_summand_lower (E : Environment) (j : ℕ) :
    ENNReal.ofReal (E.rates.birth 0 / E.clock) ≤
      ENNReal.ofReal (dualWeight E.rates j) *
        (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (weight E.rates k)) ^ 2 := by
  let S : ℝ := ∑ k ∈ Finset.range (j + 1), weight E.rates k
  have h1 : 1 ≤ S := by
    have h := Finset.single_le_sum (f := fun k : ℕ => weight E.rates k)
      (fun k _ => (E.positive.weight_nat_pos k).le)
      (show 0 ∈ Finset.range (j + 1) by simp)
    simpa only [Nat.cast_zero, weight_zero] using h
  have hj : weight E.rates j ≤ S :=
    Finset.single_le_sum (f := fun k : ℕ => weight E.rates k)
      (fun k _ => (E.positive.weight_nat_pos k).le)
      (show j ∈ Finset.range (j + 1) by simp)
  have hs0 : 0 ≤ S := le_trans zero_le_one h1
  have hs2 : weight E.rates j ≤ S ^ 2 := by nlinarith
  have hb := E.positive.birth_nat_pos j
  have hd := E.positive.dualWeight_nat_pos j
  have hmul : dualWeight E.rates j * weight E.rates j = E.rates.birth 0 / E.rates.birth j := by
    apply (eq_div_iff hb.ne').2
    have h := dualWeight_birth_weight_nat E.positive j
    nlinarith [h]
  have hr : E.rates.birth 0 / E.clock ≤ dualWeight E.rates j * S ^ 2 := by
    calc
      E.rates.birth 0 / E.clock ≤ E.rates.birth 0 / E.rates.birth j :=
        div_le_div_of_nonneg_left (E.positive.birth_nat_pos 0).le hb (birth_le_clock E j)
      _ = dualWeight E.rates j * weight E.rates j := hmul.symm
      _ ≤ dualWeight E.rates j * S ^ 2 := mul_le_mul_of_nonneg_left hs2 hd.le
  have hsum : (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (weight E.rates k)) =
      ENNReal.ofReal S :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => (E.positive.weight_nat_pos k).le)).symm
  rw [hsum, ← ENNReal.ofReal_pow hs0 2, ← ENNReal.ofReal_mul hd.le]
  exact ENNReal.ofReal_le_ofReal hr

/-- Bounded positive half-line rates directly satisfy the literal §6 dual
moment determinacy series, independently of spectral-measure existence. -/
theorem Environment.dualDeterminate (E : Environment) : DualDeterminate E.rates :=
  tsum_eq_top_of_uniform_lower (ENNReal.ofReal_pos.mpr
    (div_pos (E.positive.birth_nat_pos 0) E.clock_pos)) (dual_determinate_summand_lower E)

end KM.BoundedPaths

namespace KM.CompactPaths

/-- An actual compact spectral measure forces the original rates to satisfy
the full source admissibility predicate. This is conditional on the supplied
measure, not an existence assertion. -/
theorem admissibleRates {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : AdmissibleRates R :=
  (environment hR hL hw hc).admissibleRates

/-- The same compact spectral input supplies the §6 dual-determinacy series. -/
theorem dualDeterminate {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : DualDeterminate R :=
  (environment hR hL hw hc).dualDeterminate

end KM.CompactPaths
