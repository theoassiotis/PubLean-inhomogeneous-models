module
public import KM.ReflectedDualLyapunov

                                                                            
                                                                             

                                                        
                                                                      
                                                                         
                                                                             
                                                                             
                                                                           
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators ENNReal Topology
namespace KM.ReflectedDualNatural
open ReflectedDualLyapunov NaturalBoundaryLyapunov

/-- Original positive-site mass through i; it excludes the normalization atom0. -/
def shiftedPrefix (R : Rates) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, weight R ((j + 1 : ℕ) : ℤ)

@[simp] theorem shiftedPrefix_zero (R : Rates) : shiftedPrefix R 0 = 0 := by simp [shiftedPrefix]

theorem shiftedPrefix_nonneg {R : Rates} (hR : PositiveRates R) (i : ℕ) :
    0 ≤ shiftedPrefix R i :=
  Finset.sum_nonneg fun j _ => (hR.weight_nat_pos (j + 1)).le

theorem originalPrefix_eq (R : Rates) (i : ℕ) :
    massPrefix R (i + 1) = 1 + shiftedPrefix R i := by
  induction i with
  | zero => simp [massPrefix,shiftedPrefix]
  | succ i ih =>
    rw [massPrefix_succ,ih]
    simp only [shiftedPrefix,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem shiftedPrefix_lower {R : Rates} (hR : PositiveRates R) {i : ℕ} (hi : 1 ≤ i) :
    weight R 1 ≤ shiftedPrefix R i := by
  have h := Finset.single_le_sum (f := fun j : ℕ => weight R ((j + 1 : ℕ) : ℤ))
    (fun j hj => (hR.weight_nat_pos (j + 1)).le)
    (show 0 ∈ Finset.range i by simp only [Finset.mem_range]; omega)
  simpa only [shiftedPrefix,Nat.zero_add,Nat.cast_one] using h

def comparisonConstant (R : Rates) : ℝ := 1 + (weight R 1)⁻¹

theorem comparisonConstant_pos {R : Rates} (hR : PositiveRates R) : 0 < comparisonConstant R := by
  have hp : 0 < weight R 1 := by simpa using hR.weight_nat_pos 1
  exact add_pos zero_lt_one (inv_pos.mpr hp)

theorem originalPrefix_bound {R : Rates} (hR : PositiveRates R) {i : ℕ} (hi : 1 ≤ i) :
    massPrefix R (i + 1) ≤ comparisonConstant R * shiftedPrefix R i := by
  have hp : 0 < weight R 1 := by simpa using hR.weight_nat_pos 1
  have h := mul_le_mul_of_nonneg_left (shiftedPrefix_lower hR hi) (inv_pos.mpr hp).le
  rw [inv_mul_cancel₀ hp.ne'] at h
  rw [originalPrefix_eq]
  unfold comparisonConstant
  nlinarith

/-- Pairwise normalization is performed over the real finite rate weights,
before Tonelli, so no cancellation of infinite ENNReal totals occurs. -/
theorem reflected_pair {R : Rates} (hR : PositiveRates R) (j i : ℕ) :
    ((reflectedDual R).birth j * weight (reflectedDual R) j)⁻¹ *
      weight (reflectedDual R) i =
        weight R ((j + 1 : ℕ) : ℤ) * (R.birth i * weight R i)⁻¹ := by
  rw [reflected_inverse_edge hR,weight_reflectedDual,dualWeight_eq_birth_inverse hR]
  have hb : R.birth 0 ≠ 0 := by simpa using (hR.birth_nat_pos 0).ne'
  push_cast
  field_simp [hb]

/-- Exact second auxiliary series after real normalization and nonnegative
Tonelli. The i=0 term is literally zero. -/
theorem reflected_secondSeries_eq_column {R : Rates} (hR : PositiveRates R) :
    secondSeries (reflectedDual R) =
      ∑' i : ℕ, ENNReal.ofReal ((R.birth i * weight R i)⁻¹ * shiftedPrefix R i) := by
  let F : ℕ → ℕ → ℝ≥0∞ := fun j i => if j < i then
    ENNReal.ofReal (weight R ((j + 1 : ℕ) : ℤ) * (R.birth i * weight R i)⁻¹) else 0
  have he : secondSeries (reflectedDual R) = ∑' j : ℕ, ∑' i : ℕ, F j i := by
    unfold secondSeries
    apply tsum_congr
    intro j
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    by_cases hj : j < i
    · simp only [F,hj,ite_true]
      rw [← ENNReal.ofReal_mul (inv_pos.mpr
        (mul_pos ((reflectedDual_positive hR).birth_nat_pos j)
          ((reflectedDual_positive hR).weight_nat_pos j))).le,reflected_pair hR]
    · simp only [F,hj,ite_false,mul_zero]
  rw [he,ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  rw [tsum_eq_sum (s := Finset.range i) (fun j hj => by
    have hji : ¬ j < i := by simpa only [Finset.mem_range] using hj
    exact ite_eq_right hji)]
  rw [ENNReal.ofReal_mul (inv_pos.mpr (mul_pos (hR.birth_nat_pos i) (hR.weight_nat_pos i))).le,
    shiftedPrefix,ENNReal.ofReal_sum_of_nonneg (fun j hj => (hR.weight_nat_pos (j + 1)).le),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show F j i = ENNReal.ofReal (weight R ((j + 1 : ℕ) : ℤ) *
      (R.birth i * weight R i)⁻¹) from ite_eq_left (Finset.mem_range.mp hj)]
  rw [ENNReal.ofReal_mul (hR.weight_nat_pos (j + 1)).le,mul_comm]

/-- The zero column vanishes; every remaining column is kept exactly. -/
theorem reflected_secondSeries_eq_tail {R : Rates} (hR : PositiveRates R) :
    secondSeries (reflectedDual R) = ∑' n : ℕ,
      ENNReal.ofReal ((R.birth (n + 1) * weight R (n + 1))⁻¹ * shiftedPrefix R (n + 1)) := by
  rw [reflected_secondSeries_eq_column hR,tsum_eq_zero_add' ENNReal.summable]
  simp only [shiftedPrefix_zero,mul_zero,ENNReal.ofReal_zero,zero_add,Nat.cast_add,Nat.cast_one]

/-- The original first series remains infinite after its finite origin term
is removed. -/
theorem original_increment_tail_eq_top {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) :
    (∑' n : ℕ, ENNReal.ofReal (increment R (n + 1))) = ∞ := by
  have htotal : (∑' n : ℕ, ENNReal.ofReal (increment R n)) = ∞ := by
    simpa only [increment_ofReal hR] using hN.1
  rw [tsum_eq_zero_add' ENNReal.summable] at htotal
  exact (ENNReal.add_eq_top.mp htotal).resolve_left ENNReal.ofReal_ne_top

/-- Every positive-index original first-series term is bounded by a finite
constant times its auxiliary second-series column. -/
theorem original_increment_bound {R : Rates} (hR : PositiveRates R)
    {i : ℕ} (hi : 1 ≤ i) :
    ENNReal.ofReal (increment R i) ≤ ENNReal.ofReal (comparisonConstant R) *
      ENNReal.ofReal ((R.birth i * weight R i)⁻¹ * shiftedPrefix R i) := by
  rw [← ENNReal.ofReal_mul (comparisonConstant_pos hR).le]
  apply ENNReal.ofReal_le_ofReal
  unfold increment
  calc
    _ ≤ (R.birth i * weight R i)⁻¹ * (comparisonConstant R * shiftedPrefix R i) :=
      mul_le_mul_of_nonneg_left (originalPrefix_bound hR hi)
        (inv_pos.mpr (mul_pos (hR.birth_nat_pos i) (hR.weight_nat_pos i))).le
    _ = _ := by ring

/-- The literal original first natural-boundary series forces the second
series of the reflected auxiliary chain to diverge. -/
theorem reflected_secondSeries_eq_top {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) : secondSeries (reflectedDual R) = ∞ := by
  have hbound : (∑' n : ℕ, ENNReal.ofReal (increment R (n + 1))) ≤
      ENNReal.ofReal (comparisonConstant R) * secondSeries (reflectedDual R) := by
    rw [reflected_secondSeries_eq_tail hR,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => original_increment_bound hR (i := n + 1) (by omega)
  have htop : ENNReal.ofReal (comparisonConstant R) * secondSeries (reflectedDual R) = ∞ := by
    apply top_unique
    simpa only [original_increment_tail_eq_top hR hN] using hbound
  by_contra hn
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) htop

/-- Full natural-boundary condition for the actual reflected auxiliary
rates, with both original literal series used and neither assumed anew. -/
theorem reflectedDual_naturalHalfLine {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) : NaturalHalfLine (reflectedDual R) := by
  change firstSeries (reflectedDual R) = ∞ ∧ secondSeries (reflectedDual R) = ∞
  exact ⟨reflected_firstSeries_eq_top hR hN,reflected_secondSeries_eq_top hR hN⟩

#print axioms reflected_secondSeries_eq_column
#print axioms original_increment_bound
#print axioms reflected_secondSeries_eq_top
#print axioms reflectedDual_naturalHalfLine

end KM.ReflectedDualNatural
