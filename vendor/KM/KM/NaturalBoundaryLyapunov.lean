module

public import KM.RateLemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

                                                                         
                                                                          
                                                                            
                                                          

                                                                         
                                                                             
                                                                        
                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped BigOperators ENNReal
namespace KM.NaturalBoundaryLyapunov

def massPrefix (R : Rates) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, weight R i

def increment (R : Rates) (j : ℕ) : ℝ :=
  (R.birth j * weight R j)⁻¹ * massPrefix R (j+1)

def potential (R : Rates) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, increment R j

@[simp] theorem massPrefix_zero (R : Rates) : massPrefix R 0 = 0 := by simp [massPrefix]
@[simp] theorem massPrefix_succ (R : Rates) (n : ℕ) :
    massPrefix R (n+1) = massPrefix R n + weight R n := by
  exact Finset.sum_range_succ _ _

@[simp] theorem potential_zero (R : Rates) : potential R 0 = 0 := by simp [potential]
@[simp] theorem potential_succ (R : Rates) (n : ℕ) :
    potential R (n+1) = potential R n + increment R n := by
  exact Finset.sum_range_succ _ _

theorem massPrefix_nonneg {R : Rates} (hR : PositiveRates R) (n : ℕ) : 0 ≤ massPrefix R n :=
  Finset.sum_nonneg fun i _ => (hR.weight_nat_pos i).le

theorem massPrefix_succ_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    0 < massPrefix R (n+1) := by
  rw [massPrefix_succ]
  exact add_pos_of_nonneg_of_pos (massPrefix_nonneg hR n) (hR.weight_nat_pos n)

theorem increment_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) : 0 < increment R n :=
  mul_pos (inv_pos.mpr (mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n)))
    (massPrefix_succ_pos hR n)

theorem potential_nonneg {R : Rates} (hR : PositiveRates R) (n : ℕ) : 0 ≤ potential R n :=
  Finset.sum_nonneg fun j _ => (increment_pos hR j).le

theorem potential_strictMono {R : Rates} (hR : PositiveRates R) : StrictMono (potential R) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [potential_succ]
  exact lt_add_of_pos_right _ (increment_pos hR n)

theorem birth_increment {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    R.birth n * increment R n = massPrefix R (n+1) / weight R n := by
  unfold increment
  field_simp [(hR.birth_nat_pos n).ne',(hR.weight_nat_pos n).ne']

theorem death_increment_succ {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    R.death ((n : ℤ)+1) * increment R n = massPrefix R (n+1) / weight R (n+1) := by
  have hb : R.birth n * weight R n = R.death ((n : ℤ)+1) * weight R (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hR.weight_nat_detailed_balance n
  unfold increment
  rw [hb]
  field_simp [(hR.death_nat_succ_pos n).ne',(hR.weight_nat_pos (n+1)).ne']

/-- Exact generator value, with the reflecting death-at-zero convention.
The predecessor at zero is harmless because its death rate is literally0. -/
theorem generator_potential {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    R.birth n * (potential R (n+1)-potential R n) +
      R.death n * (potential R (n-1)-potential R n) = 1 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    rw [hR.2.2 hL]
    simp only [zero_mul,add_zero,potential_succ,add_sub_cancel_left]
    simpa [massPrefix] using birth_increment hR 0
  | succ n =>
    have hplus : potential R (n+1+1)-potential R (n+1) = increment R (n+1) := by
      rw [potential_succ]
      ring
    have hminus : potential R (n+1-1)-potential R (n+1) = -increment R n := by
      rw [Nat.add_sub_cancel,potential_succ]
      ring
    rw [hplus,hminus,mul_neg,birth_increment hR (n+1)]
    rw [Nat.cast_add,Nat.cast_one,death_increment_succ hR n,← sub_eq_add_neg,← sub_div,
      massPrefix_succ]
    simp only [add_sub_cancel_left]
    exact div_self (hR.weight_nat_pos (n+1)).ne'

theorem increment_ofReal {R : Rates} (hR : PositiveRates R) (j : ℕ) :
    ENNReal.ofReal (increment R j) = ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
      ∑ i ∈ Finset.range (j+1), ENNReal.ofReal (weight R i) := by
  rw [increment,ENNReal.ofReal_mul (inv_nonneg.mpr
    (mul_pos (hR.birth_nat_pos j) (hR.weight_nat_pos j)).le)]
  rw [massPrefix,ENNReal.ofReal_sum_of_nonneg (fun i _ => (hR.weight_nat_pos i).le)]

/-- The literal first natural-boundary series forces this actual
potential to grow to infinity; there is no bounded-rate replacement. -/
theorem potential_tendsto_atTop {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) : Tendsto (potential R) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (increment_pos hR n).le)).mp
  intro hs
  apply hs.tsum_ofReal_ne_top
  simpa only [increment_ofReal hR] using hN.1

end KM.NaturalBoundaryLyapunov
