module

public import KM.WeightedMomentBounds
public import KM.FiniteTransferPropagation

                                                                             
                                                                           
                                                                          
                                                                    

                                                        
                                                                     
                                                                      
                                                                       
                                                                            
                                                                         
                                                                             
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.WeightedTransferBounds
open WeightedMomentBounds FiniteTransferPropagation SpectralCoefficients

/-- Zero-based physical level parity: original at 0, dual at 1. -/
def parity (l : ℕ) : Bool := decide (l % 2 = 1)

/-- One-step Lyapunov column bound with the exact physical level indexing. -/
theorem positiveStep_column_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B l : ℕ) (b : Fin B) :
    (∑ a : Fin B, positiveStep R B l a b * (Q R (parity l) a.val).eval (-1)) ≤
      growthConstant R * (Q R (parity (l + 1)) b.val).eval (-1) := by
  by_cases hl : (l + 1) % 2 = 1
  · have hl0 : l % 2 = 0 := by omega
    simpa only [positiveStep, step, hl, ite_true, parity, hl0, Nat.zero_ne_one,
      decide_false, decide_true] using sameReal_column_bound hR hL B b
  · have hl1 : l % 2 = 1 := by omega
    have hl0 : (l + 1) % 2 = 0 := by omega
    simpa only [positiveStep, step, hl, ite_false, parity, hl1, hl0, Nat.zero_ne_one,
      decide_false, decide_true] using upReal_column_bound hR hL B b

/-- The actual positive transfer product has a weighted column bound
independent of the site cutoff B. -/
theorem positiveProduct_column_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B l m : ℕ) (b : Fin B) :
    (∑ a : Fin B, positiveProduct R B l m a b * (Q R (parity l) a.val).eval (-1)) ≤
      growthConstant R ^ m * (Q R (parity (l + m)) b.val).eval (-1) := by
  induction m generalizing l with
  | zero => simp [positiveProduct_zero, Matrix.one_apply]
  | succ m ih =>
    rw [positiveProduct_succ]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ z : Fin B, positiveProduct R B (l + 1) m z b *
          (∑ a : Fin B, positiveStep R B l a z * (Q R (parity l) a.val).eval (-1)) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ ≤ ∑ z : Fin B, positiveProduct R B (l + 1) m z b *
          (growthConstant R * (Q R (parity (l + 1)) z.val).eval (-1)) := by
        apply Finset.sum_le_sum
        intro z hz
        exact mul_le_mul_of_nonneg_left (positiveStep_column_bound hR hL B l z)
          (positiveProduct_nonneg R B (l + 1) m z b)
      _ = growthConstant R * (∑ z : Fin B,
          positiveProduct R B (l + 1) m z b * (Q R (parity (l + 1)) z.val).eval (-1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ ≤ growthConstant R *
          (growthConstant R ^ m * (Q R (parity ((l + 1) + m)) b.val).eval (-1)) :=
        mul_le_mul_of_nonneg_left (ih (l + 1)) (growthConstant_pos R).le
      _ = _ := by
        rw [show (l + 1) + m = l + (m + 1) by omega, pow_succ]
        ring

/-- Removing a single starting weight preserves the terminal Lyapunov bound,
since the genuine starting polynomial is at least one. -/
theorem positiveProduct_entry_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B l m : ℕ) (a b : Fin B) :
    positiveProduct R B l m a b ≤
      growthConstant R ^ m * (Q R (parity (l + m)) b.val).eval (-1) := by
  calc
    _ ≤ positiveProduct R B l m a b * (Q R (parity l) a.val).eval (-1) :=
      le_mul_of_one_le_right (positiveProduct_nonneg R B l m a b)
        (PolynomialBounds.one_le_Q_neg_eval hR hL (parity l) a.val zero_le_one)
    _ ≤ ∑ x : Fin B, positiveProduct R B l m x b * (Q R (parity l) x.val).eval (-1) := by
      exact Finset.single_le_sum
        (f := fun x : Fin B => positiveProduct R B l m x b *
          (Q R (parity l) x.val).eval (-1))
        (fun x hx => mul_nonneg (positiveProduct_nonneg R B l m x b)
          (PolynomialBounds.Q_neg_eval_pos hR hL (parity l) x.val zero_le_one).le)
        (Finset.mem_univ a)
    _ ≤ _ := positiveProduct_column_bound hR hL B l m b

/-- Uniform absolute bound for the actual signed transfer product. -/
theorem product_entry_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B l m : ℕ) (a b : Fin B) :
    |product R B l m a b| ≤
      growthConstant R ^ m * (Q R (parity (l + m)) b.val).eval (-1) :=
  le_trans (abs_product_le_positiveProduct R B l m a b)
    (positiveProduct_entry_bound hR hL B l m a b)

/-- Concrete summable terminal majorant for every cutoff and fixed start. -/
def terminalMajorant (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (b : ℕ) : ℝ :=
  growthConstant E.rates ^ m *
    (|moment E (parity (l + m)) t p b| * (Q E.rates (parity (l + m)) b).eval (-1))

theorem terminalMajorant_summable (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Summable (terminalMajorant E l m t p) :=
  (weighted_moment_summable E (parity (l + m)) t ht p).mul_left _

theorem product_moment_bound (E : BoundedPaths.Environment) (B l m : ℕ)
    (t : ℝ) (p : Polynomial ℝ) (a b : Fin B) :
    |product E.rates B l m a b * moment E (parity (l + m)) t p b.val| ≤
      terminalMajorant E l m t p b.val := by
  rw [abs_mul]
  calc
    _ ≤ (growthConstant E.rates ^ m *
        (Q E.rates (parity (l + m)) b.val).eval (-1)) *
        |moment E (parity (l + m)) t p b.val| :=
      mul_le_mul_of_nonneg_right (product_entry_bound E.positive E.halfLine B l m a b)
        (abs_nonneg _)
    _ = _ := by unfold terminalMajorant; ring

/-- The actual finite backward summand, extended by zero outside its site
window. Both start and terminal are natural sites, so this is a fixed-domain
sequence suited to dominated convergence in the cutoff B. -/
def cutoffBackwardTerm (E : BoundedPaths.Environment) (B l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (a b : ℕ) : ℝ :=
  if ha : a < B then if hb : b < B then
    product E.rates B l m ⟨a, ha⟩ ⟨b, hb⟩ * moment E (parity (l + m)) t p b
  else 0 else 0

theorem cutoffBackwardTerm_bound (E : BoundedPaths.Environment) (B l m : ℕ)
    (t : ℝ) (p : Polynomial ℝ) (a b : ℕ) :
    |cutoffBackwardTerm E B l m t p a b| ≤ terminalMajorant E l m t p b := by
  have hn : 0 ≤ terminalMajorant E l m t p b :=
    mul_nonneg (pow_nonneg (growthConstant_pos E.rates).le _) (mul_nonneg (abs_nonneg _)
      (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine (parity (l + m)) b zero_le_one).le)
  unfold cutoffBackwardTerm
  split_ifs with ha hb
  · exact product_moment_bound E B l m t p ⟨a, ha⟩ ⟨b, hb⟩
  · simpa only [abs_zero] using hn
  · simpa only [abs_zero] using hn

#print axioms positiveProduct_column_bound
#print axioms product_entry_bound
#print axioms terminalMajorant_summable
#print axioms cutoffBackwardTerm_bound

end KM.WeightedTransferBounds
