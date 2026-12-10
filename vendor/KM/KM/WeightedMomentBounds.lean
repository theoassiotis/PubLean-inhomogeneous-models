module

public import KM.BackwardMomentPropagation
public import KM.VirtualPolynomialBasis

                                                                          
                                                                        
                                                                           
                                                                      

                                                        
                                                                          
                                                                       
                                                                   
                                                                       
                                                                         
                                                                         
                                                               
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.WeightedMomentBounds
open SpectralCoefficients FiniteAlternatingEnsemble

/-- The actual monomial spectral moment sequence is summable with the
negative-axis polynomial weight, for either parity and any real polynomial. -/
theorem weighted_moment_summable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Summable (fun k => |moment E dual t p k| * (Q E.rates dual k).eval (-1)) := by
  have h := (spectral_polynomial_hasSum E dual t ht p (-1)).summable.norm
  have heval (q : Polynomial ℝ) :
      q.eval₂ (algebraMap ℝ ℂ) (-1) = ((q.eval (-1 : ℝ) : ℝ) : ℂ) := by
    simpa using q.eval₂_at_apply (algebraMap ℝ ℂ) (-1)
  simpa only [polyValue, heval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual _ zero_le_one)] using h

/-- Exact infinite-site Same column identity, which is a finite sum. -/
theorem same_column_identity {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (b : ℕ) :
    (∑ a ∈ Finset.range (b + 1), weight R a * (Q R false a).eval (-1)) =
      (Q R true b).eval (-1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval (-1)) (Q_weighted_sum hR hL b)
  simpa only [eval_finsetSum, eval_mul, eval_C] using h

/-- Exact infinite-site Up absolute-column identity. -/
theorem up_column_identity {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (b : ℕ) :
    (∑ a ∈ Finset.range b, dualWeight R a * (Q R true a).eval (-1)) =
      R.birth 0 * ((Q R false b).eval (-1) - 1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval (-1)) (Q_dual_weighted_sum hR hL b)
  simpa only [eval_mul, eval_neg, eval_X, neg_neg, one_mul,
    eval_finsetSum, eval_C, eval_sub, eval_one] using h

/-- Exact finite Same column identity; no cutoff dependence remains when the
terminal site belongs to the finite window. -/
theorem sameReal_column_identity {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (b : Fin B) :
    (∑ a : Fin B, |sameReal R B a b| * (Q R false a.val).eval (-1)) =
      (Q R true b.val).eval (-1) := by
  have he (a : Fin B) : |sameReal R B a b| * (Q R false a.val).eval (-1) =
      if a.val < b.val + 1 then weight R a.val * (Q R false a.val).eval (-1) else 0 := by
    by_cases hab : a ≤ b
    · simp [sameReal, hab, show a.val < b.val + 1 by omega,
        abs_of_pos (hR.weight_nat_pos a.val)]
    · simp [sameReal, hab, show ¬ a.val < b.val + 1 by omega]
  simp_rw [he]
  rw [VirtualPolynomialBasis.sum_fin_prefix
    (fun a : ℕ => weight R a * (Q R false a).eval (-1))
    (x := b.val + 1) (Nat.succ_le_of_lt b.isLt)]
  exact same_column_identity hR hL b.val

/-- Exact finite Up absolute-column identity. -/
theorem upReal_column_identity {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (b : Fin B) :
    (∑ a : Fin B, |upReal R B a b| * (Q R true a.val).eval (-1)) =
      R.birth 0 * ((Q R false b.val).eval (-1) - 1) := by
  have he (a : Fin B) : |upReal R B a b| * (Q R true a.val).eval (-1) =
      if a.val < b.val then dualWeight R a.val * (Q R true a.val).eval (-1) else 0 := by
    by_cases hab : a < b
    · simp [upReal, hab, show a.val < b.val by exact hab,
        abs_of_pos (hR.dualWeight_nat_pos a.val)]
    · simp [upReal, hab, show ¬ a.val < b.val by exact hab]
  simp_rw [he]
  rw [VirtualPolynomialBasis.sum_fin_prefix
    (fun a : ℕ => dualWeight R a * (Q R true a).eval (-1))
    (x := b.val) (Nat.le_of_lt b.isLt)]
  exact up_column_identity hR hL b.val

/-- The common source transfer growth constant. -/
def growthConstant (R : Rates) : ℝ := max 1 (R.birth 0)

theorem growthConstant_pos (R : Rates) : 0 < growthConstant R :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem sameReal_column_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (b : Fin B) :
    (∑ a : Fin B, |sameReal R B a b| * (Q R false a.val).eval (-1)) ≤
      growthConstant R * (Q R true b.val).eval (-1) := by
  rw [sameReal_column_identity hR hL]
  exact le_mul_of_one_le_left
    (PolynomialBounds.Q_neg_eval_pos hR hL true b.val zero_le_one).le (le_max_left _ _)

theorem upReal_column_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (b : Fin B) :
    (∑ a : Fin B, |upReal R B a b| * (Q R true a.val).eval (-1)) ≤
      growthConstant R * (Q R false b.val).eval (-1) := by
  rw [upReal_column_identity hR hL]
  calc
    _ ≤ R.birth 0 * (Q R false b.val).eval (-1) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
        (by simpa using (hR.birth_nat_pos 0).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (PolynomialBounds.Q_neg_eval_pos hR hL false b.val zero_le_one).le

#print axioms weighted_moment_summable
#print axioms sameReal_column_bound
#print axioms upReal_column_bound

end KM.WeightedMomentBounds
