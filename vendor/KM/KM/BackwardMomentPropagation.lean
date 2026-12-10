module

public import KM.ConcreteSpectralTails
public import KM.FiniteAlternatingEnsemble

                                                                           
                                                                         
                                                                          
                                                                       
                                                           

                                                                    
                                                                         
                                                                                
                                                                       
                                                                          
                                                                             
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM.BackwardMomentPropagation
open SpectralCoefficients ConcreteSpectralTails

/-- The infinite-site Same coefficient, whose finite restriction is the
actual finite ensemble transfer. -/
def sameCoefficient (R : Rates) (a b : ℕ) : ℝ := if a ≤ b then weight R a else 0

/-- The infinite-site Up coefficient with its source minus sign. -/
def upCoefficient (R : Rates) (a b : ℕ) : ℝ := if a < b then -dualWeight R a else 0

theorem sameCoefficient_eq_sameReal (R : Rates) (B : ℕ) (a b : Fin B) :
    sameCoefficient R a.val b.val = FiniteAlternatingEnsemble.sameReal R B a b := by
  simp [sameCoefficient, FiniteAlternatingEnsemble.sameReal]

theorem upCoefficient_eq_upReal (R : Rates) (B : ℕ) (a b : Fin B) :
    upCoefficient R a.val b.val = FiniteAlternatingEnsemble.upReal R B a b := by
  simp [upCoefficient, FiniteAlternatingEnsemble.upReal]

/-- Every dual recurrence polynomial has value at least one at zero. -/
theorem Q_true_zero_ge_one (E : BoundedPaths.Environment) (k : ℕ) :
    1 ≤ (Q E.rates true k).eval 0 := by
  rw [Q_true_eval_zero E.positive E.halfLine]
  have h := Finset.single_le_sum (fun b (_hb : b ∈ Finset.range (k + 1)) =>
    (E.positive.weight_nat_pos b).le) (show 0 ∈ Finset.range (k + 1) by simp)
  simpa only [Nat.cast_zero, weight_zero] using h

/-- Both actual moment sequences are absolutely summable. The original
polynomial has value one at zero; the dual has a proved lower bound one. -/
theorem moment_summable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Summable (moment E dual t p) := by
  have h := spectral_polynomial_hasSum E dual t ht p 0
  have heval (q : Polynomial ℝ) :
      q.eval₂ (algebraMap ℝ ℂ) 0 = ((q.eval (0 : ℝ) : ℝ) : ℂ) := by
    simpa using q.eval₂_at_apply (algebraMap ℝ ℂ) 0
  simp only [polyValue, heval, mul_zero, Complex.exp_zero, one_mul,
    ← Complex.ofReal_mul] at h
  have hs := (Complex.hasSum_ofReal.mp h).summable
  cases dual with
  | false => simpa only [Q_false_eval_zero E.positive E.halfLine, mul_one] using hs
  | true =>
    apply hs.norm.of_norm_bounded
    intro k
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (Q_true_zero_ge_one E k))]
    exact le_mul_of_one_le_right (abs_nonneg _) (Q_true_zero_ge_one E k)

/-- An actually summable sequence with a checked ordered-tail limit has the
same unordered tail sum. -/
theorem hasSum_tail_of_ordered_limit {f : ℕ → ℝ} (hf : Summable f) (a : ℕ) {c : ℝ}
    (hlim : Tendsto (fun m => ∑ b ∈ Finset.Ico a m, f b) atTop (𝓝 c)) :
    HasSum (fun b => if a ≤ b then f b else 0) c := by
  have hs : Summable (fun b => if a ≤ b then f b else 0) := by
    apply hf.norm.of_norm_bounded
    intro b
    split_ifs <;> simp
  have he (m : ℕ) : (∑ b ∈ Finset.range m, if a ≤ b then f b else 0) =
      ∑ b ∈ Finset.Ico a m, f b := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  have hp := hs.hasSum.tendsto_sum_nat
  simp_rw [he] at hp
  exact (tendsto_nhds_unique hp hlim) ▸ hs.hasSum

/-- Ordered Same propagation with the exact source row weight. -/
theorem same_ordered (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (a : ℕ) :
    Tendsto (fun m => ∑ b ∈ Finset.Ico a m, weight E.rates a * moment E true t p b)
      atTop (𝓝 (moment E false t p a)) := by
  have h := (dual_ordered_tail_ratio E t ht p a).const_mul (weight E.rates a)
  simp_rw [Finset.mul_sum] at h
  convert h using 1
  field_simp [ne_of_gt (E.positive.weight_nat_pos a)]

/-- Genuine absolute/unordered Same propagation, for every real polynomial. -/
theorem same_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (a : ℕ) :
    HasSum (fun b => if a ≤ b then weight E.rates a * moment E true t p b else 0)
      (moment E false t p a) :=
  hasSum_tail_of_ordered_limit ((moment_summable E true t ht p).mul_left _) a
    (same_ordered E t ht p a)

/-- Exact Up density/sign cancellation; the spectral origin is never divided
out. The only scalar denominator is the positive birth rate at the wall. -/
theorem up_tail_integral_identity (E : BoundedPaths.Environment) (t : ℝ) (j a : ℕ) :
    (-dualWeight E.rates a) *
      (∫ u, (Q E.rates true a).eval u *
        ((0 : ℝ) ^ (j + 1) - Real.exp (-t * u) * u ^ (j + 1))
        ∂BoundedSpectralMeasure.measure E) =
      E.rates.birth 0 * moment E true t (X ^ j) a := by
  unfold moment BoundedSpectralMeasure.activeMeasure BoundedSpectralMeasure.dualMeasure
  simp only [ite_true, activeRates, eval_pow, eval_X]
  rw [integral_dualSpectralMeasure E.positive (BoundedSpectralMeasure.specification E)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    simp only [zero_pow (Nat.succ_ne_zero j), zero_sub, dualWeight]
    have hb : E.rates.birth 0 ≠ 0 := by simpa using ne_of_gt (E.positive.birth_nat_pos 0)
    field_simp [hb]
    ring_nf

/-- Ordered Up propagation with the exact source minus sign. -/
theorem up_ordered (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (j a : ℕ) :
    Tendsto (fun m => ∑ b ∈ Finset.Ico (a + 1) m,
      (-dualWeight E.rates a) * moment E false t (X ^ (j + 1)) b)
      atTop (𝓝 (E.rates.birth 0 * moment E true t (X ^ j) a)) := by
  have h := (original_monomial_ordered_tail E t ht (j + 1) a).const_mul
    (-dualWeight E.rates a)
  simp_rw [Finset.mul_sum, up_tail_integral_identity] at h
  exact h

/-- Genuine absolute/unordered Up propagation, including the wall. -/
theorem up_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (j a : ℕ) :
    HasSum (fun b => if a < b then
      (-dualWeight E.rates a) * moment E false t (X ^ (j + 1)) b else 0)
      (E.rates.birth 0 * moment E true t (X ^ j) a) := by
  simpa only [Nat.add_one_le_iff] using
    hasSum_tail_of_ordered_limit
      ((moment_summable E false t ht (X ^ (j + 1))).mul_left (-dualWeight E.rates a))
      (a + 1) (up_ordered E t ht j a)

/-- Source-transfer formulation of the Same propagation identity. -/
theorem sameCoefficient_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (a : ℕ) :
    HasSum (fun b => sameCoefficient E.rates a b * moment E true t p b)
      (moment E false t p a) := by
  simpa only [sameCoefficient, ite_mul, zero_mul] using same_hasSum E t ht p a

/-- Source-transfer formulation of the Up propagation identity. -/
theorem upCoefficient_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (j a : ℕ) :
    HasSum (fun b => upCoefficient E.rates a b * moment E false t (X ^ (j + 1)) b)
      (E.rates.birth 0 * moment E true t (X ^ j) a) := by
  simpa only [upCoefficient, ite_mul, zero_mul] using up_hasSum E t ht j a

#print axioms moment_summable
#print axioms same_hasSum
#print axioms up_hasSum
#print axioms sameCoefficient_hasSum
#print axioms upCoefficient_hasSum

end KM.BackwardMomentPropagation
