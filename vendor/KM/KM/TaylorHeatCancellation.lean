module

public import KM.TaylorKernelAlgebra
public import KM.HeatRemainderExpansion

/-! Finite entire-function cancellation behind the actual mixed kernel.
All divided differences retain their derivative values at zero. In particular
no spectral-coordinate inversion or exclusion of an atom at zero is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Polynomial Complex
open scoped BigOperators
namespace KM.TaylorHeatCancellation
open TaylorKernelRemainder TaylorKernelAlgebra HeatRemainderExpansion SpectralCoefficients

private theorem dslope_add_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) :
    dslope (fun z => f z + g z) 0 = fun z => dslope f 0 z + dslope g 0 z := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [dslope_same, Pi.add_def] using deriv_add (hf 0) (hg 0)
  · simp only [dslope_of_ne _ hz, slope, sub_zero, smul_eq_mul, vsub_eq_sub]
    ring

private theorem dslope_const_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    dslope (fun z => c * f z) 0 = fun z => c * dslope f 0 z := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [dslope_same] using deriv_const_mul c (hf 0)
  · simp only [dslope_of_ne _ hz, slope, sub_zero, smul_eq_mul, vsub_eq_sub]
    ring

/-- Entire remainders preserve addition, including at zero. -/
theorem remainder_add_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (m : ℕ) :
    remainder (fun z => f z + g z) m = fun z => remainder f m z + remainder g m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [remainder_succ, ih, dslope_add_entire (differentiable_remainder hf m)
      (differentiable_remainder hg m)]
    rfl

/-- Scalar linearity of the actual removable remainders. -/
theorem remainder_const_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) (m : ℕ) :
    remainder (fun z => c * f z) m = fun z => c * remainder f m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [remainder_succ, ih, dslope_const_mul_entire (differentiable_remainder hf m)]
    rfl

private theorem dslope_zero_function : dslope (fun _ : ℂ => (0 : ℂ)) 0 = fun _ => 0 := by
  funext z
  by_cases hz : z = 0
  · subst z; simp
  · simp [dslope_of_ne _ hz, slope]

@[simp] theorem remainder_zero_function (m : ℕ) : remainder (fun _ : ℂ => (0 : ℂ)) m = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [remainder_succ, ih, dslope_zero_function]

/-- Finite linearity, with the actual differentiability premises discharged
by the heat-function applications below. -/
theorem remainder_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (m : ℕ) :
    remainder (fun z => ∑ i ∈ s, f i z) m = fun z => ∑ i ∈ s, remainder (f i) m z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : Differentiable ℂ (fun z => ∑ i ∈ s, f i z) := by
      exact Differentiable.fun_sum (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [remainder_add_entire (hf a (by simp)) hsum,
      ih (fun i hi => hf i (by simp [hi]))]

/-- Removing one leading spectral coordinate is valid at the origin because
`dslope` uses the genuine derivative there. -/
theorem dslope_id_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    dslope (fun z => z * f z) 0 = f := by
  funext z
  by_cases hz : z = 0
  · subst z
    simpa only [dslope_same, Pi.mul_def, id_eq, mul_one, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℂ)).mul (hf 0).hasDerivAt).deriv
  · rw [dslope_of_ne _ hz]
    simp [slope, hz]

/-- A removable remainder consumes leading powers before touching the
entire factor; no nonzero-coordinate hypothesis occurs. -/
theorem remainder_pow_mul_of_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a m : ℕ) (hma : m ≤ a) :
    remainder (fun z => z^a * f z) m = fun z => z^(a-m) * f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [remainder_succ, ih (by omega)]
    have hd : Differentiable ℂ (fun z => z^(a-(m+1)) * f z) := by fun_prop
    have he : (fun z : ℂ => z^(a-m) * f z) = fun z => z * (z^(a-(m+1)) * f z) := by
      funext z
      rw [show a-m=a-(m+1)+1 by omega, pow_succ]
      ring
    rw [he, dslope_id_mul_entire hd]


/-- Iterating the actual removable remainder adds the two orders. -/
theorem remainder_add_orders (f : ℂ → ℂ) (a b : ℕ) :
    remainder f (a+b) = remainder (remainder f a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega, remainder_succ, ih, remainder_succ]

/-- After consuming all leading powers, further remainders act on the
entire factor itself. This includes the derivative-defined value at zero. -/
theorem remainder_pow_mul_of_ge {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a m : ℕ) (ham : a ≤ m) :
    remainder (fun z => z^a * f z) m = remainder f (m-a) := by
  rw [show m=a+(m-a) by omega, remainder_add_orders,
    remainder_pow_mul_of_le hf a a le_rfl]
  simp

/-- Entire remainders preserve subtraction. -/
theorem remainder_sub_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (m : ℕ) :
    remainder (fun z => f z - g z) m = fun z => remainder f m z - remainder g m z := by
  have he : (fun z => f z - g z) = fun z => f z + (-1 : ℂ) * g z := by funext z; ring
  rw [he, remainder_add_entire hf (by fun_prop : Differentiable ℂ (fun z => (-1 : ℂ) * g z)),
    remainder_const_mul_entire hg]
  funext z
  ring

/-- Finite coefficient reconstruction followed by the actual heat multiplier. -/
theorem shiftedTaylor_heatFunction_sum (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (K M y : ℕ) (hMK : M ≤ K) (z : ℂ) :
    (∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) *
      heatFunction t i.val z) =
        Complex.exp (-(t : ℂ)*z) * z^(K-M) *
          ∑ r ∈ Finset.range M, (dualCoeff E dual t r y : ℂ) * z^r := by
  have hp : (∑ i : Fin K, C ((shiftedTaylorPolynomial E dual t K M y).coeff i.val) * X^i.val) =
      shiftedTaylorPolynomial E dual t K M y := by
    simp_rw [shiftedTaylorPolynomial_coeff E dual t K M y _ hMK (Fin.isLt _)]
    exact shiftedTaylorPolynomial_reconstruction E dual t K M y hMK
  have hv := congrArg (fun p : Polynomial ℝ => p.eval₂ (algebraMap ℝ ℂ) z) hp
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    shiftedTaylorPolynomial, taylorPolynomial] at hv
  have hv' : (∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) * z^i.val) =
      z^(K-M) * ∑ r ∈ Finset.range M, (dualCoeff E dual t r y : ℂ) * z^r := by
    change (∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) * z^i.val) =
      z^(K-M) * ∑ r ∈ Finset.range M, (dualCoeff E dual t r y : ℂ) * z^r at hv
    exact hv
  calc
    _ = Complex.exp (-(t : ℂ)*z) *
        ∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) * z^i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold heatFunction
      ring
    _ = _ := by rw [hv']; ring


/-- Finite Taylor truncation differs from the full column by exactly the
entire Taylor remainder, retaining its origin value. -/
theorem shiftedTaylor_heatFunction_decomposition (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (K M y : ℕ) (hMK : M ≤ K) (z : ℂ) :
    (∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) *
      heatFunction t i.val z) =
        z^(K-M) * polyValue E.rates dual y z - z^K *
          (Complex.exp (-(t : ℂ)*z) * remainder (columnFunction E dual t y) M z) := by
  rw [shiftedTaylor_heatFunction_sum E dual t K M y hMK]
  have hdec := column_decomposition E dual t y M z
  have hT : (∑ r ∈ Finset.range M, (dualCoeff E dual t r y : ℂ) * z^r) =
      columnFunction E dual t y z - z^M * remainder (columnFunction E dual t y) M z := by
    linear_combination -hdec
  rw [hT]
  have hexp : Complex.exp (-(t : ℂ)*z) * Complex.exp ((t : ℂ)*z) = 1 := by
    rw [← Complex.exp_add, show -(t : ℂ)*z+(t : ℂ)*z=0 by ring, Complex.exp_zero]
  rw [show columnFunction E dual t y z = Complex.exp ((t : ℂ)*z) * polyValue E.rates dual y z from rfl]
  calc
    _ = (Complex.exp (-(t : ℂ)*z) * Complex.exp ((t : ℂ)*z)) *
        (z^(K-M) * polyValue E.rates dual y z) - (z^(K-M) * z^M) *
          (Complex.exp (-(t : ℂ)*z) * remainder (columnFunction E dual t y) M z) := by ring
    _ = _ := by rw [hexp, ← pow_add, Nat.sub_add_cancel hMK]; ring

/-- Exact finite heat-remainder cancellation in every row/column-power sector.
Both inequalities only place the observed ranks inside the chosen prefix. -/
theorem shiftedTaylor_heat_cancellation (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (K M N y : ℕ) (hMK : M ≤ K) (hNK : N ≤ K) (z : ℂ) :
    (∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) *
      heatRemainder t i.val (K-N) z) =
        remainder (fun u => u^(K-M) * polyValue E.rates dual y u) (K-N) z -
          z^N * Complex.exp (-(t : ℂ)*z) * remainder (columnFunction E dual t y) M z := by
  have hq : Differentiable ℂ (fun u => polyValue E.rates dual y u) := by
    simpa only [polyValue, eval₂_eq_eval_map] using
      ((Q E.rates dual y).map (algebraMap ℝ ℂ)).differentiable
  have hr := differentiable_remainder (differentiable_columnFunction E dual t y) M
  have hH : Differentiable ℂ (fun u => Complex.exp (-(t : ℂ)*u) *
      remainder (columnFunction E dual t y) M u) := by fun_prop
  have hA : Differentiable ℂ (fun u => u^(K-M) * polyValue E.rates dual y u) := by fun_prop
  have hB : Differentiable ℂ (fun u => u^K * (Complex.exp (-(t : ℂ)*u) *
      remainder (columnFunction E dual t y) M u)) := by fun_prop
  have hs : remainder (fun u => ∑ i : Fin K,
      ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) * heatFunction t i.val u) (K-N) z =
      ∑ i : Fin K, ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) *
        heatRemainder t i.val (K-N) z := by
    rw [remainder_finset_sum Finset.univ _ (by
      intro i _
      exact (differentiable_heatFunction t i.val).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (remainder_const_mul_entire (differentiable_heatFunction t i.val)
      ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) (K-N)) z
  rw [← hs]
  have he : (fun u => ∑ i : Fin K,
      ((shiftedTaylorPolynomial E dual t K M y).coeff i.val : ℂ) * heatFunction t i.val u) =
      fun u => u^(K-M) * polyValue E.rates dual y u - u^K *
        (Complex.exp (-(t : ℂ)*u) * remainder (columnFunction E dual t y) M u) :=
    funext (shiftedTaylor_heatFunction_decomposition E dual t K M y hMK)
  rw [he, remainder_sub_entire hA hB, remainder_pow_mul_of_le hH K (K-N) (by omega)]
  rw [show K-(K-N)=N by omega]
  ring


private theorem polyValue_entire (E : BoundedPaths.Environment) (dual : Bool) (y : ℕ) :
    Differentiable ℂ (fun u => polyValue E.rates dual y u) := by
  simpa only [polyValue, eval₂_eq_eval_map] using
    ((Q E.rates dual y).map (algebraMap ℝ ℂ)).differentiable

/-- The cross-polynomial branch when the column rank does not exceed the row rank. -/
theorem shiftedColumn_remainder_of_M_le_N (E : BoundedPaths.Environment) (dual : Bool)
    (K M N y : ℕ) (hNK : N ≤ K) (hMN : M ≤ N) (z : ℂ) :
    remainder (fun u => u^(K-M) * polyValue E.rates dual y u) (K-N) z =
      z^(N-M) * polyValue E.rates dual y z := by
  rw [remainder_pow_mul_of_le (polyValue_entire E dual y) (K-M) (K-N) (by omega)]
  rw [show K-M-(K-N)=N-M by omega]

/-- The static divided-difference branch when the row rank does not exceed
its column rank; the value at zero is the actual derivative remainder. -/
theorem shiftedColumn_remainder_of_N_le_M (E : BoundedPaths.Environment) (dual : Bool)
    (K M N y : ℕ) (hMK : M ≤ K) (hNM : N ≤ M) (z : ℂ) :
    remainder (fun u => u^(K-M) * polyValue E.rates dual y u) (K-N) z =
      remainder (fun u => polyValue E.rates dual y u) (M-N) z := by
  rw [remainder_pow_mul_of_ge (polyValue_entire E dual y) (K-M) (K-N) (by omega)]
  rw [show K-N-(K-M)=M-N by omega]

end KM.TaylorHeatCancellation
