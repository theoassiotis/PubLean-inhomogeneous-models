module

public import KM.CountableExtendedKernel
public import KM.ElementaryGramInverse
public import KM.HeatRemainderExpansion
public import KM.TaylorKernelAlgebra
public import KM.BackwardHeatRemainder
public import KM.PolynomialTransferDictionary
public import KM.TaylorHeatCancellation

/-! Identification of the actual countable prefix kernel in the source
normalization. The source normalization carries the level factor
birth(0)^(height/2); the raw padded prefix kernel retains that conjugation.
All countable backward sums below are the proved absolutely summable actual
transfer/moment sums, and the inverse is the checked explicit actual inverse.
No kernel-identification or correlation conclusion is an input. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology Matrix ENNReal
namespace KM.PrefixKernelIdentification
open CountableExtendedKernel CountableBackwardPropagation FiniteTransferPropagation
open SpectralCoefficients ElementaryGramLimit ElementaryGramInverse HistoryStabilization

@[simp] theorem backward_zero_polynomial (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (x : ℕ) : backward E l m t 0 x = 0 := by
  simp [backward, backwardTerm]

theorem backward_add (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (p q : Polynomial ℝ) (x : ℕ) :
    backward E l m t (p+q) x = backward E l m t p x + backward E l m t q x := by
  have he : backwardTerm E l m t (p+q) x =
      fun b => backwardTerm E l m t p x b + backwardTerm E l m t q x b := by
    funext b
    simp [backwardTerm, moment_add, mul_add]
  rw [backward, he, (backwardTerm_summable E l m t ht p x).tsum_add
    (backwardTerm_summable E l m t ht q x)]
  rfl

theorem backward_smul (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (c : ℝ) (p : Polynomial ℝ) (x : ℕ) :
    backward E l m t (c • p) x = c * backward E l m t p x := by
  unfold backward backwardTerm
  simp_rw [moment_smul, ← mul_assoc, mul_comm (natProduct _ _ _ _ _) c, mul_assoc]
  rw [tsum_mul_left]

theorem backward_finset_sum {ι : Type*} (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (s : Finset ι) (p : ι → Polynomial ℝ) (x : ℕ) :
    backward E l m t (∑ i ∈ s, p i) x = ∑ i ∈ s, backward E l m t (p i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, backward_add E l m t ht, ih]

/-- Finite polynomial linear combinations can be propagated through the
actual countable backward sum; no interchange of divergent series is used. -/
theorem backward_polynomialCombination (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (c : Fin N → ℝ) (x : ℕ) :
    backward E l m t (∑ i : Fin N, C (c i) * X^i.val) x =
      ∑ i : Fin N, c i * backward E l m t (X^i.val) x := by
  rw [backward_finset_sum E l m t ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Polynomial.smul_eq_C_mul, backward_smul]

/-- Restriction of a zero-padded finite sum to its actual physical rank. -/
theorem sum_fin_if_lt (d N : ℕ) (hN : N ≤ d) (f : ℕ → ℝ) :
    (∑ i : Fin d, if i.val < N then f i.val else 0) = ∑ i : Fin N, f i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < N then f i else 0) d,
    Fin.sum_univ_eq_sum_range f N, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Exact positive-part factorization through the supplied explicit inverse,
with all permanent dummy/cross entries retained in the inner sum. -/
theorem prefixKernel_explicit_inverse (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    prefixKernel E t n d z w =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
          ∑ i : Fin d, terminalPropagation E t n d z i *
            ∑ j : Fin d, inverseEntry E t n i.val j.val * history E.rates w.1.val j.val w.2 := by
  rw [prefixKernel]
  simp_rw [elementaryGram_inverse_apply E t n d hlo hhi]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual real heat-remainder coefficient has precisely its complex
spectral-integral value, including the derivative-defined origin. -/
theorem ofReal_realMoment_heatRemainder (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (j k x : ℕ) :
    (HeatRemainderExpansion.realMoment E dual (HeatRemainderExpansion.heatRemainder t j k) x : ℂ) =
      HeatRemainderExpansion.entireMoment E dual (HeatRemainderExpansion.heatRemainder t j k) x := by
  unfold HeatRemainderExpansion.realMoment HeatRemainderExpansion.entireMoment
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [Complex.ofReal_mul]
    congr 1
    exact HeatRemainderExpansion.heatRemainder_ofReal t j k u

private theorem integrable_continuous_complex (E : BoundedPaths.Environment) (dual : Bool)
    {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f (BoundedSpectralMeasure.activeMeasure E dual) := by
  let : IsProbabilityMeasure (BoundedSpectralMeasure.activeMeasure E dual) :=
    (BoundedSpectralMeasure.active_specification E dual).1
  obtain ⟨C,hC⟩ := (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual).bddAbove_image hf.norm.continuousOn
  have hb : ∀ᵐ u ∂BoundedSpectralMeasure.activeMeasure E dual, ‖f u‖ ≤ C := by
    filter_upwards [(BoundedSpectralMeasure.activeMeasure E dual).support_mem_ae] with u hu
    exact hC (Set.mem_image_of_mem _ hu)
  exact (integrable_const C).mono' hf.aestronglyMeasurable hb

theorem entireMoment_const_mul (E : BoundedPaths.Environment) (dual : Bool)
    (c : ℂ) (f : ℂ → ℂ) (x : ℕ) :
    HeatRemainderExpansion.entireMoment E dual (fun z => c*f z) x =
      c * HeatRemainderExpansion.entireMoment E dual f x := by
  unfold HeatRemainderExpansion.entireMoment
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

theorem entireMoment_finset_sum {ι : Type*} (E : BoundedPaths.Environment) (dual : Bool)
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (x : ℕ) :
    HeatRemainderExpansion.entireMoment E dual (fun z => ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, HeatRemainderExpansion.entireMoment E dual (f i) x := by
  unfold HeatRemainderExpansion.entireMoment
  simp_rw [Finset.sum_mul]
  have hi (i : ι) (hi : i ∈ s) : Integrable
      (fun u : ℝ => f i (u : ℂ) * (((Q E.rates dual x).eval u : ℝ) : ℂ))
        (BoundedSpectralMeasure.activeMeasure E dual) :=
    integrable_continuous_complex E dual (f := fun u => f i (u : ℂ) *
      (((Q E.rates dual x).eval u : ℝ) : ℂ))
      (((hf i hi).comp Complex.continuous_ofReal).mul (by fun_prop))
  rw [integral_finsetSum s hi, Finset.mul_sum]

theorem entireMoment_sub (E : BoundedPaths.Environment) (dual : Bool)
    (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) (x : ℕ) :
    HeatRemainderExpansion.entireMoment E dual (fun z => f z-g z) x =
      HeatRemainderExpansion.entireMoment E dual f x - HeatRemainderExpansion.entireMoment E dual g x := by
  unfold HeatRemainderExpansion.entireMoment
  simp_rw [sub_mul]
  have hi (f : ℂ → ℂ) (hf : Continuous f) : Integrable
      (fun u : ℝ => f (u : ℂ) * (((Q E.rates dual x).eval u : ℝ) : ℂ))
        (BoundedSpectralMeasure.activeMeasure E dual) :=
    integrable_continuous_complex E dual (f := fun u => f (u : ℂ) *
      (((Q E.rates dual x).eval u : ℝ) : ℂ))
      ((hf.comp Complex.continuous_ofReal).mul (by fun_prop))
  rw [integral_sub (hi f hf) (hi g hg), mul_sub]

/-- The analytic remainder term obtained from heat propagation is literally
the already identified all-sector source remainder integral. -/
theorem entireMoment_column_remainder (E : BoundedPaths.Environment) (rowDual colDual : Bool)
    (t : ℝ) (N M x y : ℕ) :
    HeatRemainderExpansion.entireMoment E rowDual
      (fun z => Complex.exp (-(t : ℂ)*z) * z^N *
        TaylorKernelRemainder.remainder (TaylorKernelRemainder.columnFunction E colDual t y) M z) x =
      TaylorKernelRemainder.remainderIntegral E rowDual colDual t N M x y := by
  unfold HeatRemainderExpansion.entireMoment TaylorKernelRemainder.remainderIntegral
    TaylorKernelRemainder.remainderIntegrand SameLevelKernel.spectralFactor
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    have hp : polyValue E.rates rowDual x (u : ℂ) = (((Q E.rates rowDual x).eval u : ℝ) : ℂ) :=
      Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) u
    rw [hp]
    ring

/-- The fully supplied inverse/history contraction collapses the actual
positive prefix term to one actual backward-propagated Taylor polynomial. -/
theorem prefixKernel_eq_backward_polynomial (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    prefixKernel E t n d z w =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
          backward E z.1.val (d-1-z.1.val) t
            (TaylorKernelAlgebra.shiftedTaylorPolynomial E (WeightedTransferBounds.parity w.1.val)
              t (n+1) (w.1.val/2+1) w.2) z.2 / E.rates.birth 0^(n-w.1.val/2) := by
  rw [prefixKernel_explicit_inverse E t n d hlo hhi]
  congr 1
  let c : ℕ → ℝ := fun i => if n-w.1.val/2 ≤ i then
    dualCoeff E (WeightedTransferBounds.parity w.1.val) t (i-(n-w.1.val/2)) w.2 else 0
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  calc
    _ = ∑ i : Fin d, if i.val < n+1 then
        backward E z.1.val (d-1-z.1.val) t (X^i.val) z.2 *
          ∑ j : Fin d, inverseEntry E t n i.val j.val * history E.rates w.1.val j.val w.2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [terminalPropagation]
      split_ifs <;> simp
    _ = ∑ i : Fin (n+1), backward E z.1.val (d-1-z.1.val) t (X^i.val) z.2 *
        ∑ j : Fin d, inverseEntry E t n i.val j.val * history E.rates w.1.val j.val w.2 :=
      sum_fin_if_lt d (n+1) (by omega) (fun i =>
        backward E z.1.val (d-1-z.1.val) t (X^i) z.2 *
          ∑ j : Fin d, inverseEntry E t n i j.val * history E.rates w.1.val j.val w.2)
    _ = (∑ i : Fin (n+1), c i.val * backward E z.1.val (d-1-z.1.val) t (X^i.val) z.2) /
        E.rates.birth 0^(n-w.1.val/2) := by
      simp_rw [TaylorKernelAlgebra.inverse_history_sum E t n d hlo hhi w.1]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [c]
      ring
    _ = _ := by
      rw [← backward_polynomialCombination E z.1.val (d-1-z.1.val) t ht (n+1)
        (fun i => c i.val) z.2]
      congr 2
      simpa only [c, show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega] using
        TaylorKernelAlgebra.shiftedTaylorPolynomial_reconstruction E (WeightedTransferBounds.parity w.1.val)
          t (n+1) (w.1.val/2+1) w.2 (by omega)

/-- Finite polynomial heat propagation, with the actual countable backward
sum and the actual complex spectral integral identified term by term. -/
theorem backward_polynomialCombination_heat (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (c : Fin N → ℝ) (x : ℕ) :
    (backward E l m t (∑ i : Fin N, C (c i) * X^i.val) x : ℂ) =
      (E.rates.birth 0 ^ BackwardHeatRemainder.numberUp l m : ℂ) *
        HeatRemainderExpansion.entireMoment E (WeightedTransferBounds.parity l)
          (fun z => ∑ i : Fin N, (c i : ℂ) * HeatRemainderExpansion.heatRemainder t i.val
            (BackwardHeatRemainder.numberUp l m) z) x := by
  rw [backward_polynomialCombination E l m t ht N c x, Complex.ofReal_sum]
  simp_rw [BackwardHeatRemainder.backward_eq_heatRemainder E l m t ht,
    Complex.ofReal_mul, ofReal_realMoment_heatRemainder]
  have hs := entireMoment_finset_sum E (WeightedTransferBounds.parity l) Finset.univ
    (fun (i : Fin N) z => (c i : ℂ) * HeatRemainderExpansion.heatRemainder t i.val
      (BackwardHeatRemainder.numberUp l m) z)
    (fun i _ => continuous_const.mul
      (HeatRemainderExpansion.differentiable_heatRemainder t i.val _).continuous) x
  rw [hs]
  simp_rw [entireMoment_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.ofReal_pow]
  ring

theorem prefix_numberUp (n d l : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hl : l < d) :
    BackwardHeatRemainder.numberUp l (d-1-l) = n-l/2 := by
  unfold BackwardHeatRemainder.numberUp
  omega

/-- Exact scalar in the source level gauge, with no division by the spectral
coordinate and only the proved positive wall birth in the denominator. -/
theorem birth_power_ratio (E : BoundedPaths.Environment) (n l k : ℕ) (hl : l ≤ n) (hk : k ≤ n) :
    (E.rates.birth 0 ^ (n-l) : ℂ) / (E.rates.birth 0 ^ (n-k) : ℂ) =
      (E.rates.birth 0 ^ l : ℂ)⁻¹ * (E.rates.birth 0 ^ k : ℂ) := by
  have hb : (E.rates.birth (0 : ℤ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne')
  rw [← div_eq_inv_mul]
  apply (div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ hb)).2
  rw [← pow_add, ← pow_add, show n-l+l=n by omega, show k+(n-k)=n by omega]

@[simp] theorem ofHeight_isDual (l : ℕ) :
    (Level.ofHeight l).isDual = WeightedTransferBounds.parity l := by
  by_cases h : l%2=0
  · simp [Level.ofHeight, Level.isDual, WeightedTransferBounds.parity, h]
  · have h' : l%2=1 := by omega
    simp [Level.ofHeight, Level.isDual, WeightedTransferBounds.parity, h']

/-- The literal all-sector source kernel in the exact zero-based physical
level coordinates used by the actual padded-prefix construction. -/
theorem sourceKernel_remainder (E : BoundedPaths.Environment) (t : ℝ) {d : ℕ}
    (z w : Fin d × ℕ) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
      (CountableGibbsCorrelations.sourcePoint z) (CountableGibbsCorrelations.sourcePoint w) =
      -TaylorKernelRemainder.remainderIntegral E (WeightedTransferBounds.parity z.1.val)
        (WeightedTransferBounds.parity w.1.val) t (z.1.val/2+1) (w.1.val/2+1) z.2 w.2 +
      if w.1.val ≤ z.1.val then MixedLevelKernel.crossIntegral E (WeightedTransferBounds.parity z.1.val)
        (WeightedTransferBounds.parity w.1.val) ((z.1.val/2+1)-(w.1.val/2+1)) z.2 w.2 else 0 := by
  rw [CountableGibbsCorrelations.sourcePoint, CountableGibbsCorrelations.sourcePoint,
    TaylorKernelRemainder.kernel_eq_remainderIntegral E _ _ t z.2 w.2 hr]
  simp only [ofHeight_isDual, CountableGibbsCorrelations.ofHeight_second,
    CountableGibbsCorrelations.ofHeight_height, rowSize]

/-- The diagonal and resolvent correction cancel identically for downward
or equal physical level order, including equal-height distinct sites. -/
theorem negativePart_down (R : Rates) {d : ℕ} (z w : Fin d × ℕ) (h : w.1.val ≤ z.1.val) :
    (if z=w then (1 : ℝ) else 0) -
      (if z.1.val ≤ w.1.val then natProduct R z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) = 0 := by
  rcases z with ⟨l,x⟩
  rcases w with ⟨k,y⟩
  by_cases he : l=k
  · subst k
    simp [natProduct_zero]
  · have hv : l.val ≠ k.val := fun hv => he (Fin.ext hv)
    have hn : ¬ l.val ≤ k.val := by dsimp only at h; omega
    simp [Prod.mk.injEq, he, hn]

/-- Complete actual prefix-kernel reduction to a finite combination of
entire heat remainders, with its exact level gauge already isolated. -/
theorem prefixKernel_heat (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    (prefixKernel E t n d z w : ℂ) =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) +
      ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ * (E.rates.birth 0 : ℂ)^(w.1.val/2) *
        HeatRemainderExpansion.entireMoment E (WeightedTransferBounds.parity z.1.val)
          (fun u => ∑ i : Fin (n+1),
            ((TaylorKernelAlgebra.shiftedTaylorPolynomial E (WeightedTransferBounds.parity w.1.val)
              t (n+1) (w.1.val/2+1) w.2).coeff i.val : ℂ) *
                HeatRemainderExpansion.heatRemainder t i.val (n-z.1.val/2) u) z.2 := by
  let P := TaylorKernelAlgebra.shiftedTaylorPolynomial E (WeightedTransferBounds.parity w.1.val)
    t (n+1) (w.1.val/2+1) w.2
  have hz : z.1.val/2 ≤ n := by have := z.1.isLt; omega
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  have hP : (∑ i : Fin (n+1), C (P.coeff i.val) * X^i.val) = P := by
    dsimp only [P]
    simp_rw [TaylorKernelAlgebra.shiftedTaylorPolynomial_coeff E (WeightedTransferBounds.parity w.1.val)
      t (n+1) (w.1.val/2+1) w.2 _ (by omega) (Fin.isLt _)]
    exact TaylorKernelAlgebra.shiftedTaylorPolynomial_reconstruction E (WeightedTransferBounds.parity w.1.val)
      t (n+1) (w.1.val/2+1) w.2 (by omega)
  have hb := backward_polynomialCombination_heat E z.1.val (d-1-z.1.val) t ht (n+1)
    (fun i => P.coeff i.val) z.2
  rw [hP, prefix_numberUp n d z.1.val hlo hhi z.1.isLt] at hb
  rw [prefixKernel_eq_backward_polynomial E t ht n d hlo hhi]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div]
  rw [show (backward E z.1.val (d-1-z.1.val) t P z.2 : ℂ) = _ from hb]
  simp only [Complex.ofReal_pow]
  congr 1
  rw [← birth_power_ratio E n (z.1.val/2) (w.1.val/2) hz hw]
  ring

theorem entireMoment_power_polyValue (E : BoundedPaths.Environment) (rowDual colDual : Bool)
    (a x y : ℕ) :
    HeatRemainderExpansion.entireMoment E rowDual (fun z => z^a * polyValue E.rates colDual y z) x =
      MixedLevelKernel.crossIntegral E rowDual colDual a x y := by
  unfold HeatRemainderExpansion.entireMoment MixedLevelKernel.crossIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    have hp : polyValue E.rates rowDual x (u : ℂ) = (((Q E.rates rowDual x).eval u : ℝ) : ℂ) :=
      Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) u
    rw [hp]
    ring

/-- The actual forward transfer is the polynomial-removable-remainder
spectral moment, with the exact number of Up factors retained. -/
theorem natProduct_eq_entireMoment_remainder (E : BoundedPaths.Environment)
    (l k x y : ℕ) (hlk : l ≤ k) :
    (natProduct E.rates l (k-l) x y : ℂ) = (E.rates.birth 0 : ℂ)^(k/2-l/2) *
      HeatRemainderExpansion.entireMoment E (WeightedTransferBounds.parity l)
        (TaylorKernelRemainder.remainder (fun z => polyValue E.rates (WeightedTransferBounds.parity k) y z)
          (k/2-l/2)) x := by
  rw [PolynomialTransferDictionary.natProduct_eq_remainder_integral E l k x y hlk]
  unfold HeatRemainderExpansion.entireMoment
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    have hp : polyValue E.rates (WeightedTransferBounds.parity l) x (u : ℂ) =
        (((Q E.rates (WeightedTransferBounds.parity l) x).eval u : ℝ) : ℂ) :=
      Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) u
    rw [hp]
    ring

/-- Universal Taylor cancellation inside the actual row spectral integral.
This formula is valid in every row/column rank sector and at spectral zero. -/
theorem prefixKernel_remainder (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    (prefixKernel E t n d z w : ℂ) =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) +
      ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ * (E.rates.birth 0 : ℂ)^(w.1.val/2) *
        (HeatRemainderExpansion.entireMoment E (WeightedTransferBounds.parity z.1.val)
          (TaylorKernelRemainder.remainder
            (fun u => u^(n-w.1.val/2) * polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u)
            (n-z.1.val/2)) z.2 -
          TaylorKernelRemainder.remainderIntegral E (WeightedTransferBounds.parity z.1.val)
            (WeightedTransferBounds.parity w.1.val) t (z.1.val/2+1) (w.1.val/2+1) z.2 w.2) := by
  have hz : z.1.val/2 ≤ n := by have := z.1.isLt; omega
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  have hq : Differentiable ℂ (fun u => polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u) := by
    simpa only [polyValue, eval₂_eq_eval_map] using
      ((Q E.rates (WeightedTransferBounds.parity w.1.val) w.2).map (algebraMap ℝ ℂ)).differentiable
  have hU := TaylorKernelRemainder.differentiable_remainder
    (by fun_prop : Differentiable ℂ (fun u => u^(n-w.1.val/2) *
      polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u)) (n-z.1.val/2)
  have hr := TaylorKernelRemainder.differentiable_remainder
    (TaylorKernelRemainder.differentiable_columnFunction E (WeightedTransferBounds.parity w.1.val) t w.2)
    (w.1.val/2+1)
  have hV : Differentiable ℂ (fun u => Complex.exp (-(t : ℂ)*u) * u^(z.1.val/2+1) *
      TaylorKernelRemainder.remainder
        (TaylorKernelRemainder.columnFunction E (WeightedTransferBounds.parity w.1.val) t w.2)
        (w.1.val/2+1) u) := by fun_prop
  rw [prefixKernel_heat E t ht n d hlo hhi]
  have he : (fun u => ∑ i : Fin (n+1),
      ((TaylorKernelAlgebra.shiftedTaylorPolynomial E (WeightedTransferBounds.parity w.1.val)
        t (n+1) (w.1.val/2+1) w.2).coeff i.val : ℂ) *
          HeatRemainderExpansion.heatRemainder t i.val (n-z.1.val/2) u) =
      fun u => TaylorKernelRemainder.remainder
        (fun v => v^(n-w.1.val/2) * polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 v)
        (n-z.1.val/2) u - Complex.exp (-(t : ℂ)*u) * u^(z.1.val/2+1) *
          TaylorKernelRemainder.remainder
            (TaylorKernelRemainder.columnFunction E (WeightedTransferBounds.parity w.1.val) t w.2)
            (w.1.val/2+1) u := by
    funext u
    have h := TaylorHeatCancellation.shiftedTaylor_heat_cancellation E (WeightedTransferBounds.parity w.1.val)
      t (n+1) (w.1.val/2+1) (z.1.val/2+1) w.2 (by omega) (by omega) u
    simp only [show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega,
      show n+1-(z.1.val/2+1)=n-z.1.val/2 by omega] at h
    rw [h]
    ring
  rw [he, entireMoment_sub E _ _ _ hU.continuous hV.continuous z.2,
    entireMoment_column_remainder]

theorem gauge_factor_up (E : BoundedPaths.Environment) (l k : ℕ) (hlk : l ≤ k) :
    ((E.rates.birth 0 : ℂ)^(l/2))⁻¹ * (E.rates.birth 0 : ℂ)^(k/2) =
      (E.rates.birth 0 : ℂ)^(k/2-l/2) := by
  have hb : (E.rates.birth (0 : ℤ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne')
  rw [show k/2=l/2+(k/2-l/2) by omega, pow_add, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hb), one_mul]
  congr 1
  omega

/-- Exact all-sector identification of the actual prefix kernel with the
literal source contour kernel, retaining the proved source level gauge.
The prefix size and dummy cutoff disappear from the normalized entries. -/
theorem prefixKernel_gauge (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ)
    {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    (prefixKernel E t n d z w : ℂ) =
      ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ *
        KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
          (CountableGibbsCorrelations.sourcePoint z) (CountableGibbsCorrelations.sourcePoint w) *
            (E.rates.birth 0 : ℂ)^(w.1.val/2) := by
  have hz : z.1.val/2 ≤ n := by have := z.1.isLt; omega
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  by_cases hdown : w.1.val ≤ z.1.val
  · have hMN : w.1.val/2+1 ≤ z.1.val/2+1 := by omega
    have he : TaylorKernelRemainder.remainder
        (fun u => u^(n-w.1.val/2) * polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u)
        (n-z.1.val/2) =
        fun u => u^((z.1.val/2+1)-(w.1.val/2+1)) *
          polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u := by
      funext u
      simpa only [show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega,
        show n+1-(z.1.val/2+1)=n-z.1.val/2 by omega] using
        TaylorHeatCancellation.shiftedColumn_remainder_of_M_le_N E (WeightedTransferBounds.parity w.1.val)
          (n+1) (w.1.val/2+1) (z.1.val/2+1) w.2 (by omega) hMN u
    have hn : (if z=w then (1 : ℂ) else 0) -
        (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) = 0 := by
      simpa only [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
        congrArg Complex.ofReal (negativePart_down E.rates z w hdown)
    rw [prefixKernel_remainder E t ht n d hlo hhi, he, entireMoment_power_polyValue, hn,
      sourceKernel_remainder E t z w hr]
    simp only [zero_add, hdown, ite_true]
    ring
  · have hup : z.1.val ≤ w.1.val := by omega
    have hNM : z.1.val/2+1 ≤ w.1.val/2+1 := by omega
    have he : TaylorKernelRemainder.remainder
        (fun u => u^(n-w.1.val/2) * polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u)
        (n-z.1.val/2) =
        TaylorKernelRemainder.remainder
          (fun u => polyValue E.rates (WeightedTransferBounds.parity w.1.val) w.2 u)
          (w.1.val/2-z.1.val/2) := by
      funext u
      simpa only [show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega,
        show n+1-(z.1.val/2+1)=n-z.1.val/2 by omega,
        show (w.1.val/2+1)-(z.1.val/2+1)=w.1.val/2-z.1.val/2 by omega] using
        TaylorHeatCancellation.shiftedColumn_remainder_of_N_le_M E (WeightedTransferBounds.parity w.1.val)
          (n+1) (w.1.val/2+1) (z.1.val/2+1) w.2 (by omega) hNM u
    have hn : z ≠ w := by
      intro heq
      have hh := congrArg (fun p : Fin d × ℕ => p.1.val) heq
      omega
    have hp := natProduct_eq_entireMoment_remainder E z.1.val w.1.val z.2 w.2 hup
    rw [← gauge_factor_up E z.1.val w.1.val hup] at hp
    rw [prefixKernel_remainder E t ht n d hlo hhi, he, sourceKernel_remainder E t z w hr]
    simp only [hn, ite_false, hup, ite_true, hdown, add_zero, zero_sub]
    rw [hp]
    ring

#print axioms prefixKernel_eq_backward_polynomial
#print axioms backward_polynomialCombination_heat
#print axioms prefixKernel_heat
#print axioms prefixKernel_remainder
#print axioms prefixKernel_gauge
end KM.PrefixKernelIdentification
