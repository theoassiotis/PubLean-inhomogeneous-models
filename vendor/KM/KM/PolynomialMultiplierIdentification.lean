module

public import KM.PolynomialMultiplierPrefix
public import KM.PolynomialMultiplierTaylor
public import KM.PrefixKernelIdentification

/-! Exact contraction of the limiting padded inverse Gram and the history
row. The resulting real polynomial uses the actual local Taylor coefficients
of the quotient, including at spectral endpoints. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.PolynomialMultiplierTransfers
open SpectralCoefficients FiniteTransferPropagation WeightedTransferBounds
open CountableBackwardPropagation HistoryStabilization CoherentFactorKernel
open TaylorKernelRemainder HeatRemainderExpansion
open PrefixKernelIdentification (sum_fin_if_lt backward_polynomialCombination prefix_numberUp
  birth_power_ratio ofHeight_isDual)

private theorem scale_ratio (E : BoundedPaths.Environment) (n L a : ℕ)
    (ha : a ≤ L) (hL : L ≤ n) :
    ((-1 : ℝ)^a * E.rates.birth 0 ^ (L-a)) /
      ((-1 : ℝ)^a * E.rates.birth 0 ^ (n-a)) =
        (E.rates.birth 0 ^ (n-L))⁻¹ := by
  have hbirth : E.rates.birth (0 : ℤ) ≠ 0 := by simpa using (E.positive.birth_nat_pos 0).ne'
  rw [show n-a=(n-L)+(L-a) by omega, pow_add]
  field_simp [hbirth]

private theorem inverse_history_live (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n l i j y : ℕ) (hi : i < n+1) (hl : l/2 ≤ n)
    (hj : j ≤ l) (he : j%2=0) (hdeg : n-j/2 ≤ i) :
    multiplierInverseEntry E t p n i j * history E.rates l j y =
      (reciprocalCoeff t p (i-(n-j/2)) *
        (Q E.rates (parity l) y).coeff (l/2-j/2)) / E.rates.birth 0 ^ (n-l/2) := by
  simp only [multiplierInverseEntry, hi, he, hdeg, history, hj, ite_true]
  calc
    _ = (reciprocalCoeff t p (i-(n-j/2)) *
        (Q E.rates (parity l) y).coeff (l/2-j/2)) *
          (((-1 : ℝ)^(j/2) * E.rates.birth 0 ^ (l/2-j/2)) /
            ((-1 : ℝ)^(j/2) * E.rates.birth 0 ^ (n-j/2))) := by ring
    _ = _ := by
      rw [scale_ratio E n (l/2) (j/2) (by omega) hl]
      ring

private theorem inverse_history_term (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n l i j y : ℕ) (hi : i < n+1) (hl : l/2 ≤ n) :
    multiplierInverseEntry E t p n i j * history E.rates l j y =
      if j ≤ l ∧ j%2=0 ∧ n-j/2 ≤ i then
        (reciprocalCoeff t p (i-(n-j/2)) *
          (Q E.rates (parity l) y).coeff (l/2-j/2)) / E.rates.birth 0 ^ (n-l/2)
      else 0 := by
  by_cases hj : j ≤ l
  · by_cases he : j%2=0
    · by_cases hdeg : n-j/2 ≤ i
      · rw [ite_eq_left ⟨hj, he, hdeg⟩]
        exact inverse_history_live E t p n l i j y hi hl hj he hdeg
      · simp [multiplierInverseEntry, history, hi, hj, he, hdeg]
    · simp [multiplierInverseEntry, history, hi, hj, he]
  · simp [history, hj]

/-- The actual inverse-Gram/history contraction is one shifted finite Taylor
coefficient, divided by the exact source birth-rate gauge. -/
theorem inverse_history_sum (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2)
    (l : Fin d) (i : Fin (n+1)) (y : ℕ) :
    (∑ j : Fin d, multiplierInverseEntry E t p n i.val j.val * history E.rates l.val j.val y) =
      (if n-l.val/2 ≤ i.val then quotientCoeff t p (Q E.rates (parity l.val) y) (i.val-(n-l.val/2)) else 0) /
        E.rates.birth 0 ^ (n-l.val/2) := by
  have hL : l.val/2 ≤ n := by have := l.isLt; omega
  simp_rw [inverse_history_term E t p n l.val i.val _ y i.isLt hL]
  by_cases hki : n-l.val/2 ≤ i.val
  · rw [ite_eq_left hki]
    calc
      _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin d =>
          j.val ≤ l.val ∧ j.val%2=0 ∧ n-j.val/2 ≤ i.val)),
          (reciprocalCoeff t p (i.val-(n-j.val/2)) *
            (Q E.rates (parity l.val) y).coeff (l.val/2-j.val/2)) /
              E.rates.birth 0 ^ (n-l.val/2) := by rw [Finset.sum_filter]
      _ = ∑ r ∈ Finset.range (i.val-(n-l.val/2)+1),
          (reciprocalCoeff t p (i.val-(n-l.val/2)-r) *
            (Q E.rates (parity l.val) y).coeff r) /
              E.rates.birth 0 ^ (n-l.val/2) := by
        apply Finset.sum_bij (fun j _ => l.val/2-j.val/2)
        · intro j hj
          obtain ⟨hjl,hje,hjd⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j hj k hk he
          obtain ⟨hjl,hje,hjd⟩ := (Finset.mem_filter.mp hj).2
          obtain ⟨hkl,hke,hkd⟩ := (Finset.mem_filter.mp hk).2
          apply Fin.ext
          omega
        · intro r hr
          have hr := Finset.mem_range.mp hr
          let j : Fin d := ⟨2*(l.val/2-r), by have := l.isLt; omega⟩
          refine ⟨j, ?_, ?_⟩
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, by dsimp [j]; omega⟩
          · dsimp [j]
            omega
        · intro j hj
          obtain ⟨hjl,hje,hjd⟩ := (Finset.mem_filter.mp hj).2
          rw [show i.val-(n-j.val/2) = i.val-(n-l.val/2)-(l.val/2-j.val/2) by omega]
      _ = _ := by rw [← Finset.sum_div]; rfl
  · rw [ite_eq_right hki, zero_div]
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ (j.val ≤ l.val ∧ j.val%2=0 ∧ n-j.val/2 ≤ i.val) := by
      intro h
      omega
    rw [ite_eq_right hn]


/-- The literal finite Taylor polynomial of the actual column function. -/
def taylorPolynomial (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ)
    (M y : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range M, C (quotientCoeff t p (Q E.rates dual y) r) * X^r

theorem taylorPolynomial_coeff (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ)
    (M y j : ℕ) :
    (taylorPolynomial E dual t p M y).coeff j = if j < M then quotientCoeff t p (Q E.rates dual y) j else 0 := by
  simp [taylorPolynomial, coeff_C_mul, coeff_X_pow, Finset.mem_range]

/-- The polynomial appearing after inverse-Gram contraction in a prefix of
real rank K, observed in a column level of real rank M. -/
def shiftedTaylorPolynomial (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ)
    (K M y : ℕ) : Polynomial ℝ := X^(K-M) * taylorPolynomial E dual t p M y

theorem shiftedTaylorPolynomial_coeff (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ)
    (K M y j : ℕ) (hMK : M ≤ K) (hj : j < K) :
    (shiftedTaylorPolynomial E dual t p K M y).coeff j =
      if K-M ≤ j then quotientCoeff t p (Q E.rates dual y) (j-(K-M)) else 0 := by
  rw [shiftedTaylorPolynomial, coeff_X_pow_mul', taylorPolynomial_coeff]
  by_cases hk : K-M ≤ j
  · have hdeg : j-(K-M) < M := by omega
    simp [hk, hdeg]
  · simp [hk]

/-- Finite monomial reconstruction in exactly the real terminal-column range. -/
theorem shiftedTaylorPolynomial_reconstruction (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (p : Polynomial ℝ) (K M y : ℕ) (hMK : M ≤ K) :
    (∑ i : Fin K, C (if K-M ≤ i.val then quotientCoeff t p (Q E.rates dual y) (i.val-(K-M)) else 0) * X^i.val) =
      shiftedTaylorPolynomial E dual t p K M y := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  change (∑ i : Fin K, (fun i : ℕ => if j=i then
    (if K-M ≤ i then quotientCoeff t p (Q E.rates dual y) (i-(K-M)) else 0) else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if j=i then
    (if K-M ≤ i then quotientCoeff t p (Q E.rates dual y) (i-(K-M)) else 0) else 0) K]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  rw [shiftedTaylorPolynomial, coeff_X_pow_mul', taylorPolynomial_coeff]
  by_cases hj : j < K
  · by_cases hk : K-M ≤ j
    · have hd : j-(K-M) < M := by omega
      simp [hj, hk, hd]
    · simp [hj, hk]
  · by_cases hk : K-M ≤ j
    · have hd : ¬ j-(K-M) < M := by omega
      simp [hj, hk, hd]
    · simp [hj, hk]

/-- The exact inverse-Gram/history contraction, summed against the actual
terminal moments, is one genuine extended backward polynomial column. -/
theorem prefixKernel_eq_backward_polynomial (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (n d : ℕ)
    (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    prefixKernel E t p n d z w =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
      backward E z.1.val (d-1-z.1.val) t
        (shiftedTaylorPolynomial E (parity w.1.val) t p (n+1) (w.1.val/2+1) w.2 * p) z.2 /
          E.rates.birth 0^(n-w.1.val/2) := by
  unfold prefixKernel
  simp_rw [multiplierGram_inverse_apply E t p hp n d hlo hhi]
  congr 1
  let c : ℕ → ℝ := fun i => if n-w.1.val/2 ≤ i then
    quotientCoeff t p (Q E.rates (parity w.1.val) w.2) (i-(n-w.1.val/2)) else 0
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  calc
    _ = ∑ i : Fin d, if i.val < n+1 then
        backward E z.1.val (d-1-z.1.val) t (X^i.val * p) z.2 *
          ∑ j : Fin d, multiplierInverseEntry E t p n i.val j.val *
            history E.rates w.1.val j.val w.2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [terminalPropagation]
      split_ifs
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · simp
    _ = ∑ i : Fin (n+1), backward E z.1.val (d-1-z.1.val) t (X^i.val * p) z.2 *
        ∑ j : Fin d, multiplierInverseEntry E t p n i.val j.val *
          history E.rates w.1.val j.val w.2 :=
      sum_fin_if_lt d (n+1) (by omega) (fun i =>
        backward E z.1.val (d-1-z.1.val) t (X^i * p) z.2 *
          ∑ j : Fin d, multiplierInverseEntry E t p n i j.val * history E.rates w.1.val j.val w.2)
    _ = (∑ i : Fin (n+1), c i.val * backward E z.1.val (d-1-z.1.val) t (X^i.val * p) z.2) /
        E.rates.birth 0^(n-w.1.val/2) := by
      simp_rw [inverse_history_sum E t p n d hlo hhi w.1]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [c]
      ring
    _ = _ := by
      have he : (∑ i : Fin (n+1), C (c i.val) * X^i.val) =
          shiftedTaylorPolynomial E (parity w.1.val) t p (n+1) (w.1.val/2+1) w.2 := by
        simpa only [c, show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega] using
          shiftedTaylorPolynomial_reconstruction E (parity w.1.val) t p
            (n+1) (w.1.val/2+1) w.2 (by omega)
      rw [← he, Finset.sum_mul, PrefixKernelIdentification.backward_finset_sum E _ _ t ht]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← Polynomial.smul_eq_C_mul, PrefixKernelIdentification.backward_smul]

private theorem shiftedTaylorPolynomial_eval₂_source (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (n d : ℕ) (w : Fin d × ℕ) (u : ℂ) :
    (shiftedTaylorPolynomial E (parity w.1.val) t p (n+1) (w.1.val/2+1) w.2).eval₂
      (algebraMap ℝ ℂ) u =
        u^(n-w.1.val/2) * localTruncation E.rates t p (CountableGibbsCorrelations.sourcePoint w) u := by
  simp only [shiftedTaylorPolynomial, taylorPolynomial, localTruncation,
    CountableGibbsCorrelations.sourcePoint, CountableGibbsCorrelations.ofHeight_second, rowSize,
    show n+1-(w.1.val/2+1)=n-w.1.val/2 by omega,
    eval₂_mul, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_C]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show (algebraMap ℝ ℂ) (quotientCoeff t p (Q E.rates (parity w.1.val) w.2) a) =
    (quotientCoeff t p (Q E.rates (parity w.1.val) w.2) a : ℂ) from rfl]
  rw [← ofHeight_isDual w.1.val, quotientCoeff_eq_source E.rates t p hp (Level.ofHeight w.1.val, w.2)]

/-- The actual countable kernel has the source's shifted Taylor truncation
as its positive term, including the exact level gauge and atom at zero. -/
theorem prefixKernel_remainder (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (n d : ℕ)
    (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    (prefixKernel E t p n d z w : ℂ) =
      (if z=w then 1 else 0) -
        (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) +
      ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ * (E.rates.birth 0 : ℂ)^(w.1.val/2) *
        entireMoment E (parity z.1.val)
          (remainder (fun u => u^(n-w.1.val/2) * multiplier t p u *
            localTruncation E.rates t p (CountableGibbsCorrelations.sourcePoint w) u)
            (n-z.1.val/2)) z.2 := by
  have hz : z.1.val/2 ≤ n := by have := z.1.isLt; omega
  have hw : w.1.val/2 ≤ n := by have := w.1.isLt; omega
  let P := shiftedTaylorPolynomial E (parity w.1.val) t p (n+1) (w.1.val/2+1) w.2
  have he : multiplier t (P*p) = fun u => u^(n-w.1.val/2) * multiplier t p u *
      localTruncation E.rates t p (CountableGibbsCorrelations.sourcePoint w) u := by
    funext u
    change Complex.exp (-(t : ℂ)*u) * (P*p).eval₂ (algebraMap ℝ ℂ) u = _
    rw [eval₂_mul, shiftedTaylorPolynomial_eval₂_source E t p hp n d w u]
    unfold multiplier
    ring
  rw [prefixKernel_eq_backward_polynomial E t ht p hp n d hlo hhi]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div]
  rw [ofReal_backward_eq_remainder E _ _ t ht, prefix_numberUp n d z.1.val hlo hhi z.1.isLt, he]
  simp only [Complex.ofReal_pow]
  congr 1
  rw [← birth_power_ratio E n (z.1.val/2) (w.1.val/2) hz hw]
  ring

end KM.PolynomialMultiplierTransfers
