module

public import KM.ElementaryGramInverse
public import KM.HistoryStabilization
public import KM.TaylorKernelRemainder

/-! Finite Taylor algebra for the actual insertion-order inverse Gram and
history. All powers and wall birth factors retain the checked source gauge;
no literal kernel or correlation identity is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Polynomial
open scoped BigOperators
namespace KM.TaylorKernelAlgebra
open ElementaryGramInverse HistoryStabilization SpectralCoefficients WeightedTransferBounds

private theorem scale_ratio (E : BoundedPaths.Environment) (n L a : ℕ)
    (ha : a ≤ L) (hL : L ≤ n) :
    ((-1 : ℝ)^a * E.rates.birth 0 ^ (L-a)) /
      ((-1 : ℝ)^a * E.rates.birth 0 ^ (n-a)) =
        (E.rates.birth 0 ^ (n-L))⁻¹ := by
  have hbirth : E.rates.birth (0 : ℤ) ≠ 0 := by simpa using (E.positive.birth_nat_pos 0).ne'
  rw [show n-a=(n-L)+(L-a) by omega, pow_add]
  field_simp [hbirth]

private theorem inverse_history_live (E : BoundedPaths.Environment) (t : ℝ)
    (n l i j y : ℕ) (hi : i < n+1) (hl : l/2 ≤ n)
    (hj : j ≤ l) (he : j%2=0) (hdeg : n-j/2 ≤ i) :
    inverseEntry E t n i j * history E.rates l j y =
      (t^(i-(n-j/2)) / ((i-(n-j/2)).factorial : ℝ) *
        (Q E.rates (parity l) y).coeff (l/2-j/2)) / E.rates.birth 0 ^ (n-l/2) := by
  simp only [inverseEntry, hi, he, hdeg, history, hj, ite_true]
  calc
    _ = (t^(i-(n-j/2)) / ((i-(n-j/2)).factorial : ℝ) *
        (Q E.rates (parity l) y).coeff (l/2-j/2)) *
          (((-1 : ℝ)^(j/2) * E.rates.birth 0 ^ (l/2-j/2)) /
            ((-1 : ℝ)^(j/2) * E.rates.birth 0 ^ (n-j/2))) := by ring
    _ = _ := by
      rw [scale_ratio E n (l/2) (j/2) (by omega) hl]
      ring

private theorem inverse_history_term (E : BoundedPaths.Environment) (t : ℝ)
    (n l i j y : ℕ) (hi : i < n+1) (hl : l/2 ≤ n) :
    inverseEntry E t n i j * history E.rates l j y =
      if j ≤ l ∧ j%2=0 ∧ n-j/2 ≤ i then
        (t^(i-(n-j/2)) / ((i-(n-j/2)).factorial : ℝ) *
          (Q E.rates (parity l) y).coeff (l/2-j/2)) / E.rates.birth 0 ^ (n-l/2)
      else 0 := by
  by_cases hj : j ≤ l
  · by_cases he : j%2=0
    · by_cases hdeg : n-j/2 ≤ i
      · rw [ite_eq_left ⟨hj, he, hdeg⟩]
        exact inverse_history_live E t n l i j y hi hl hj he hdeg
      · simp [inverseEntry, history, hi, hj, he, hdeg]
    · simp [inverseEntry, history, hi, hj, he]
  · simp [history, hj]

/-- The actual inverse-Gram/history contraction is one shifted finite Taylor
coefficient, divided by the exact source birth-rate gauge. -/
theorem inverse_history_sum (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2)
    (l : Fin d) (i : Fin (n+1)) (y : ℕ) :
    (∑ j : Fin d, inverseEntry E t n i.val j.val * history E.rates l.val j.val y) =
      (if n-l.val/2 ≤ i.val then dualCoeff E (parity l.val) t (i.val-(n-l.val/2)) y else 0) /
        E.rates.birth 0 ^ (n-l.val/2) := by
  have hL : l.val/2 ≤ n := by have := l.isLt; omega
  simp_rw [inverse_history_term E t n l.val i.val _ y i.isLt hL]
  by_cases hki : n-l.val/2 ≤ i.val
  · rw [ite_eq_left hki]
    calc
      _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin d =>
          j.val ≤ l.val ∧ j.val%2=0 ∧ n-j.val/2 ≤ i.val)),
          (t^(i.val-(n-j.val/2)) / ((i.val-(n-j.val/2)).factorial : ℝ) *
            (Q E.rates (parity l.val) y).coeff (l.val/2-j.val/2)) /
              E.rates.birth 0 ^ (n-l.val/2) := by rw [Finset.sum_filter]
      _ = ∑ r ∈ Finset.range (i.val-(n-l.val/2)+1),
          (t^(i.val-(n-l.val/2)-r) / ((i.val-(n-l.val/2)-r).factorial : ℝ) *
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
def taylorPolynomial (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (M y : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range M, C (dualCoeff E dual t r y) * X^r

theorem taylorPolynomial_coeff (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (M y j : ℕ) :
    (taylorPolynomial E dual t M y).coeff j = if j < M then dualCoeff E dual t j y else 0 := by
  simp [taylorPolynomial, coeff_C_mul, coeff_X_pow, Finset.mem_range]

/-- The polynomial appearing after inverse-Gram contraction in a prefix of
real rank K, observed in a column level of real rank M. -/
def shiftedTaylorPolynomial (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (K M y : ℕ) : Polynomial ℝ := X^(K-M) * taylorPolynomial E dual t M y

theorem shiftedTaylorPolynomial_coeff (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (K M y j : ℕ) (hMK : M ≤ K) (hj : j < K) :
    (shiftedTaylorPolynomial E dual t K M y).coeff j =
      if K-M ≤ j then dualCoeff E dual t (j-(K-M)) y else 0 := by
  rw [shiftedTaylorPolynomial, coeff_X_pow_mul', taylorPolynomial_coeff]
  by_cases hk : K-M ≤ j
  · have hdeg : j-(K-M) < M := by omega
    simp [hk, hdeg]
  · simp [hk]

/-- The actual limiting inverse Gram contracted with actual real history. -/
theorem gramInverse_history_sum (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2)
    (l i : Fin d) (hi : i.val < n+1) (y : ℕ) :
    (∑ j : Fin d, (ElementaryGramLimit.elementaryGram E t n d)⁻¹ i j *
      history E.rates l.val j.val y) =
        (shiftedTaylorPolynomial E (parity l.val) t (n+1) (l.val/2+1) y).coeff i.val /
          E.rates.birth 0 ^ (n-l.val/2) := by
  simp_rw [elementaryGram_inverse_apply E t n d hlo hhi]
  have h := inverse_history_sum E t n d hlo hhi l ⟨i.val, hi⟩ y
  have hL : l.val/2 ≤ n := by have := l.isLt; omega
  rw [shiftedTaylorPolynomial_coeff E (parity l.val) t (n+1) (l.val/2+1) y i.val
    (by omega) hi]
  simpa only [show n+1-(l.val/2+1)=n-l.val/2 by omega] using h


/-- Finite monomial reconstruction in exactly the real terminal-column range. -/
theorem shiftedTaylorPolynomial_reconstruction (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (K M y : ℕ) (hMK : M ≤ K) :
    (∑ i : Fin K, C (if K-M ≤ i.val then dualCoeff E dual t (i.val-(K-M)) y else 0) * X^i.val) =
      shiftedTaylorPolynomial E dual t K M y := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  change (∑ i : Fin K, (fun i : ℕ => if j=i then
    (if K-M ≤ i then dualCoeff E dual t (i-(K-M)) y else 0) else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if j=i then
    (if K-M ≤ i then dualCoeff E dual t (i-(K-M)) y else 0) else 0) K]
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

end KM.TaylorKernelAlgebra
