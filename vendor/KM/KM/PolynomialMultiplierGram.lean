module

public import KM.PolynomialMultiplierTransfers
public import KM.ElementaryGramInverse
public import Mathlib.RingTheory.PowerSeries.Inverse

                                                                       
                                                                        
                                                                         
                                                                        
                                                    

                                                           
                                                                      
                                                                          
                                                                      
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.PolynomialMultiplierTransfers
open ElementaryGramInverse ElementaryGramLimit SpectralCoefficients

/-- The actual Taylor coefficients at zero represented as a formal series. -/
def multiplierSeries (t : ℝ) (p : Polynomial ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (multiplierCoeff t p)

@[simp] theorem multiplierSeries_coeff (t : ℝ) (p : Polynomial ℝ) (j : ℕ) :
    PowerSeries.coeff j (multiplierSeries t p) = multiplierCoeff t p j :=
  PowerSeries.coeff_mk _ _

@[simp] theorem multiplierSeries_constantCoeff (t : ℝ) (p : Polynomial ℝ) :
    PowerSeries.constantCoeff (multiplierSeries t p) = p.eval 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, multiplierSeries_coeff, multiplierCoeff_zero]

/-- The genuine formal reciprocal coefficient of the Taylor series. -/
def reciprocalCoeff (t : ℝ) (p : Polynomial ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j ((multiplierSeries t p)⁻¹)

/-- Lower coefficient matrix in canonical real degree order, followed by
one identity coordinate per permanent dummy particle. -/
def coefficientBlock (N d : ℕ) (f : PowerSeries ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    if i.val < N then
      if j.val ≤ i.val then PowerSeries.coeff (i.val-j.val) f else 0
    else if i = j then 1 else 0

@[simp] theorem coefficientBlock_one (N d : ℕ) :
    coefficientBlock N d 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp [coefficientBlock]
  · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    by_cases hji : j.val ≤ i.val
    · have hsub : i.val-j.val ≠ 0 := by omega
      simp [coefficientBlock, hji, hsub, he]
    · simp [coefficientBlock, hji, he]

/-- Multiplication of finite coefficient blocks is actual convolution.
The proof also accounts for cross entries and the permanent dummy block. -/
theorem coefficientBlock_mul (N d : ℕ) (f g : PowerSeries ℝ) :
    coefficientBlock N d f * coefficientBlock N d g = coefficientBlock N d (f*g) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < N
  · by_cases hij : j.val ≤ i.val
    · calc
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin d => j.val ≤ k.val ∧ k.val ≤ i.val),
            PowerSeries.coeff (i.val-k.val) f * PowerSeries.coeff (k.val-j.val) g := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k.val ≤ i.val
          · have hkN : k.val < N := by omega
            by_cases hjk : j.val ≤ k.val <;> simp [coefficientBlock, hi, hk, hkN, hjk]
          · simp [coefficientBlock, hi, hk]
        _ = ∑ a ∈ Finset.range (i.val-j.val+1),
              PowerSeries.coeff a f * PowerSeries.coeff (i.val-j.val-a) g := by
          apply Finset.sum_bij (fun k _ => i.val-k.val)
          · intro k hk
            have hk := (Finset.mem_filter.mp hk).2
            exact Finset.mem_range.mpr (by omega)
          · intro k hk l hl he
            have hk := (Finset.mem_filter.mp hk).2
            have hl := (Finset.mem_filter.mp hl).2
            exact Fin.ext (by omega)
          · intro a ha
            have ha := Finset.mem_range.mp ha
            let k : Fin d := ⟨i.val-a, by have := i.isLt; omega⟩
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp [k]; omega
            · dsimp [k]; omega
          · intro k hk
            have hk := (Finset.mem_filter.mp hk).2
            rw [show i.val-j.val-(i.val-k.val)=k.val-j.val by omega]
        _ = _ := by
          rw [coefficientBlock, ite_eq_left hi, ite_eq_left hij, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    · rw [coefficientBlock, ite_eq_left hi, ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val ≤ i.val
      · have hkN : k.val < N := by omega
        have hjk : ¬ j.val ≤ k.val := by omega
        simp [coefficientBlock, hi, hkN, hjk]
      · simp [coefficientBlock, hi, hk]
  · rw [Finset.sum_eq_single i]
    · simp [coefficientBlock, hi]
    · intro k _ hk
      simp [coefficientBlock, hi, Ne.symm hk]
    · simp

theorem coefficientBlock_det (N d : ℕ) (hN : N ≤ d) (f : PowerSeries ℝ) :
    (coefficientBlock N d f).det = PowerSeries.constantCoeff f ^ N := by
  rw [Matrix.det_of_isLowerTriangular]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Fin.prod_univ_add]
    simp [coefficientBlock, PowerSeries.coeff_zero_eq_constantCoeff,
      show ∀ i : Fin m, ¬ N + i.val < N from fun _ => by omega]
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hne : i ≠ j := ne_of_lt hij
    have hle : ¬ j.val ≤ i.val := by omega
    simp [coefficientBlock, hne, hle]

/-- Physical entries are true Taylor coefficient pairings. -/
def multiplierGram (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ActualGramLimit.gramFromPairing E n d (fun j b =>
    if b ≤ j then multiplierCoeff t p (j-b) else 0)

/-- The exact insertion scaling and permutation apply to the multiplier
coefficient block without any change in the dummy part. -/
theorem multiplierGram_factor_entry (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    multiplierGram E t p n d i j =
      insertionScale E n i.val *
        coefficientBlock (n+1) d (multiplierSeries t p) (insertionEquiv n d hlo hhi i) j := by
  by_cases hi : i.val % 2 = 0
  · have hdeg : n-i.val/2 < n+1 := by omega
    by_cases hj : j.val < n+1
    · simp [multiplierGram, ActualGramLimit.gramFromPairing, insertionScale, insertionEquiv,
        coefficientBlock, hi, hj, hdeg]
    · have hj' : ¬ j.val ≤ n-i.val/2 := by omega
      simp [multiplierGram, ActualGramLimit.gramFromPairing, insertionScale, insertionEquiv,
        coefficientBlock, hi, hj, hdeg, hj']
  · have hdeg : ¬ n+1+i.val/2 < n+1 := by omega
    by_cases hj : j.val < n+1
    · have hne : n+1+i.val/2 ≠ j.val := by omega
      simp [multiplierGram, ActualGramLimit.gramFromPairing, insertionScale, insertionEquiv,
        coefficientBlock, hi, hj, hdeg, Fin.ext_iff, hne]
    · simp [multiplierGram, ActualGramLimit.gramFromPairing, insertionScale, insertionEquiv,
        coefficientBlock, hi, hj, hdeg, Fin.ext_iff,
        show (n+1+i.val/2 = j.val) ↔ i.val/2 = j.val-(n+1) by omega]

private theorem canonicalMatrix_zero (n d : ℕ) : canonicalMatrix 0 n d = 1 := by
  ext i j
  unfold canonicalMatrix
  rw [neg_zero, taylorMatrix_zero]
  by_cases hi : i.val < n+1
  · by_cases hj : j.val < n+1
    · simp [hi, hj]
    · have he : i ≠ j := fun h => by subst j; exact hj hi
      simp [hi, hj, he]
  · simp [hi, Matrix.one_apply]

theorem multiplierGram_factor (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    multiplierGram E t p n d =
      elementaryGram E 0 n d * coefficientBlock (n+1) d (multiplierSeries t p) := by
  ext i j
  rw [multiplierGram_factor_entry E t p n d hlo hhi, Matrix.mul_apply]
  simp only [elementaryGram_factor_entry E 0 n d hlo hhi, canonicalMatrix_zero, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (insertionEquiv n d hlo hhi i)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The actual limiting normalization is the packed scalar times
`p(0)^(n+1)`, for either physically possible prefix depth. -/
theorem multiplierGram_det (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    (multiplierGram E t p n d).det =
      PackedPolynomial.scalar E.rates (n+1) * p.eval 0 ^ (n+1) := by
  rw [multiplierGram_factor E t p n d hlo hhi, Matrix.det_mul,
    coefficientBlock_det (n+1) d (by omega), multiplierSeries_constantCoeff]
  congr 1
  have hd : d = 2*n+1 ∨ d = 2*n+2 := by omega
  rcases hd with hd | hd
  · subst d
    rw [← coefficientMomentGram_eq E false 0 le_rfl]
    exact ActualGramLimit.original_limit_det E n 0 le_rfl
  · subst d
    rw [← coefficientMomentGram_eq E true 0 le_rfl]
    exact ActualGramLimit.dual_limit_det E n 0 le_rfl

theorem multiplierGram_det_ne_zero (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (hp : p.eval 0 ≠ 0) (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    (multiplierGram E t p n d).det ≠ 0 := by
  rw [multiplierGram_det E t p n d hlo hhi]
  exact mul_ne_zero (PackedSpectralLaw.scalar_ne_zero E (n+1)) (pow_ne_zero _ hp)

/-- Canonical degree/dummy row, insertion-order column. -/
def multiplierInverseEntry (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n i j : ℕ) : ℝ :=
  if i < n+1 then
    if j%2 = 0 then
      (if n-j/2 ≤ i then reciprocalCoeff t p (i-(n-j/2)) else 0) /
        ((-1 : ℝ)^(j/2) * E.rates.birth 0^(n-j/2))
    else 0
  else if j%2 = 0 then 0 else if i-(n+1) = j/2 then 1 else 0

theorem multiplierInverseEntry_eq_block (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    multiplierInverseEntry E t p n i.val j.val =
      coefficientBlock (n+1) d ((multiplierSeries t p)⁻¹) i (insertionEquiv n d hlo hhi j) /
        insertionScale E n j.val := by
  by_cases hi : i.val < n+1
  · by_cases hj : j.val % 2 = 0
    · simp [multiplierInverseEntry, coefficientBlock, insertionEquiv, insertionScale, reciprocalCoeff,
        hi, hj]
    · have hdeg : ¬ n+1+j.val/2 ≤ i.val := by omega
      simp [multiplierInverseEntry, coefficientBlock, insertionEquiv, insertionScale, hi, hj, hdeg]
  · by_cases hj : j.val % 2 = 0
    · have hne : i.val ≠ n-j.val/2 := by omega
      simp [multiplierInverseEntry, coefficientBlock, insertionEquiv, insertionScale, hi, hj, hne,
        Fin.ext_iff]
    · simp [multiplierInverseEntry, coefficientBlock, insertionEquiv, insertionScale, hi, hj,
        Fin.ext_iff, show (i.val-(n+1) = j.val/2) ↔ i.val = n+1+j.val/2 by omega]

/-- Exact inverse of the limiting Gram, expressed through the actual local
reciprocal series, including the permanent dummy columns. -/
theorem multiplierGram_inverse_apply (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (hp : p.eval 0 ≠ 0) (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    (multiplierGram E t p n d)⁻¹ i j = multiplierInverseEntry E t p n i.val j.val := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j => multiplierInverseEntry E t p n i.val j.val
  suffices hA : multiplierGram E t p n d * A = 1 by
    rw [Matrix.inv_eq_right_inv hA]
  ext i j
  rw [Matrix.mul_apply]
  simp only [A]
  simp_rw [multiplierGram_factor_entry E t p n d hlo hhi,
    multiplierInverseEntry_eq_block E t p n d hlo hhi]
  let f := multiplierSeries t p
  let e := insertionEquiv n d hlo hhi
  have hconst : PowerSeries.constantCoeff f ≠ 0 := by simpa [f] using hp
  change (∑ k, insertionScale E n i.val * coefficientBlock (n+1) d f (e i) k *
    (coefficientBlock (n+1) d f⁻¹ k (e j) / insertionScale E n j.val)) = _
  calc
    _ = (insertionScale E n i.val / insertionScale E n j.val) *
        ∑ k : Fin d, coefficientBlock (n+1) d f (e i) k *
          coefficientBlock (n+1) d f⁻¹ k (e j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (insertionScale E n i.val / insertionScale E n j.val) *
        (1 : Matrix (Fin d) (Fin d) ℝ) (e i) (e j) := by
      rw [← Matrix.mul_apply, coefficientBlock_mul, PowerSeries.mul_inv_cancel _ hconst,
        coefficientBlock_one]
    _ = _ := by
      by_cases he : i = j
      · subst j
        simp [insertionScale_ne_zero]
      · have hs : e i ≠ e j := fun h => he (e.injective h)
        simp [he, hs]

end KM.PolynomialMultiplierTransfers
