module

public import KM.ElementaryGramLimit
public import KM.TaylorCoefficientDeterminant

/-! Explicit inverse of the elementary limiting padded Gram matrix.
The actual insertion order, alternating signs and birth-rate powers are
retained. Finite Taylor inversion is derived from the finite binomial theorem
in Mathlib. No inverse identity is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.ElementaryGramInverse
open ElementaryGramLimit TaylorCoefficientDeterminant

/-- Finite exponential coefficient convolution, valid at every real argument. -/
theorem taylor_convolution (s t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), s ^ k / (k.factorial : ℝ) *
      (t ^ (n - k) / ((n - k).factorial : ℝ))) =
        (s + t) ^ n / (n.factorial : ℝ) := by
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hcoef : (1 : ℝ) / ((k.factorial : ℝ) * ((n-k).factorial : ℝ)) =
      (n.choose k : ℝ) / (n.factorial : ℝ) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    simpa only [one_mul, mul_assoc] using hfac.symm
  calc
    _ = s^k * t^(n-k) * (1 / ((k.factorial : ℝ) * ((n-k).factorial : ℝ))) := by ring
    _ = s^k * t^(n-k) * ((n.choose k : ℝ) / (n.factorial : ℝ)) := by rw [hcoef]
    _ = _ := by ring


/-- Finite Taylor coefficient matrices compose by addition of arguments. -/
theorem taylorMatrix_mul (s t : ℝ) (N : ℕ) :
    expCoefficientMatrix s N * expCoefficientMatrix t N = expCoefficientMatrix (s+t) N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hji : j.val ≤ i.val
  · calc
      _ = ∑ k ∈ (Finset.univ.filter (fun k : Fin N => j.val ≤ k.val ∧ k.val ≤ i.val)),
          expCoefficientMatrix s N i k * expCoefficientMatrix t N k j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : j.val ≤ k.val ∧ k.val ≤ i.val
        · simp [h]
        · have h' : ¬ k.val ≤ i.val ∨ ¬ j.val ≤ k.val := by omega
          rcases h' with h' | h' <;> simp [expCoefficientMatrix, h']
      _ = ∑ r ∈ Finset.range (i.val-j.val+1),
          s^(i.val-j.val-r) / ((i.val-j.val-r).factorial : ℝ) *
            (t^r / (r.factorial : ℝ)) := by
        apply Finset.sum_bij (fun k _ => k.val-j.val)
        · intro k hk
          have hk := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)
        · intro k hk l hl he
          have hk := (Finset.mem_filter.mp hk).2
          have hl := (Finset.mem_filter.mp hl).2
          apply Fin.ext
          omega
        · intro r hr
          have hr := Finset.mem_range.mp hr
          refine ⟨⟨j.val+r, by have := i.isLt; omega⟩, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro k hk
          obtain ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
          simp only [expCoefficientMatrix, hjk, hki, ite_true]
          rw [show i.val-j.val-(k.val-j.val)=i.val-k.val by omega]
      _ = _ := by
        simp only [expCoefficientMatrix, hji, ite_true]
        simpa only [mul_comm, add_comm] using taylor_convolution t s (i.val-j.val)
  · have hij : i.val < j.val := by omega
    rw [show expCoefficientMatrix (s+t) N i j = 0 by simp [expCoefficientMatrix, hji]]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k.val ≤ i.val
    · have hjk : ¬ j.val ≤ k.val := by omega
      simp [expCoefficientMatrix, hjk]
    · simp [expCoefficientMatrix, hki]

@[simp] theorem taylorMatrix_zero (N : ℕ) : expCoefficientMatrix 0 N = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [expCoefficientMatrix]
  · by_cases hji : j.val ≤ i.val
    · have hn : i.val-j.val ≠ 0 := by
        have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
        omega
      simp [expCoefficientMatrix, hji, hn, he]
    · simp [expCoefficientMatrix, hji, he]

theorem taylorMatrix_mul_neg (t : ℝ) (N : ℕ) :
    expCoefficientMatrix t N * expCoefficientMatrix (-t) N = 1 := by
  rw [taylorMatrix_mul, add_neg_cancel, taylorMatrix_zero]

theorem taylorMatrix_inverse (t : ℝ) (N : ℕ) :
    (expCoefficientMatrix t N)⁻¹ = expCoefficientMatrix (-t) N :=
  Matrix.inv_eq_right_inv (taylorMatrix_mul_neg t N)


/-- Actual insertion rows, reordered into ascending real degree followed by
ascending permanent dummy ID. The admissible ranks are 2n+1 and 2n+2. -/
def insertionEquiv (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) : Fin d ≃ Fin d where
  toFun i := ⟨if i.val % 2 = 0 then n-i.val/2 else n+1+i.val/2, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val < n+1 then 2*(n-j.val) else 2*(j.val-(n+1))+1,
    by split_ifs <;> omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv := by
    intro j
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

/-- The genuine insertion-row scale, equal to one on dummy rows. -/
def insertionScale (E : BoundedPaths.Environment) (n i : ℕ) : ℝ :=
  if i % 2 = 0 then (-1)^ (i/2) * E.rates.birth 0 ^ (n-i/2) else 1

theorem insertionScale_ne_zero (E : BoundedPaths.Environment) (n i : ℕ) :
    insertionScale E n i ≠ 0 := by
  unfold insertionScale
  split_ifs
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (E.positive.birth_nat_pos 0).ne')
  · exact one_ne_zero

/-- Canonical real Taylor block and permanent dummy identity. -/
def canonicalMatrix (t : ℝ) (n d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i j =>
  if i.val < n+1 then
    if j.val < n+1 then expCoefficientMatrix (-t) d i j else 0
  else if i = j then 1 else 0


/-- The permanent dummy block is an identity throughout Taylor inversion. -/
theorem canonicalMatrix_mul_neg (t : ℝ) (n d : ℕ) :
    canonicalMatrix t n d * canonicalMatrix (-t) n d = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n+1
  · by_cases hj : j.val < n+1
    · have ht : expCoefficientMatrix (-t) d * expCoefficientMatrix t d = 1 := by
        simpa only [neg_neg] using taylorMatrix_mul_neg (-t) d
      calc
        _ = ∑ k : Fin d, expCoefficientMatrix (-t) d i k * expCoefficientMatrix t d k j := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k.val < n+1
          · simp [canonicalMatrix, hi, hj, hk]
          · have hki : ¬ k.val ≤ i.val := by omega
            simp [canonicalMatrix, hi, hk, expCoefficientMatrix, hki]
        _ = _ := congrFun (congrFun ht i) j
    · have hij : i ≠ j := fun h => by subst j; exact hj hi
      rw [Matrix.one_apply_ne hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val < n+1 <;> simp [canonicalMatrix, hi, hj, hk]
  · rw [Finset.sum_eq_single i]
    · simp [canonicalMatrix, hi, Matrix.one_apply]
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [canonicalMatrix, hi, hik]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim

/-- The actual Gram is the canonical block in the actual insertion order,
with exactly the source-prescribed row scalings. -/
theorem elementaryGram_factor_entry (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    elementaryGram E t n d i j = insertionScale E n i.val *
      canonicalMatrix t n d (insertionEquiv n d hlo hhi i) j := by
  by_cases hi : i.val % 2 = 0
  · have hdeg : n-i.val/2 < n+1 := by omega
    simp [elementaryGram_apply, insertionScale, canonicalMatrix, insertionEquiv,
      expCoefficientMatrix, hi, hdeg]
  · have hdeg : ¬ n+1+i.val/2 < n+1 := by omega
    by_cases hj : j.val < n+1
    · have hne : n+1+i.val/2 ≠ j.val := by omega
      simp [elementaryGram_apply, insertionScale, canonicalMatrix, insertionEquiv,
        hi, hj, hdeg, Fin.ext_iff, hne]
    · simp [elementaryGram_apply, insertionScale, canonicalMatrix, insertionEquiv, hi, hj, hdeg,
        Fin.ext_iff, show (n+1+i.val/2 = j.val) ↔ i.val/2 = j.val-(n+1) by omega]


/-- Explicit inverse entry: rows are canonical monomial/dummy columns;
columns are actual insertion rows. In particular n-j/2 ≤ i is the real
Taylor condition, reversing the row ordering in the original Gram. -/
def inverseEntry (E : BoundedPaths.Environment) (t : ℝ) (n i j : ℕ) : ℝ :=
  if i < n+1 then
    if j % 2 = 0 then
      (if n-j/2 ≤ i then t^(i-(n-j/2)) / ((i-(n-j/2)).factorial : ℝ) else 0) /
        ((-1 : ℝ)^(j/2) * E.rates.birth 0 ^ (n-j/2))
    else 0
  else if j % 2 = 0 then 0 else if i-(n+1) = j/2 then 1 else 0

                                                                               
def explicitInverse (E : BoundedPaths.Environment) (t : ℝ) (n d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => inverseEntry E t n i.val j.val

theorem inverseEntry_eq_canonical (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    inverseEntry E t n i.val j.val =
      canonicalMatrix (-t) n d i (insertionEquiv n d hlo hhi j) / insertionScale E n j.val := by
  by_cases hi : i.val < n+1
  · by_cases hj : j.val % 2 = 0
    · have hdeg : n-j.val/2 < n+1 := by omega
      simp [inverseEntry, insertionScale, canonicalMatrix, insertionEquiv,
        expCoefficientMatrix, hi, hj, hdeg]
    · have hdeg : ¬ n+1+j.val/2 < n+1 := by omega
      simp [inverseEntry, insertionScale, canonicalMatrix, insertionEquiv, hi, hj, hdeg]
  · by_cases hj : j.val % 2 = 0
    · have hne : i.val ≠ n-j.val/2 := by omega
      simp [inverseEntry, insertionScale, canonicalMatrix, insertionEquiv, hi, hj, Fin.ext_iff, hne]
    · simp [inverseEntry, insertionScale, canonicalMatrix, insertionEquiv, hi, hj, Fin.ext_iff,
        show (i.val-(n+1) = j.val/2) ↔ i.val = n+1+j.val/2 by omega]

/-- The explicit matrix is an actual right inverse of the elementary Gram. -/
theorem elementaryGram_mul_explicitInverse (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    elementaryGram E t n d * explicitInverse E t n d = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [explicitInverse]
  simp_rw [elementaryGram_factor_entry E t n d hlo hhi,
    inverseEntry_eq_canonical E t n d hlo hhi]
  calc
    _ = (insertionScale E n i.val / insertionScale E n j.val) *
        ∑ k : Fin d, canonicalMatrix t n d (insertionEquiv n d hlo hhi i) k *
          canonicalMatrix (-t) n d k (insertionEquiv n d hlo hhi j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (insertionScale E n i.val / insertionScale E n j.val) *
        (1 : Matrix (Fin d) (Fin d) ℝ) (insertionEquiv n d hlo hhi i)
          (insertionEquiv n d hlo hhi j) := by
      rw [← Matrix.mul_apply, canonicalMatrix_mul_neg]
    _ = _ := by
      by_cases he : i = j
      · subst j
        simp [insertionScale_ne_zero]
      · have hs : insertionEquiv n d hlo hhi i ≠ insertionEquiv n d hlo hhi j :=
          fun h => he ((insertionEquiv n d hlo hhi).injective h)
        simp [he, hs]

/-- No inverse hypothesis: the literal total inverse equals the explicit matrix. -/
theorem elementaryGram_inverse (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    (elementaryGram E t n d)⁻¹ = explicitInverse E t n d :=
  Matrix.inv_eq_right_inv (elementaryGram_mul_explicitInverse E t n d hlo hhi)

theorem explicitInverse_mul_elementaryGram (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) :
    explicitInverse E t n d * elementaryGram E t n d = 1 :=
  mul_eq_one_comm.mp (elementaryGram_mul_explicitInverse E t n d hlo hhi)

/-- Exact principal inverse-entry formula, including all dummy and cross cases. -/
theorem elementaryGram_inverse_apply (E : BoundedPaths.Environment) (t : ℝ)
    (n d : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (i j : Fin d) :
    (elementaryGram E t n d)⁻¹ i j = inverseEntry E t n i.val j.val := by
  rw [elementaryGram_inverse E t n d hlo hhi]
  rfl

end KM.ElementaryGramInverse
