module
public import KM.BilateralNaturalComparisons
/-! Literal bilateral natural-boundary conditions are preserved by the
source dual birth μ(x+1), death λ(x). Finite real normalization precedes
nonnegative sums, and the positive-origin tail comparison retains all four
source series (10)--(13). The dual operation is not treated as an involution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped ENNReal BigOperators
namespace KM.BilateralDualNatural
open BilateralNaturalComparisons

theorem dual_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    PositiveRates (dualRates R) := by
  refine ⟨?_,?_,?_⟩
  · intro x _
    exact hR.2.1 (x+1) (Or.inl hL) (Or.inl hL)
  · intro x _ _
    exact hR.1 x (Or.inl hL)
  · simp [dualRates,hL]

theorem dual_inverse_edge {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) (j : ℤ) :
    ((dualRates R).birth j * weight (dualRates R) j)⁻¹=weight R (j+1)/R.birth 0 := by
  change (R.death (j+1) * dualWeight R j)⁻¹= _
  rw [dualWeight_eq_birth_zero_div hR (Or.inl hL)]
  have hb := (hR.1 j (Or.inl hL)).ne'
  have hd := (hR.2.1 (j+1) (Or.inl hL) (Or.inl hL)).ne'
  have hp := (hR.weight_pos (Or.inl hL : InLattice R.lattice j)).ne'
  have hc := (hR.1 0 (Or.inl hL)).ne'
  have hbal := hR.weight_detailed_balance (x := j) (Or.inl hL)
  field_simp [hb,hd,hp,hc]
  nlinarith [hbal]

theorem dual_pair_real {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) (j i : ℤ) :
    ((dualRates R).birth j * weight (dualRates R) j)⁻¹ * weight (dualRates R) i=
      weight R (j+1) * (R.birth i * weight R i)⁻¹ := by
  rw [dual_inverse_edge hR hL]
  change weight R (j+1) / R.birth 0 * dualWeight R i= _
  rw [dualWeight_eq_birth_zero_div hR (Or.inl hL)]
  have hc := (hR.1 0 (Or.inl hL)).ne'
  field_simp [hc]

theorem dual_pair {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) (j i : ℤ) :
    ENNReal.ofReal (((dualRates R).birth j * weight (dualRates R) j)⁻¹) *
        ENNReal.ofReal (weight (dualRates R) i)=
      ENNReal.ofReal (weight R (j+1)) * ENNReal.ofReal ((R.birth i * weight R i)⁻¹) := by
  have hd := dual_positive hR hL
  rw [← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos (hd.1 j (Or.inl hL))
    (hd.weight_pos (Or.inl hL)))).le,dual_pair_real hR hL,
    ENNReal.ofReal_mul (hR.weight_pos (Or.inl hL)).le]

theorem dual_column {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (j : ℤ) (s : Finset ℤ) :
    ENNReal.ofReal (((dualRates R).birth j * weight (dualRates R) j)⁻¹) *
        ∑ i ∈ s, ENNReal.ofReal (weight (dualRates R) i)=
      ENNReal.ofReal (weight R (j+1)) * ∑ i ∈ s, ENNReal.ofReal ((R.birth i * weight R i)⁻¹) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => dual_pair hR hL j i)

theorem dual_row {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (j : ℤ) (s : Finset ℤ) :
    ENNReal.ofReal (weight (dualRates R) j) *
        ∑ i ∈ s, ENNReal.ofReal (((dualRates R).birth i * weight (dualRates R) i)⁻¹)=
      ENNReal.ofReal ((R.birth j * weight R j)⁻¹) * ∑ i ∈ s, ENNReal.ofReal (weight R (i+1)) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using dual_pair hR hL i j

theorem sum_Icc_shift_one (f : ℤ → ℝ≥0∞) (a b : ℤ) :
    (∑ i ∈ Finset.Icc a b, f (i+1))=∑ k ∈ Finset.Icc (a+1) (b+1), f k := by
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    have := Finset.mem_Icc.mp hi
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro k hk
    have := Finset.mem_Icc.mp hk
    refine ⟨k-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro _ _
    rfl

def positiveMassComparison (R : Rates) : ℝ := 1 + weight R 1 / weight R 2

theorem positiveMassComparison_pos {R : Rates} (hR : PositiveRates R) :
    0 < positiveMassComparison R := by
  have h1 := hR.weight_nat_pos 1
  have h2 := hR.weight_nat_pos 2
  exact add_pos zero_lt_one (div_pos h1 h2)

theorem positive_prefix_bound {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    (∑ k ∈ Finset.range (n+2), ENNReal.ofReal (weight R ((k : ℤ)+1))) ≤
      ENNReal.ofReal (positiveMassComparison R) *
        ∑ k ∈ Finset.range (n+1), ENNReal.ofReal (weight R ((k : ℤ)+2)) := by
  have h1 : 0 < weight R 1 := by simpa using hR.weight_nat_pos 1
  have h2 : 0 < weight R 2 := by simpa using hR.weight_nat_pos 2
  have hlo : weight R 2 ≤ ∑ k ∈ Finset.range (n+1), weight R ((k : ℤ)+2) := by
    simpa using Finset.single_le_sum (f := fun k : ℕ => weight R ((k : ℤ)+2))
      (fun k _ => (hR.weight_pos (Or.inr (by omega))).le)
      (show 0 ∈ Finset.range (n+1) by simp)
  have hm := mul_le_mul_of_nonneg_left hlo (div_pos h1 h2).le
  have hcancel : weight R 1 / weight R 2 * weight R 2=weight R 1 := by field_simp
  rw [hcancel] at hm
  have hreal : (∑ k ∈ Finset.range (n+2), weight R ((k : ℤ)+1)) ≤
      positiveMassComparison R * ∑ k ∈ Finset.range (n+1), weight R ((k : ℤ)+2) := by
    rw [show n+2=(n+1)+1 by omega,Finset.sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,Nat.cast_zero,zero_add]
    unfold positiveMassComparison
    nlinarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hR.weight_pos (Or.inr (by omega))).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hR.weight_pos (Or.inr (by omega))).le),
    ← ENNReal.ofReal_mul (positiveMassComparison_pos hR).le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The first dual positive-tail series is exactly source (11), after
its zero first column is removed. -/
theorem dual_right_first_eq {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    (∑' n : ℕ, let j : ℤ := n+1
      ENNReal.ofReal (((dualRates R).birth j * weight (dualRates R) j)⁻¹) *
        ∑ i ∈ Finset.Icc (1 : ℤ) j, ENNReal.ofReal (weight (dualRates R) i))=
    (∑' n : ℕ, let j : ℤ := n+1
      ENNReal.ofReal (weight R j) * ∑ i ∈ Finset.Icc (1 : ℤ) (j-1),
        ENNReal.ofReal ((R.birth i * weight R i)⁻¹)) := by
  simp only [dual_column hR hL]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero,zero_add,sub_self,Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℤ)<1),
    Finset.sum_empty,mul_zero,zero_add]
  apply tsum_congr
  intro n
  congr 2
  congr 1
  omega

/-- The first dual negative-tail series is exactly source (13); the
normalization-site column removed in the index shift is literally zero. -/
theorem dual_left_first_eq {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    (∑' n : ℕ, let j : ℤ := -((n : ℤ)+1)
      ENNReal.ofReal (((dualRates R).birth j * weight (dualRates R) j)⁻¹) *
        ∑ i ∈ Finset.Icc (j+1) (-1 : ℤ), ENNReal.ofReal (weight (dualRates R) i))=
    (∑' n : ℕ, let j : ℤ := -((n : ℤ)+1)
      ENNReal.ofReal (weight R j) * ∑ i ∈ Finset.Icc j (-1 : ℤ),
        ENNReal.ofReal ((R.birth i * weight R i)⁻¹)) := by
  simp only [dual_column hR hL]
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero,zero_add,neg_add_cancel,Finset.Icc_eq_empty_of_lt (by norm_num : (-1 : ℤ)<0),
    Finset.sum_empty,mul_zero,zero_add]
  apply tsum_congr
  intro n
  congr 2

theorem dual_right_second_normalized {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    (∑' n : ℕ, let j : ℤ := n+1
      ENNReal.ofReal (weight (dualRates R) j) * ∑ i ∈ Finset.Icc (1 : ℤ) (j-1),
        ENNReal.ofReal (((dualRates R).birth i * weight (dualRates R) i)⁻¹))=
      ∑' n : ℕ, ENNReal.ofReal ((R.birth ((n : ℤ)+1) * weight R ((n : ℤ)+1))⁻¹) *
        ∑ k ∈ Finset.range n, ENNReal.ofReal (weight R ((k : ℤ)+2)) := by
  simp only [dual_row hR hL]
  simp only [add_sub_cancel_right,sum_Icc_positive]
  apply tsum_congr
  intro n
  congr 1

theorem dual_left_second_ge {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    (∑' n : ℕ, let j : ℤ := -((n : ℤ)+1)
      ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
        ∑ i ∈ Finset.Icc (j+1) (-1 : ℤ), ENNReal.ofReal (weight R i)) ≤
    (∑' n : ℕ, let j : ℤ := -((n : ℤ)+1)
      ENNReal.ofReal (weight (dualRates R) j) *
        ∑ i ∈ Finset.Icc j (-1 : ℤ),
          ENNReal.ofReal (((dualRates R).birth i * weight (dualRates R) i)⁻¹)) := by
  simp only [dual_row hR hL]
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  rw [sum_Icc_shift_one (fun i => ENNReal.ofReal (weight R i)) (-((n : ℤ)+1)) (-1)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have := Finset.mem_Icc.mp hi
    simp only [Finset.mem_Icc]
    constructor <;> omega
  · intro _ _ _
    exact zero_le

/-- Only one finite origin term is removed. Every remaining original
positive-prefix term is controlled by a finite constant times its dual
second-series counterpart. -/
theorem dual_right_second_eq_top {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) :
    (∑' n : ℕ, let j : ℤ := n+1
      ENNReal.ofReal (weight (dualRates R) j) * ∑ i ∈ Finset.Icc (1 : ℤ) (j-1),
        ENNReal.ofReal (((dualRates R).birth i * weight (dualRates R) i)⁻¹))=∞ := by
  rw [dual_right_second_normalized hR hL]
  let A : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((R.birth ((n : ℤ)+1) * weight R ((n : ℤ)+1))⁻¹)
  let P : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (weight R ((n : ℤ)+1))
  have hsource : (∑' n : ℕ, A n * ∑ k ∈ Finset.range (n+1), P k)=∞ := by
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal ((R.birth ((n : ℤ)+1) * weight R ((n : ℤ)+1))⁻¹) *
          ∑ i ∈ Finset.Icc (1 : ℤ) ((n : ℤ)+1), ENNReal.ofReal (weight R i) := by
        apply tsum_congr
        intro n
        rw [show (n : ℤ)+1=((n+1 : ℕ) : ℤ) by omega,sum_Icc_positive]
        rfl
      _ = ∞ := hN.1
  have htail : (∑' n : ℕ, A (n+1) * ∑ k ∈ Finset.range (n+2), P k)=∞ := by
    conv_lhs at hsource => rw [tsum_eq_zero_add' ENNReal.summable]
    have hfinite : A 0 * ∑ k ∈ Finset.range (0+1), P k ≠ ∞ := by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
    simpa only [Nat.add_assoc] using (ENNReal.add_eq_top.mp hsource).resolve_left hfinite
  let D : ℕ → ℝ≥0∞ := fun n => A n * ∑ k ∈ Finset.range n, ENNReal.ofReal (weight R ((k : ℤ)+2))
  have hbound : (∑' n : ℕ, A (n+1) * ∑ k ∈ Finset.range (n+2), P k) ≤
      ENNReal.ofReal (positiveMassComparison R) * ∑' n : ℕ, D n := by
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (positiveMassComparison R) * D (n+1) := by
        apply ENNReal.tsum_le_tsum
        intro n
        have hp := mul_le_mul_right (positive_prefix_bound hR n) (A (n+1))
        simpa only [P,D,mul_assoc,mul_left_comm] using hp
      _ = ENNReal.ofReal (positiveMassComparison R) * ∑' n : ℕ, D (n+1) := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_succ_le D) _
  have htop : ENNReal.ofReal (positiveMassComparison R) * ∑' n : ℕ, D n=∞ := by
    apply top_unique
    simpa only [htail] using hbound
  change (∑' n : ℕ, D n)=∞
  by_contra hn
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) htop

/-- All four literal bilateral source series hold for the actual source
dual rates. No shifted double dual or new boundary hypothesis is substituted. -/
theorem dual_naturalBilateral {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) : NaturalBilateral (dualRates R) := by
  refine ⟨?_,dual_right_second_eq_top hR hL hN,?_,?_⟩
  · rw [dual_right_first_eq hR hL]
    exact hN.2.1
  · rw [dual_left_first_eq hR hL]
    exact hN.2.2.2
  · apply top_unique
    simpa only [hN.2.2.1] using dual_left_second_ge hR hL

#print axioms dual_positive
#print axioms dual_pair
#print axioms positive_prefix_bound
#print axioms dual_right_first_eq
#print axioms dual_left_first_eq
#print axioms dual_right_second_eq_top
#print axioms dual_naturalBilateral
end KM.BilateralDualNatural
