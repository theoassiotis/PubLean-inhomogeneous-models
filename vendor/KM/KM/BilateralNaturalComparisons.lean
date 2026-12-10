module
public import KM.ReflectedDualNatural
/-! Explicit reflecting half-line comparisons for the literal bilateral
natural-boundary series (10)--(13) of arXiv:1709.10444v2 §2.1, as retained
in source/reader-boundary_spectral.json lines352--355. These comparisons
alone assert no bilateral stochastic-process or nonexplosion theorem.

Reuse: checked weight recurrences and detailed balance in RateLemmas;
nonnegative Tonelli in ReflectedDualLyapunov.triangular_tsum. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators ENNReal
namespace KM.BilateralNaturalComparisons
open ReflectedDualLyapunov

/-- Original nonnegative sites with only the down clock at zero removed. -/
def rightReflected (R : Rates) : Rates :=
  ⟨.halfLine,R.birth,fun x => if x=0 then 0 else R.death x⟩

/-- The negative original half-line viewed through x↦−x, reflected at zero. -/
def leftReflected (R : Rates) : Rates :=
  ⟨.halfLine,fun x => R.death (-x),fun x => if x=0 then 0 else R.birth (-x)⟩

@[simp] theorem right_birth (R : Rates) (x : ℤ) : (rightReflected R).birth x=R.birth x := rfl

@[simp] theorem right_lattice (R : Rates) : (rightReflected R).lattice=.halfLine := rfl
@[simp] theorem left_lattice (R : Rates) : (leftReflected R).lattice=.halfLine := rfl

theorem right_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    PositiveRates (rightReflected R) := by
  refine ⟨?_,?_,?_⟩
  · intro x _
    exact hR.1 x (Or.inl hL)
  · intro x _ hx
    have hx0 : x ≠ 0 := by simpa only [rightReflected,reduceCtorEq,false_or] using hx
    simpa [rightReflected,hx0] using hR.2.1 x (Or.inl hL) (Or.inl hL)
  · intro _
    simp [rightReflected]

theorem left_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    PositiveRates (leftReflected R) := by
  refine ⟨?_,?_,?_⟩
  · intro x _
    exact hR.2.1 (-x) (Or.inl hL) (Or.inl hL)
  · intro x _ hx
    have hx0 : x ≠ 0 := by simpa only [leftReflected,reduceCtorEq,false_or] using hx
    simpa [leftReflected,hx0] using hR.1 (-x) (Or.inl hL)
  · intro _
    simp [leftReflected]

theorem weight_right (R : Rates) (n : ℕ) : weight (rightReflected R) n=weight R n := by
  have hz (i : ℕ) : (i : ℤ)+1 ≠ 0 := by omega
  simp [weight,rightReflected,hz]

theorem weight_left (R : Rates) (n : ℕ) : weight (leftReflected R) n=weight R (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,weight_nat_succ,ih]
    rw [weight_neg_nat_succ]
    have hz : (n : ℤ)+1 ≠ 0 := by omega
    simp [leftReflected,hz]

/-- Finite positive integer interval reindexing, with the origin excluded. -/
theorem sum_Icc_positive (f : ℤ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) n, f i)=∑ k ∈ Finset.range n, f ((k : ℤ)+1) := by
  apply Finset.sum_bij (fun i _ => (i-1).toNat)
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    omega
  · intro k hk
    refine ⟨(k : ℤ)+1,?_,?_⟩
    · simp only [Finset.mem_Icc]
      have := Finset.mem_range.mp hk
      constructor <;> omega
    · simp
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    congr 1
    omega

/-- Finite negative integer interval reindexing, oriented away from zero. -/
theorem sum_Icc_negative (f : ℤ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), f i)=
      ∑ k ∈ Finset.range n, f (-((k : ℤ)+1)) := by
  apply Finset.sum_bij (fun i _ => (-i-1).toNat)
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    omega
  · intro k hk
    refine ⟨-((k : ℤ)+1),?_,?_⟩
    · simp only [Finset.mem_Icc]
      have := Finset.mem_range.mp hk
      constructor <;> omega
    · simp
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    congr 1
    omega

theorem prefix_without_zero_le (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (k+1)) ≤ ∑ k ∈ Finset.range (n+1), f k := by
  rw [Finset.sum_range_succ']
  exact le_self_add

theorem tsum_succ_le (f : ℕ → ℝ≥0∞) : (∑' n, f (n+1)) ≤ ∑' n, f n := by
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  exact le_add_self

/-- Both literal right bilateral conditions imply the reflecting right
comparison's two half-line series, with no new divergence assumption. -/
theorem right_naturalHalfLine {R : Rates} (_hR : PositiveRates R)
    (_hL : R.lattice=.bilateral) (hN : NaturalBilateral R) :
    NaturalHalfLine (rightReflected R) := by
  change firstSeries (rightReflected R)=∞ ∧ secondSeries (rightReflected R)=∞
  constructor
  · apply top_unique
    calc
      ∞ = ∑' n : ℕ, ENNReal.ofReal ((R.birth ((n : ℤ)+1) * weight R ((n : ℤ)+1))⁻¹) *
          ∑ i ∈ Finset.Icc (1 : ℤ) ((n : ℤ)+1), ENNReal.ofReal (weight R i) := hN.1.symm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (((rightReflected R).birth (n+1 : ℕ) * weight (rightReflected R) (n+1 : ℕ))⁻¹) *
          ∑ i ∈ Finset.range (n+1+1), ENNReal.ofReal (weight (rightReflected R) i) := by
        apply ENNReal.tsum_le_tsum
        intro n
        simp only [weight_right,right_birth]
        push_cast
        apply mul_le_mul_right
        rw [show (n : ℤ)+1=((n+1 : ℕ) : ℤ) by push_cast; rfl,sum_Icc_positive]
        exact prefix_without_zero_le (fun i => ENNReal.ofReal (weight R i)) (n+1)
      _ ≤ firstSeries (rightReflected R) := tsum_succ_le
        (fun n => ENNReal.ofReal (((rightReflected R).birth n * weight (rightReflected R) n)⁻¹) *
          ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (weight (rightReflected R) i))
  · apply top_unique
    calc
      ∞ = ∑' n : ℕ, ENNReal.ofReal (weight R ((n : ℤ)+1)) *
          ∑ i ∈ Finset.Icc (1 : ℤ) (((n : ℤ)+1)-1),
            ENNReal.ofReal ((R.birth i * weight R i)⁻¹) := hN.2.1.symm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (weight (rightReflected R) (n+1 : ℕ)) *
          ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (((rightReflected R).birth i * weight (rightReflected R) i)⁻¹) := by
        apply ENNReal.tsum_le_tsum
        intro n
        simp only [weight_right,right_birth]
        push_cast
        simp only [add_sub_cancel_right]
        apply mul_le_mul_right
        rw [sum_Icc_positive]
        exact prefix_without_zero_le (fun i => ENNReal.ofReal ((R.birth i * weight R i)⁻¹)) n
      _ = secondSeries (rightReflected R) := triangular_tsum
        (fun i => ENNReal.ofReal (((rightReflected R).birth i * weight (rightReflected R) i)⁻¹))
        (fun k => ENNReal.ofReal (weight (rightReflected R) k))

/-- Reflection shifts the left edge index by one, exactly as required by
(12),(13); normalization is an equality of finite positive real products. -/
theorem left_edge {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) (n : ℕ) :
    (leftReflected R).birth n * weight (leftReflected R) n =
      R.birth (-((n : ℤ)+1)) * weight R (-((n : ℤ)+1)) := by
  rw [weight_left]
  change R.death (-(n : ℤ)) * weight R (-(n : ℤ)) = _
  have h := hR.weight_detailed_balance (x := -((n : ℤ)+1)) (Or.inl hL)
  have hx : -((n : ℤ)+1)+1= -(n : ℤ) := by ring
  simpa only [hx,mul_comm] using h.symm

/-- Tonelli turns the left comparison's second half-line series into
exactly the literal bilateral source series (13), including all terms. -/
theorem left_secondSeries_eq {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    secondSeries (leftReflected R) =
      ∑' n : ℕ, ENNReal.ofReal (weight R (-((n : ℤ)+1))) *
        ∑ i ∈ Finset.Icc (-((n : ℤ)+1)) (-1 : ℤ),
          ENNReal.ofReal ((R.birth i * weight R i)⁻¹) := by
  unfold secondSeries
  rw [← triangular_tsum
    (fun i => ENNReal.ofReal (((leftReflected R).birth i * weight (leftReflected R) i)⁻¹))
    (fun k => ENNReal.ofReal (weight (leftReflected R) k))]
  apply tsum_congr
  intro n
  rw [weight_left]
  simp_rw [left_edge hR hL]
  rw [show -((n : ℤ)+1)= -((n+1 : ℕ) : ℤ) by omega,sum_Icc_negative]

/-- The literal two left bilateral conditions imply both natural-boundary
series of the explicit reflecting left comparison. -/
theorem left_naturalHalfLine {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) :
    NaturalHalfLine (leftReflected R) := by
  change firstSeries (leftReflected R)=∞ ∧ secondSeries (leftReflected R)=∞
  constructor
  · apply top_unique
    calc
      ∞ = ∑' n : ℕ, ENNReal.ofReal ((R.birth (-((n : ℤ)+1)) * weight R (-((n : ℤ)+1)))⁻¹) *
          ∑ i ∈ Finset.Icc (-((n : ℤ)+1)+1) (-1 : ℤ), ENNReal.ofReal (weight R i) := hN.2.2.1.symm
      _ ≤ firstSeries (leftReflected R) := by
        unfold firstSeries
        apply ENNReal.tsum_le_tsum
        intro n
        rw [left_edge hR hL]
        simp_rw [weight_left]
        apply mul_le_mul_right
        rw [show -((n : ℤ)+1)+1= -(n : ℤ) by ring,sum_Icc_negative]
        simpa only [Nat.cast_add,Nat.cast_one] using
          prefix_without_zero_le (fun i => ENNReal.ofReal (weight R (-(i : ℤ)))) n
  · rw [left_secondSeries_eq hR hL]
    exact hN.2.2.2

#print axioms weight_right
#print axioms weight_left
#print axioms right_naturalHalfLine
#print axioms left_edge
#print axioms left_secondSeries_eq
#print axioms left_naturalHalfLine
end KM.BilateralNaturalComparisons
