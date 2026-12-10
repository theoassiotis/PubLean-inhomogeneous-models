module

public import KM.CountableBackwardPropagation
public import KM.HeatRemainderExpansion

                                                                             
                                                                              
                                                                        

                                                        
                                                                           
                                                                           
                                                                        
                                                                          
                                                                       
                                                                      
                                                                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.BackwardHeatRemainder
open WeightedMomentBounds WeightedTransferBounds FiniteTransferPropagation SpectralCoefficients
open CountableBackwardPropagation HeatRemainderExpansion

/-- Actual positive finite-interval path sum, without a spatial cutoff. -/
def natPositiveProduct (R : Rates) (l m x b : ℕ) : ℝ :=
  intervalProduct (fun l a b => |natStep R l a b|) l m x b

theorem positiveProduct_eq_natPositiveProduct (R : Rates) (B l m : ℕ) (a b : Fin B) :
    positiveProduct R B l m a b = natPositiveProduct R l m a.val b.val := by
  have hs : positiveStep R B = fun l (a b : Fin B) => |natStep R l a.val b.val| := by
    funext l a b
    exact congrArg abs (step_eq_natStep R B l a b)
  unfold positiveProduct natPositiveProduct
  rw [hs]
  exact matrixProduct_eq_intervalProduct (fun l a b => |natStep R l a b|)
    (fun l a b h => by rw [natStep_zero_below R l a b h, abs_zero]) B l m a b

theorem natPositiveProduct_nonneg (R : Rates) (l m x b : ℕ) :
    0 ≤ natPositiveProduct R l m x b := by
  let B := max x b + 1
  have hx : x < B := by dsimp [B]; omega
  have hb : b < B := by dsimp [B]; omega
  simpa only [positiveProduct_eq_natPositiveProduct] using
    positiveProduct_nonneg R B l m ⟨x, hx⟩ ⟨b, hb⟩

theorem natPositiveProduct_zero_below (R : Rates) (l m x b : ℕ) (h : b < x) :
    natPositiveProduct R l m x b = 0 := intervalProduct_zero_below _ _ _ _ _ h

theorem abs_natProduct_le_natPositiveProduct (R : Rates) (l m x b : ℕ) :
    |natProduct R l m x b| ≤ natPositiveProduct R l m x b := by
  let B := max x b + 1
  have hx : x < B := by dsimp [B]; omega
  have hb : b < B := by dsimp [B]; omega
  simpa only [positiveProduct_eq_natPositiveProduct, finiteproduct_eq_natProduct] using
    abs_product_le_positiveProduct R B l m ⟨x, hx⟩ ⟨b, hb⟩

theorem natPositiveProduct_entry_bound (E : BoundedPaths.Environment) (l m x b : ℕ) :
    natPositiveProduct E.rates l m x b ≤ growthConstant E.rates ^ m *
      (Q E.rates (parity (l + m)) b).eval (-1) := by
  let B := max x b + 1
  have hx : x < B := by dsimp [B]; omega
  have hb : b < B := by dsimp [B]; omega
  simpa only [positiveProduct_eq_natPositiveProduct] using
    positiveProduct_entry_bound E.positive E.halfLine B l m ⟨x, hx⟩ ⟨b, hb⟩

private theorem joint_zero_outside (R : Rates) (l m x b z : ℕ)
    (hz : z ∉ Finset.Icc x b) :
    |natStep R l x z| * natPositiveProduct R (l + 1) m z b = 0 := by
  have ho : z < x ∨ b < z := by
    simp only [Finset.mem_Icc] at hz
    omega
  rcases ho with h | h
  · rw [natStep_zero_below R l x z h, abs_zero, zero_mul]
  · rw [natPositiveProduct_zero_below R (l + 1) m z b h, mul_zero]

/-- Exact positive column sum for splitting off the first transfer. -/
theorem natPositiveProduct_succ_tsum (R : Rates) (l m x b : ℕ) :
    (∑' z, |natStep R l x z| * natPositiveProduct R (l + 1) m z b) =
      natPositiveProduct R l (m + 1) x b := by
  rw [tsum_eq_sum (s := Finset.Icc x b) (fun z hz => joint_zero_outside R l m x b z hz)]
  rfl

/-- The actual absolute path/terminal double series is summable. -/
theorem backward_joint_majorant_summable (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    Summable (fun bz : ℕ × ℕ => |natStep E.rates l x bz.2| *
      natPositiveProduct E.rates (l + 1) m bz.2 bz.1 *
      |moment E (parity (l + (m + 1))) t p bz.1|) := by
  apply (summable_prod_of_nonneg (fun bz => mul_nonneg
    (mul_nonneg (abs_nonneg _) (natPositiveProduct_nonneg E.rates (l + 1) m bz.2 bz.1))
    (abs_nonneg _))).2
  constructor
  · intro b
    apply summable_of_ne_finset_zero (s := Finset.Icc x b)
    intro z hz
    rw [joint_zero_outside E.rates l m x b z hz, zero_mul]
  · simp_rw [tsum_mul_right, natPositiveProduct_succ_tsum]
    apply (terminalMajorant_summable E l (m + 1) t ht p).of_norm_bounded
    intro b
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (natPositiveProduct_nonneg E.rates l (m + 1) x b) (abs_nonneg _))]
    calc
      _ ≤ (growthConstant E.rates ^ (m + 1) *
          (Q E.rates (parity (l + (m + 1))) b).eval (-1)) *
          |moment E (parity (l + (m + 1))) t p b| :=
        mul_le_mul_of_nonneg_right (natPositiveProduct_entry_bound E l (m + 1) x b) (abs_nonneg _)
      _ = _ := by unfold terminalMajorant; ring

/-- Actual absolute Fubini input for the signed backward double series. -/
theorem backward_joint_summable (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    Summable (fun bz : ℕ × ℕ => natStep E.rates l x bz.2 *
      natProduct E.rates (l + 1) m bz.2 bz.1 *
      moment E (parity (l + (m + 1))) t p bz.1) := by
  apply (backward_joint_majorant_summable E l m t ht p x).of_norm_bounded
  intro bz
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (abs_natProduct_le_natPositiveProduct E.rates (l + 1) m bz.2 bz.1) (abs_nonneg _))
    (abs_nonneg _)

/-- The actual countable backward propagation satisfies the first-step
recursion; the exchange of infinite sums uses the proved absolute series. -/
theorem backward_succ (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    backward E l (m + 1) t p x =
      ∑' z, natStep E.rates l x z * backward E (l + 1) m t p z := by
  let q : ℕ → ℝ := moment E (parity (l + (m + 1))) t p
  let F : ℕ → ℕ → ℝ := fun b z => natStep E.rates l x z *
    natProduct E.rates (l + 1) m z b * q b
  have hF : Summable (Function.uncurry F) := backward_joint_summable E l m t ht p x
  have hz (b z : ℕ) (h : z ∉ Finset.Icc x b) : F b z = 0 := by
    have ho : z < x ∨ b < z := by simp only [Finset.mem_Icc] at h; omega
    rcases ho with h | h
    · simp only [F, natStep_zero_below E.rates l x z h, zero_mul]
    · simp only [F, natProduct_zero_below E.rates (l + 1) m z b h, mul_zero, zero_mul]
  have hb (b : ℕ) : (∑' z, F b z) = natProduct E.rates l (m + 1) x b * q b := by
    rw [tsum_eq_sum (s := Finset.Icc x b) (hz b), natProduct_succ, Finset.sum_mul]
  change (∑' b, natProduct E.rates l (m + 1) x b * q b) = _
  calc
    _ = ∑' b, ∑' z, F b z := tsum_congr fun b => (hb b).symm
    _ = ∑' z, ∑' b, F b z := hF.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro z
      simp only [F, q, mul_assoc, tsum_mul_left, backward, backwardTerm,
        show l + (m + 1) = (l + 1) + m by omega]

/-- The first-step series itself is genuinely summable with the actual
backward propagation as its value. -/
theorem backward_succ_hasSum (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    HasSum (fun z => natStep E.rates l x z * backward E (l + 1) m t p z)
      (backward E l (m + 1) t p x) := by
  have hs := (backward_joint_summable E l m t ht p x).prod_symm.prod
  have he : l + (m + 1) = (l + 1) + m := by omega
  simp only [Prod.swap, mul_assoc, tsum_mul_left, he] at hs
  change Summable (fun z => natStep E.rates l x z * backward E (l + 1) m t p z) at hs
  exact hs.hasSum_iff.mpr (backward_succ E l m t ht p x).symm

/-- The exact number of Up steps in the physical transfer interval. -/
def numberUp (l m : ℕ) : ℕ := (l + m) / 2 - l / 2

@[simp] theorem numberUp_zero (l : ℕ) : numberUp l 0 = 0 := by simp [numberUp]

theorem numberUp_succ_same (l m : ℕ) (hl : (l + 1) % 2 = 1) :
    numberUp l (m + 1) = numberUp (l + 1) m := by unfold numberUp; omega

theorem numberUp_succ_up (l m : ℕ) (hl : (l + 1) % 2 ≠ 1) :
    numberUp l (m + 1) = numberUp (l + 1) m + 1 := by unfold numberUp; omega

/-- The zeroth removable heat remainder is exactly the actual heat-monomial
spectral moment, for every real time and both parities. -/
theorem realMoment_heat_zero (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (j x : ℕ) :
    realMoment E dual (heatRemainder t j 0) x = moment E dual t (X ^ j) x := by
  have he (u : ℝ) : realTest (heatRemainder t j 0) u = Real.exp (-t * u) * u ^ j := by
    have hc : heatRemainder t j 0 (u : ℂ) = ((Real.exp (-t * u) * u ^ j : ℝ) : ℂ) := by
      simp only [heatRemainder, TaylorKernelRemainder.remainder_zero, heatFunction,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    change (heatRemainder t j 0 (u : ℂ)).re = _
    rw [hc, Complex.ofReal_re]
  simp only [realMoment, moment, he, eval_pow, eval_X]

/-- Actual countable backward propagation equals the removable heat Taylor
remainder, with precisely one positive wall-birth factor per Up step. -/
theorem backward_eq_heatRemainder (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (j x : ℕ) :
    backward E l m t (X ^ j) x =
      E.rates.birth 0 ^ numberUp l m *
        realMoment E (parity l) (heatRemainder t j (numberUp l m)) x := by
  induction m generalizing l x with
  | zero =>
    rw [backward_zero, numberUp_zero, pow_zero, one_mul]
    exact (realMoment_heat_zero E (parity l) t j x).symm
  | succ m ih =>
    rw [backward_succ E l m t ht]
    simp_rw [ih]
    by_cases hl : (l + 1) % 2 = 1
    · have hl0 : l % 2 = 0 := by omega
      have hp0 : parity l = false := by simp [parity, hl0]
      have hp1 : parity (l + 1) = true := by simp [parity, hl]
      calc
        _ = ∑' z, E.rates.birth 0 ^ numberUp (l + 1) m *
            (BackwardMomentPropagation.sameCoefficient E.rates x z *
              realMoment E true (heatRemainder t j (numberUp (l + 1) m)) z) := by
          apply tsum_congr
          intro z
          rw [hp1]
          by_cases hxz : x ≤ z
          · simp only [natStep, hl, ite_true, BackwardMomentPropagation.sameCoefficient, hxz, mul_one]
            ring
          · simp [natStep, hl, BackwardMomentPropagation.sameCoefficient, hxz]
        _ = E.rates.birth 0 ^ numberUp (l + 1) m *
            realMoment E false (heatRemainder t j (numberUp (l + 1) m)) x :=
          ((heat_same_hasSum E t j (numberUp (l + 1) m) x).mul_left _).tsum_eq
        _ = _ := by rw [numberUp_succ_same l m hl, hp0]
    · have hl1 : l % 2 = 1 := by omega
      have hl0 : (l + 1) % 2 = 0 := by omega
      have hp0 : parity l = true := by simp [parity, hl1]
      have hp1 : parity (l + 1) = false := by simp [parity, hl0]
      calc
        _ = ∑' z, E.rates.birth 0 ^ numberUp (l + 1) m *
            (BackwardMomentPropagation.upCoefficient E.rates x z *
              realMoment E false (heatRemainder t j (numberUp (l + 1) m)) z) := by
          apply tsum_congr
          intro z
          rw [hp1]
          by_cases hxz : x < z
          · simp only [natStep, hl, ite_false, BackwardMomentPropagation.upCoefficient, hxz, ite_true, mul_one]
            ring
          · simp [natStep, hl, BackwardMomentPropagation.upCoefficient, hxz]
        _ = E.rates.birth 0 ^ numberUp (l + 1) m *
            (E.rates.birth 0 * realMoment E true
              (heatRemainder t j (numberUp (l + 1) m + 1)) x) :=
          ((heat_up_hasSum E t j (numberUp (l + 1) m) x).mul_left _).tsum_eq
        _ = _ := by rw [numberUp_succ_up l m hl, hp0, pow_succ]; ring

#print axioms backward_joint_summable
#print axioms backward_succ
#print axioms backward_succ_hasSum
#print axioms backward_eq_heatRemainder

end KM.BackwardHeatRemainder
