module
public import KM.NaturalBoundaryLyapunov

                                                                           
                                                                         
                                                                     
                                                                            
                                                                           

                                                        
                                                                         
                                                              
                                                                          
                                                                             
                                                                          
                                                                        
                                                                  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators ENNReal Topology
namespace KM.ReflectedDualLyapunov
open NaturalBoundaryLyapunov

/-- Auxiliary reflecting comparison rates, not a replacement source dual. -/
def reflectedDual (R : Rates) : Rates :=
  ⟨.halfLine, fun x => R.death (x + 1), fun x => if x = 0 then 0 else R.birth x⟩

@[simp] theorem reflectedDual_lattice (R : Rates) : (reflectedDual R).lattice = .halfLine := rfl
@[simp] theorem reflectedDual_death_zero (R : Rates) : (reflectedDual R).death 0 = 0 := by
  simp [reflectedDual]

theorem reflectedDual_positive {R : Rates} (hR : PositiveRates R) :
    PositiveRates (reflectedDual R) := by
  refine ⟨?_,?_,fun _ => reflectedDual_death_zero R⟩
  · intro x hx
    have hx0 : 0 ≤ x := by simpa [reflectedDual,InLattice] using hx
    exact hR.2.1 (x + 1) (Or.inr (by omega)) (Or.inr (by omega))
  · intro x hx hn
    have hx0 : 0 ≤ x := by simpa [reflectedDual,InLattice] using hx
    have hxne : x ≠ 0 := by simpa only [reflectedDual,reduceCtorEq,false_or] using hn
    simpa only [reflectedDual,ite_eq_right hxne] using hR.1 x (Or.inr hx0)

/-- Changing only the zero death rate leaves every nonnegative symmetrizing
weight exactly equal to the genuine killed-dual weight. -/
theorem weight_reflectedDual (R : Rates) (n : ℕ) :
    weight (reflectedDual R) n = dualWeight R n := by
  have hi (i : ℕ) : (i : ℤ) + 1 ≠ 0 := by omega
  simp [weight,reflectedDual,dualWeight,dualRates,hi]

theorem dualWeight_eq_birth_inverse {R : Rates} (hR : PositiveRates R) (i : ℕ) :
    dualWeight R i = R.birth 0 * (R.birth i * weight R i)⁻¹ := by
  have hn : R.birth i * weight R i ≠ 0 :=
    (mul_pos (hR.birth_nat_pos i) (hR.weight_nat_pos i)).ne'
  apply (eq_mul_inv_iff_mul_eq₀ hn).2
  simpa only [mul_assoc] using dualWeight_birth_weight_nat hR i

/-- Exact inverse auxiliary edge conductance, with the original λ(0) factor. -/
theorem reflected_inverse_edge {R : Rates} (hR : PositiveRates R) (j : ℕ) :
    ((reflectedDual R).birth j * weight (reflectedDual R) j)⁻¹ =
      weight R (j + 1) / R.birth 0 := by
  rw [weight_reflectedDual]
  change (R.death ((j : ℤ) + 1) * dualWeight R j)⁻¹ = _
  have hbal : R.birth j * weight R j =
      R.death ((j : ℤ) + 1) * weight R (j + 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hR.weight_nat_detailed_balance j
  have he : (R.death ((j : ℤ) + 1) * dualWeight R j) * weight R (j + 1) = R.birth 0 := by
    calc
      _ = dualWeight R j * (R.birth j * weight R j) := by rw [hbal]; ring
      _ = _ := by simpa only [mul_assoc] using dualWeight_birth_weight_nat hR j
  have hn : R.death ((j : ℤ) + 1) * dualWeight R j ≠ 0 :=
    (mul_pos (hR.death_nat_succ_pos j) (hR.dualWeight_nat_pos j)).ne'
  have hb : R.birth 0 ≠ 0 := by simpa using (hR.birth_nat_pos 0).ne'
  apply (eq_div_iff hb).2
  rw [← he,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- The actual auxiliary Lyapunov increment expressed in original weights. -/
theorem reflected_increment {R : Rates} (hR : PositiveRates R) (j : ℕ) :
    increment (reflectedDual R) j = weight R (j + 1) *
      ∑ i ∈ Finset.range (j + 1), (R.birth i * weight R i)⁻¹ := by
  unfold increment massPrefix
  rw [reflected_inverse_edge hR]
  simp_rw [weight_reflectedDual,dualWeight_eq_birth_inverse hR]
  rw [← Finset.mul_sum]
  have hb : R.birth 0 ≠ 0 := by simpa using (hR.birth_nat_pos 0).ne'
  field_simp [hb]

/-- Literal first natural-boundary series, retaining ENNReal infinity. -/
def firstSeries (R : Rates) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
    ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal (weight R i)

/-- Literal second natural-boundary series from source (9). -/
def secondSeries (R : Rates) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal ((R.birth i * weight R i)⁻¹) *
    ∑' k : ℕ, if i < k then ENNReal.ofReal (weight R k) else 0

/-- Nonnegative triangular Tonelli identity, including infinite totals. -/
theorem triangular_tsum (A P : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, P (j + 1) * ∑ i ∈ Finset.range (j + 1), A i) =
      ∑' i : ℕ, A i * ∑' k : ℕ, if i < k then P k else 0 := by
  have hp (j : ℕ) : P (j + 1) * (∑ i ∈ Finset.range (j + 1), A i) =
      ∑' i : ℕ, if i ≤ j then A i * P (j + 1) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (j + 1)) (fun i hi => by
      simp only [Finset.mem_range] at hi
      exact ite_eq_right (by omega))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left (by have := Finset.mem_range.mp hi; omega)]
    exact mul_comm _ _
  have hshift (i : ℕ) :
      (∑' j : ℕ, if i ≤ j then P (j + 1) else 0) =
        ∑' k : ℕ, if i < k then P k else 0 := by
    symm
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.not_lt_zero,ite_false,zero_add,Nat.lt_succ_iff]
  simp_rw [hp]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  calc
    _ = ∑' j : ℕ, A i * (if i ≤ j then P (j + 1) else 0) := by
      apply tsum_congr
      intro j
      split_ifs <;> simp
    _ = A i * ∑' j : ℕ, if i ≤ j then P (j + 1) else 0 := ENNReal.tsum_mul_left
    _ = _ := congrArg (fun z => A i * z) (hshift i)

/-- Literal equality of the auxiliary first series and the original source
second series. No convergence or finite-total hypothesis is required. -/
theorem reflected_firstSeries_eq_second {R : Rates} (hR : PositiveRates R) :
    firstSeries (reflectedDual R) = secondSeries R := by
  have hj (j : ℕ) : ENNReal.ofReal (increment (reflectedDual R) j) =
      ENNReal.ofReal (weight R (j + 1)) *
        ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((R.birth i * weight R i)⁻¹) := by
    have hp : 0 ≤ weight R ((j : ℤ) + 1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using (hR.weight_nat_pos (j + 1)).le
    rw [reflected_increment hR,ENNReal.ofReal_mul hp,
      ENNReal.ofReal_sum_of_nonneg (fun i hi =>
        (inv_pos.mpr (mul_pos (hR.birth_nat_pos i) (hR.weight_nat_pos i))).le)]
  calc
    _ = ∑' j : ℕ, ENNReal.ofReal (increment (reflectedDual R) j) := by
      simp only [increment_ofReal (reflectedDual_positive hR),firstSeries]
    _ = ∑' j : ℕ, ENNReal.ofReal (weight R (j + 1)) *
        ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((R.birth i * weight R i)⁻¹) :=
      tsum_congr hj
    _ = _ := by
      simpa only [secondSeries,Nat.cast_add,Nat.cast_one] using
        triangular_tsum (fun i : ℕ => ENNReal.ofReal ((R.birth i * weight R i)⁻¹))
          (fun k : ℕ => ENNReal.ofReal (weight R k))

/-- The literal source condition (9) gives the auxiliary first-series
infinity, not any conservativity assertion about the killed source dual. -/
theorem reflected_firstSeries_eq_top {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) : firstSeries (reflectedDual R) = ∞ := by
  rw [reflected_firstSeries_eq_second hR]
  exact hN.2

/-- The actual auxiliary potential grows without bound from source (9).
Only the required first-series divergence is used for the auxiliary rates. -/
theorem reflected_potential_tendsto_atTop {R : Rates} (hR : PositiveRates R)
    (hN : NaturalHalfLine R) :
    Tendsto (potential (reflectedDual R)) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => (increment_pos (reflectedDual_positive hR) n).le)).mp
  intro hs
  apply hs.tsum_ofReal_ne_top
  simpa only [increment_ofReal (reflectedDual_positive hR),firstSeries] using
    reflected_firstSeries_eq_top hR hN

/-- Exact auxiliary reflected-generator value, including its reflecting
zero death rate. This theorem is not the killed source-dual generator. -/
theorem reflected_generator_potential {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    (reflectedDual R).birth n *
        (potential (reflectedDual R) (n + 1) - potential (reflectedDual R) n) +
      (reflectedDual R).death n *
        (potential (reflectedDual R) (n - 1) - potential (reflectedDual R) n) = 1 :=
  generator_potential (reflectedDual_positive hR) rfl n

#print axioms reflectedDual_positive
#print axioms weight_reflectedDual
#print axioms reflected_firstSeries_eq_second
#print axioms reflected_potential_tendsto_atTop
#print axioms reflected_generator_potential

end KM.ReflectedDualLyapunov
