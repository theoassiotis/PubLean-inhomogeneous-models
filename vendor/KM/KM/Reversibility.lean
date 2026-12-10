module

public import KM.FiniteBoxComparison
public import KM.RateLemmas

/-! Reversibility of the actual killed-box kernels from detailed balance. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped Matrix.Norms.Operator
namespace KM.Reversibility

theorem matrix_exp_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (w : ι → ℝ)
    (h : ∀ i j, w i * Q i j = w j * Q j i) (t : ℝ) (i j : ι) :
    w i * NormedSpace.exp (t • Q) i j =
      w j * NormedSpace.exp (t • Q) j i := by
  have hs : SemiconjBy (Matrix.diagonal w) (t • Q) (t • Q.transpose) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    calc
      w a * (t * Q a b) = t * (w a * Q a b) := by ring
      _ = t * (w b * Q b a) := congrArg (fun r : ℝ => t * r) (h a b)
      _ = t * Q b a * w b := by ring
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) hs.exp_right.eq
  have htrans : NormedSpace.exp (t • Q.transpose) i j =
      NormedSpace.exp (t • Q) j i := by
    rw [← Matrix.transpose_smul]
    exact congrArg (fun A : Matrix ι ι ℝ => A i j) (Matrix.exp_transpose (t • Q))
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, htrans] at he
  simpa only [mul_comm] using he

def rateWeight (R : Rates) (dual : Bool) (x : ℤ) : ℝ :=
  if dual then dualWeight R x else weight R x

theorem rateWeight_pos (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (x : ℤ) (hx : InLattice R.lattice x) : 0 < rateWeight R dual x := by
  cases dual
  · exact hR.weight_pos hx
  · exact hR.dualWeight_pos hx

theorem edge_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (x : ℤ) (hx : InLattice R.lattice x) :
    rateWeight R dual x * (activeRates R dual).birth x =
      rateWeight R dual (x + 1) * (activeRates R dual).death (x + 1) := by
  cases dual
  · exact hR.weight_detailed_balance hx
  · exact hR.dualWeight_detailed_balance hx

theorem generator_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (x y : ℤ) :
    rateWeight R dual x * KM.generator R dual x y =
      rateWeight R dual y * KM.generator R dual y x := by
  by_cases hx : InLattice R.lattice x
  · by_cases hy : InLattice R.lattice y
    · by_cases he : y = x
      · subst y
        rfl
      · by_cases hup : y = x + 1
        · subst y
          have hne : x ≠ x + 1 := by omega
          have hnup : x ≠ x + 1 + 1 := by omega
          simpa [KM.generator, hx, hy, he, hne, hnup] using edge_balance R hR dual x hx
        · by_cases hdown : y = x - 1
          · subst y
            have hne : x ≠ x - 1 := by omega
            have hnup : x - 1 ≠ x + 1 := by omega
            simpa [KM.generator, hx, hy, he, hne, hnup] using
              (edge_balance R hR dual (x - 1) hy).symm
          · have hne : x ≠ y := Ne.symm he
            have hrevup : x ≠ y + 1 := by omega
            have hrevdown : x ≠ y - 1 := by omega
            simp [KM.generator, hx, hy, he, hup, hdown, hne, hrevup, hrevdown]
    · simp [KM.generator, hx, hy]
  · simp [KM.generator, hx]

theorem box_exp_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (B : ℕ) (t : ℝ) (i j : Fin (2 * B + 1)) :
    rateWeight R dual (boxSite B i) * NormedSpace.exp (t • boxGenerator R dual B) i j =
      rateWeight R dual (boxSite B j) * NormedSpace.exp (t • boxGenerator R dual B) j i :=
  matrix_exp_weighted (boxGenerator R dual B) (fun k => rateWeight R dual (boxSite B k))
    (fun i j => generator_balance R hR dual (boxSite B i) (boxSite B j)) t i j

theorem finiteTransition_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (B : ℕ) (t : ℝ) (x y : ℤ) :
    rateWeight R dual x * finiteTransition R dual B t x y =
      rateWeight R dual y * finiteTransition R dual B t y x := by
  simp only [finiteTransition, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => rateWeight R dual y *
    (if boxSite B i = y ∧ boxSite B j = x then
      NormedSpace.exp (t • boxGenerator R dual B) i j else 0))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : boxSite B i = x
  · by_cases hy : boxSite B j = y
    · subst x
      subst y
      simpa only [and_self, ite_true] using box_exp_balance R hR dual B t i j
    · simp [hx, hy]
  · simp [hx]

/-- Reversibility survives the literal minimal-kernel supremum. No finiteness
of the mass and no bounded-rate assumption is required for this ENNReal identity. -/
theorem transitionMass_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (t : ℝ) (x y : Site R.lattice) :
    ENNReal.ofReal (rateWeight R dual x.val) * transitionMass R dual t x y =
      ENNReal.ofReal (rateWeight R dual y.val) * transitionMass R dual t y x := by
  simp only [transitionMass, ENNReal.mul_iSup]
  apply iSup_congr
  intro B
  rw [← ENNReal.ofReal_mul (rateWeight_pos R hR dual x.val x.property).le,
    ← ENNReal.ofReal_mul (rateWeight_pos R hR dual y.val y.property).le,
    finiteTransition_balance R hR dual B t x.val y.val]

end KM.Reversibility
