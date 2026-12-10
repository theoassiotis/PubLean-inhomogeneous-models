module

public import DetStructures.KarlinMcGregor.FiniteSemigroup
public import Mathlib.Analysis.Calculus.Deriv.Prod

                                                                                    
                                                 
                                                                          
                                                       
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace DetStructures.Path.ProductSemigroup

noncomputable def product {B : ℕ} (N : ℕ) (A : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin N → Fin B) (Fin N → Fin B) ℝ := fun x y => ∏ i, A (x i) (y i)

theorem product_mul {B : ℕ} (N : ℕ) (A D : Matrix (Fin B) (Fin B) ℝ) :
    product N (A * D) = product N A * product N D := by
  ext x y
  simp only [product, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

@[simp] theorem product_one (N B : ℕ) :
    product N (1 : Matrix (Fin B) (Fin B) ℝ) = 1 := by
  ext x y
  simp only [product, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · have hi : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

noncomputable def generator {B : ℕ} (N : ℕ) (Q : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin N → Fin B) (Fin N → Fin B) ℝ := fun x y =>
  ∑ i, (∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 : ℝ) else 0)) * Q (x i) (y i)

open scoped Matrix.Norms.Operator in
theorem product_exp (N B : ℕ) (Q : Matrix (Fin B) (Fin B) ℝ) (t : ℝ) :
    product N (NormedSpace.exp (t • Q)) = NormedSpace.exp (t • generator N Q) := by
  let F : ℝ → Matrix (Fin N → Fin B) (Fin N → Fin B) ℝ :=
    fun t => product N (NormedSpace.exp (t • Q))
  apply KM.FiniteSemigroup.eq_exp F (generator N Q) ?_ ?_ ?_ t
  · simp [F]
  · intro t u
    have hc := ((Commute.refl Q).smul_left t).smul_right u
    simp only [F, add_smul, NormedSpace.exp_add_of_commute hc, product_mul]
  · apply hasDerivAt_pi.mpr
    intro x
    apply hasDerivAt_pi.mpr
    intro y
    have hQ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Q)) Q 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const Q (0 : ℝ)
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ (x i)) (y i))
    convert! h using 1
    simp only [generator, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, smul_eq_mul]

end DetStructures.Path.ProductSemigroup
