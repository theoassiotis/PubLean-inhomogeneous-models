module
public import DetStructures.Statements
                                                                                        
                                                                           
                                                              
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.KM
theorem det_delta {N : ℕ} (x y : Row N) (hx : StrictMono x) (hy : StrictMono y) :
    Matrix.det (Matrix.of fun i j => if x i = y j then (1 : ℝ) else 0) =
      if x = y then 1 else 0 := by
  classical
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  have hzero (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
      (∏ i, if x (σ i) = y i then (1 : ℝ) else 0) = 0 := by
    by_contra hprod
    have heq : ∀ i, x (σ i) = y i := by
      intro i
      by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne]))
    have hm : StrictMono σ := by
      intro i j hij
      apply hx.lt_iff_lt.mp
      rw [heq, heq]
      exact hy hij
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases hxy : x = y
    · subst y
      simp
    · rw [ite_eq_right hxy]
      have hi : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hxy (funext h)
      obtain ⟨i, hi⟩ := hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp


end DetStructures.KM
