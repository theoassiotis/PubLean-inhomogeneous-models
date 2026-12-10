module

public import KM.FiniteTransferPropagation

                                                                        
                                                                           
                                                                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.FiniteTransferPropagation
open DetStructures.EynardMehta

section GenericResolvent
variable {𝕜 : Type*} [CommRing 𝕜]

/-- The literal upper-level propagation candidate; φ(l+1) leaves level l. -/
def resolventCandidate {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) 𝕜) :
    Matrix (LevelSite N M) (LevelSite N M) 𝕜 := fun p q =>
  if p.1.val ≤ q.1.val then
    matrixProduct (fun l => φ (l + 1)) p.1.val (q.1.val - p.1.val) p.2 q.2 else 0

theorem resolventCandidate_mul_transfer {N M : ℕ}
    (φ : ℕ → Matrix (Fin M) (Fin M) 𝕜) (p q : LevelSite N M) :
    ((resolventCandidate φ : Matrix (LevelSite N M) (LevelSite N M) 𝕜) *
      (blockTransfer φ : Matrix (LevelSite N M) (LevelSite N M) 𝕜)) p q =
      if p.1.val < q.1.val then
        matrixProduct (fun l => φ (l + 1)) p.1.val (q.1.val - p.1.val) p.2 q.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hq : q.1.val = 0
  · rw [ite_eq_right (show ¬ p.1.val < q.1.val by omega)]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro z _
    have hn : k.val + 1 ≠ q.1.val := by omega
    simp [blockTransfer, hn]
  · let k : Fin N := ⟨q.1.val - 1, by have := q.1.isLt; omega⟩
    have hk : k.val + 1 = q.1.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp only [blockTransfer, hk, ite_true]
      by_cases hp : p.1.val < q.1.val
      · have hpk : p.1.val ≤ k.val := by omega
        simp only [resolventCandidate, hpk, ite_true, hp]
        have he : q.1.val - p.1.val = (k.val - p.1.val) + 1 := by omega
        rw [he, matrixProduct_succ_right]
        have hl : p.1.val + (k.val - p.1.val) + 1 = q.1.val := by omega
        simp only [hl, Matrix.mul_apply]
      · have hpk : ¬ p.1.val ≤ k.val := by omega
        simp [resolventCandidate, hpk, hp]
    · intro l _ hl
      have hn : l.val + 1 ≠ q.1.val := by
        intro hn
        apply hl
        apply Fin.ext
        omega
      simp [blockTransfer, hn]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim

/-- The candidate solves the actual finite linear system. -/
theorem resolventCandidate_equation {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) 𝕜) :
    (resolventCandidate φ : Matrix (LevelSite N M) (LevelSite N M) 𝕜) *
      (1 - blockTransfer φ) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext p q
  rw [Matrix.sub_apply, resolventCandidate_mul_transfer]
  rcases p with ⟨p, x⟩
  rcases q with ⟨q, y⟩
  by_cases hlt : p.val < q.val
  · have hpq : p ≠ q := by intro h; subst q; exact (lt_irrefl _ hlt)
    simp [resolventCandidate, hlt.le, hlt, hpq]
  · by_cases he : p.val = q.val
    · have hpq : p = q := Fin.ext he
      subst q
      simp [resolventCandidate, matrixProduct, Matrix.one_apply]
    · have hle : ¬ p.val ≤ q.val := by omega
      have hpq : p ≠ q := fun h => he (congrArg Fin.val h)
      simp [resolventCandidate, hle, hlt, hpq]

/-- Actual inverse entries for arbitrary finite, level-dependent transfers. -/
theorem resolvent_apply {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) 𝕜)
    (p q : LevelSite N M) :
    ((1 - blockTransfer φ)⁻¹ : Matrix (LevelSite N M) (LevelSite N M) 𝕜) p q =
      if p.1.val ≤ q.1.val then
        matrixProduct (fun l => φ (l + 1)) p.1.val (q.1.val - p.1.val) p.2 q.2 else 0 := by
  have he := Matrix.inv_eq_left_inv (resolventCandidate_equation (N := N) φ)
  exact congrFun (congrFun he p) q

end GenericResolvent


end KM.FiniteTransferPropagation
