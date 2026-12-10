module
public import DetStructures.EynardMehta.BlockTransfer

/-! Coordinate formula for the actual finite next-level resolvent with a
constant spatial transfer. No resolvent-entry identity is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble
open EynardMehta
variable {𝕜 : Type*} [Field 𝕜]

def resolventCandidate {N B : ℕ} (F : Matrix (Fin B) (Fin B) 𝕜) :
    Matrix (LevelSite N B) (LevelSite N B) 𝕜 := fun p q =>
  if p.1.val ≤ q.1.val then (F ^ (q.1.val - p.1.val)) p.2 q.2 else 0

theorem resolventCandidate_mul_transfer {N B : ℕ}
    (F : Matrix (Fin B) (Fin B) 𝕜) (p q : LevelSite N B) :
    ((resolventCandidate F : Matrix (LevelSite N B) (LevelSite N B) 𝕜) *
      (blockTransfer (fun _ => F) : Matrix (LevelSite N B) (LevelSite N B) 𝕜)) p q =
      if p.1.val < q.1.val then (F ^ (q.1.val - p.1.val)) p.2 q.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hq : q.1.val = 0
  · have hlt : ¬ p.1.val < q.1.val := by omega
    rw [ite_eq_right hlt]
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
        rw [he, pow_succ, Matrix.mul_apply]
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

theorem resolventCandidate_equation {N B : ℕ} (F : Matrix (Fin B) (Fin B) 𝕜) :
    (resolventCandidate F : Matrix (LevelSite N B) (LevelSite N B) 𝕜) *
      (1 - blockTransfer (fun _ => F)) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext p q
  rw [Matrix.sub_apply, resolventCandidate_mul_transfer]
  rcases p with ⟨p, x⟩
  rcases q with ⟨q, y⟩
  by_cases hlt : p.val < q.val
  · have hle : p.val ≤ q.val := hlt.le
    have hpq : p ≠ q := by intro h; subst q; exact (lt_irrefl _ hlt)
    simp [resolventCandidate, hle, hlt, hpq]
  · by_cases he : p.val = q.val
    · have hpq : p = q := Fin.ext he
      subst q
      simp [resolventCandidate, Matrix.one_apply]
    · have hle : ¬ p.val ≤ q.val := by omega
      have hpq : p ≠ q := fun h => he (congrArg Fin.val h)
      simp [resolventCandidate, hle, hlt, hpq]

theorem constant_resolvent_apply {N B : ℕ} (F : Matrix (Fin B) (Fin B) 𝕜)
    (p q : LevelSite N B) :
    ((1 - blockTransfer (fun _ => F))⁻¹ : Matrix (LevelSite N B) (LevelSite N B) 𝕜) p q =
      if p.1.val ≤ q.1.val then (F ^ (q.1.val - p.1.val)) p.2 q.2 else 0 := by
  have he := Matrix.inv_eq_left_inv (resolventCandidate_equation (N := N) F)
  exact congrFun (congrFun he p) q

end DetStructures.CountableEnsemble
