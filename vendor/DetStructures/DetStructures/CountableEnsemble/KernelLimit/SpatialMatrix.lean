module
public import DetStructures.CountableEnsemble.KernelLimit.Resolvent
public import DetStructures.Convolutions.Core
public import DetStructures.EynardMehta.BlockHistory

/-! Finite transfer powers are the actual spatial convolutions, and the
terminal resolvent product is their finite propagation sum. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble
open EynardMehta

def spatialMatrix (E : Environment) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun y x => CV.phi E y.val x.val

theorem spatialMatrix_pow (E : Environment) (B k : ℕ) (y x : Fin B) :
    (spatialMatrix E B ^ k) y x = CV.spatialConvolution E k y.val x.val := by
  induction k generalizing x with
  | zero => simp [CV.spatialConvolution, delta, Matrix.one_apply, Fin.val_injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hz (z : ℕ) (hn : z ∉ Set.range (@Fin.val B)) :
        CV.spatialConvolution E k y.val z * CV.phi E z x.val = 0 := by
      have hB : B ≤ z := by
        by_contra h
        exact hn ⟨⟨z, by omega⟩, rfl⟩
      have hx : ¬ z < x.val := by have := x.isLt; omega
      simp [CV.phi, hx]
    have hs := ((@Fin.val_injective B).hasSum_iff hz).mpr
      (CV.spatialConvolution_hasSum E k y.val x.val)
    have he := hs.tsum_eq
    rw [tsum_fintype] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih z]
    rfl

theorem spatial_resolvent_apply (E : Environment) (N B : ℕ) (p q : LevelSite N B) :
    ((1 - blockTransfer (fun _ => spatialMatrix E B))⁻¹ :
        Matrix (LevelSite N B) (LevelSite N B) ℝ) p q =
      if p.1.val ≤ q.1.val then CV.spatialConvolution E (q.1.val - p.1.val) p.2.val q.2.val else 0 := by
  rw [constant_resolvent_apply]
  split_ifs <;> first | exact spatialMatrix_pow E B _ _ _ | rfl

theorem spatial_resolvent_terminal (E : Environment) (N B : ℕ)
    (Ψ : Matrix (Fin B) (Fin (N + 1)) ℝ) (p : LevelSite (N + 1) B) (j : Fin (N + 1)) :
    (((1 - blockTransfer (fun _ => spatialMatrix E B))⁻¹ :
        Matrix (LevelSite (N + 1) B) (LevelSite (N + 1) B) ℝ) * blockTerminal Ψ) p j =
      ∑ x : Fin B, CV.spatialConvolution E (N - p.1.val) p.2.val x.val * Ψ x j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last N)]
  · apply Finset.sum_congr rfl
    intro x _
    rw [spatial_resolvent_apply]
    have hp : p.1.val ≤ N := Nat.le_of_lt_succ p.1.isLt
    simp [Fin.val_last, hp, blockTerminal]
  · intro l _ hl
    have hn : l.val ≠ N := by
      intro hn
      apply hl
      exact Fin.ext (by simpa only [Fin.val_last] using hn)
    simp [blockTerminal, hn]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end DetStructures.CountableEnsemble
