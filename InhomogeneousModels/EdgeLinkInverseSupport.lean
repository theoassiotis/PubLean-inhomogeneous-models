module

public import InhomogeneousModels.EdgeLinkInverseScalar
public import InhomogeneousModels.EdgeLinkInverseDefinitions

/-! Finite support of the inverse edge determinants in Proposition9.4.
These facts justify each countable Cauchy–Binet contraction and later signed
transfer sums without any assumption about the forward hats' edge-fibre meaning. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels
namespace EdgeLinkInverse

open DetStructures.KM.CountableCauchyBinet (box mem_box)

theorem inverseDet_zero_off_box {n : ℕ} (x k : Fin n → ℕ)
    (D : ℕ → ℕ → ℂ) (hD : ∀ p u v, u+p<v → kernelPower D p u v = 0)
    (v : W n) (hv : v ∉ box n ((∑ i, (x i+k i))+1)) :
    Matrix.det (fun i j : Fin n => kernelPower D (k i) (x i) (v.val j)) = 0 := by
  have hn : ¬∀ j, v.val j < (∑ i, (x i+k i))+1 := fun h => hv ((mem_box v).mpr h)
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  apply hD
  exact (Nat.lt_succ_of_le (Finset.single_le_sum
    (f := fun i => x i+k i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i))).trans_le hj

/-- Finite support of the literal right inverse determinant in its strict
intermediate top row. No forward-link identification is used. -/
theorem inverseRightHat_finiteSupport (a : Rates) {N : ℕ} (x : W (N+1)) :
    ∃ V : Finset (W (N+1)), ∀ v ∉ V, inverseRightHat a x v = 0 := by
  refine ⟨box (N+1) ((∑ i : Fin (N+1), (x.val i+(N-i.val)))+1),?_⟩
  intro v hv
  exact inverseDet_zero_off_box x.val (fun i => N-i.val) (psiRightInv a)
    (rightInvPower_zero_of_large a) v hv

/-- The weak left edge also has a finitely supported inverse determinant
on the strict intermediate top chamber, including starts at zero. -/
theorem inverseLeftHat_finiteSupport (a : Rates) {N : ℕ} (x : WeakW (N+1)) :
    ∃ V : Finset (W (N+1)), ∀ v ∉ V, inverseLeftHat a x v = 0 := by
  refine ⟨box (N+1) ((∑ i : Fin (N+1), (x.val i+i.val))+1),?_⟩
  intro v hv
  exact inverseDet_zero_off_box x.val (fun i => i.val) (psiLeftInv a)
    (leftInvPower_zero_of_large a) v hv

end EdgeLinkInverse
end InhomogeneousModels
