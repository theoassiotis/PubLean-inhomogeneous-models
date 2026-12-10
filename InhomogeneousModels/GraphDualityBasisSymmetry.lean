module

public import InhomogeneousModels.GraphDualityBasisMass
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Coefficient symmetry of the probability distribution in (120). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace GraphDuality

/-- The shifted polynomial is symmetric as a polynomial, including its
coefficients before evaluation at a torus point. -/
theorem shiftedPolynomial_rename (a : Rates) {n : ℕ} (x : W n) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (shiftedPolynomial a x) = shiftedPolynomial a x := by
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [MvPolynomial.map_rename]
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_rename, ← MvPolynomial.eval₂_eq_eval_map,
    ← MvPolynomial.eval₂_eq_eval_map, shiftedPolynomial_eval₂, shiftedPolynomial_eval₂]
  exact basis_permute a x (fun i => 1 - z i) σ

/-- The probability in (120) is unchanged by permuting its exponents. -/
theorem basisMass_permute (a : Rates) {n : ℕ} (x : W n) (q : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    basisMass a x (q ∘ σ) = basisMass a x q := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm q
  have he : Finsupp.equivFunOnFinite.symm (q ∘ σ) = d.mapDomain σ.symm := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  unfold basisMass
  rw [he]
  have h := MvPolynomial.coeff_rename_mapDomain σ.symm σ.symm.injective (shiftedPolynomial a x) d
  rwa [shiftedPolynomial_rename] at h

@[simp] theorem basisPMF_permute (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n)
    (q : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    basisPMF a ha x (q ∘ σ) = basisPMF a ha x q := by
  rw [basisPMF_apply, basisPMF_apply, basisMass_permute]

end GraphDuality
end InhomogeneousModels
