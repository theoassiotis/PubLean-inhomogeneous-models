module
public import DetStructures.EynardMehta.BlockHistory

/-! The Fredholm determinant of the actual finite increasing-count
virtual-row chain, proved through its concrete block-transfer embedding. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

/-- Actual finite extended kernel attached to the full virtual-row chain. -/
def virtualKernel {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) :
    Matrix (LevelSite N M) (LevelSite N M) R :=
  extendedKernel (blockTransfer (N := N) φ) (blockInjection (N := N) v) (blockTerminal Ψ)

/-- The exact finite virtual-row partition has the proved extended Fredholm
generating determinant, with no correlation identity among the hypotheses. -/
theorem virtual_chain_fredholm {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v g : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R)
    (hG : IsUnit (virtualBasis φ v N * Ψ).det) :
    (virtualBasis (perturbTransition φ g) (perturbVirtual v g) N * Ψ).det =
      (virtualBasis φ v N * Ψ).det *
        (1 + Matrix.diagonal (blockMultiplier (N := N) g) * virtualKernel φ v Ψ).det := by
  have hB : (1 - (blockTransfer (N := N) φ : Matrix (LevelSite N M) (LevelSite N M) R) *
      (1 + Matrix.diagonal (blockMultiplier (N := N) g))).det = 1 := by
    rw [← blockTransfer_perturb]
    exact blockTransfer_unperturbed_det (perturbTransition φ g)
  have hunit : IsUnit (extendedGram (blockTransfer (N := N) φ) (blockInjection (N := N) v) (blockTerminal Ψ)).det := by
    rw [extendedGram_eq_virtualBasis]
    exact hG
  have h := extended_generating_determinant (blockTransfer (N := N) φ)
    (Matrix.diagonal (blockMultiplier (N := N) g)) (blockInjection (N := N) v) (blockTerminal Ψ)
    (blockTransfer_unperturbed_det φ) hB hunit
  have he : blockInjection (N := N) v * (1 + Matrix.diagonal (blockMultiplier (N := N) g)) *
      (1 - blockTransfer (N := N) φ * (1 + Matrix.diagonal (blockMultiplier (N := N) g)))⁻¹ * blockTerminal Ψ =
      extendedGram (blockTransfer (N := N) (perturbTransition φ g))
        (blockInjection (N := N) (perturbVirtual v g)) (blockTerminal Ψ) := by
    unfold extendedGram
    rw [blockTransfer_perturb, blockInjection_perturb]
  rw [he, extendedGram_eq_virtualBasis, extendedGram_eq_virtualBasis] at h
  exact h

/-- The expectation generating function of the actual normalized positive
finite virtual-row ensemble is its full extended Fredholm determinant. -/
theorem virtualEnsemble_fredholm {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v g : ℕ → Fin M → ℝ) (Ψ : Matrix (Fin M) (Fin N) ℝ)
    (hZ : (virtualBasis φ v N * Ψ).det ≠ 0) :
    (∑ q : VirtualChain M N, virtualEnsemble φ v N Ψ q * chainObservable g N q) =
      (1 + Matrix.diagonal (blockMultiplier (N := N) g) * virtualKernel φ v Ψ).det := by
  rw [virtualEnsemble_generating, virtual_chain_fredholm φ v g Ψ (isUnit_iff_ne_zero.mpr hZ)]
  exact mul_div_cancel_left₀ _ hZ

end DetStructures.EynardMehta
