module

public import DetStructures.EynardMehta.VirtualFredholm

/-! Exact algebraic expansion of the actual finite virtual-row kernel.
The determinant identities are supplied by
`DetStructures.EynardMehta.VirtualFredholm`.
The checked `blockTransfer_unperturbed_det` supplies resolvent invertibility;
`blockHistory_eq_resolvent` and `extendedGram_eq_virtualBasis` identify its
actual history and Gram matrices. No Gram invertibility hypothesis is needed:
its inverse remains the existing total matrix inverse. Zero ranks and empty
site sets are retained. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.VirtualKernelExpansion
open DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

/-- The actual block resolvent times the transfer equals resolvent minus identity. -/
theorem resolvent_mul_transfer {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R) :
    (1 - blockTransfer (N := N) φ)⁻¹ * blockTransfer φ =
      (1 - blockTransfer (N := N) φ)⁻¹ - 1 := by
  have hu : IsUnit (1 - (blockTransfer (N := N) φ :
      Matrix (LevelSite N M) (LevelSite N M) R)).det :=
    blockTransfer_unperturbed_det φ ▸ isUnit_one
  have h := Matrix.nonsing_inv_mul (1 - (blockTransfer (N := N) φ :
    Matrix (LevelSite N M) (LevelSite N M) R)) hu
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  calc
    _ = (1 - blockTransfer (N := N) φ)⁻¹ -
        ((1 - blockTransfer (N := N) φ)⁻¹ - (1 - blockTransfer (N := N) φ)⁻¹ * blockTransfer φ) := by abel
    _ = _ := by rw [h]

/-- Actual finite virtual kernel as negative propagation plus the fully
expanded positive resolvent--Gram--history product. -/
theorem virtualKernel_eq {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) :
    virtualKernel φ v Ψ =
      1 - (1 - blockTransfer (N := N) φ)⁻¹ +
        ((1 - blockTransfer (N := N) φ)⁻¹ * blockTerminal Ψ) *
          (virtualBasis φ v N * Ψ)⁻¹ * blockHistory φ v := by
  rw [virtualKernel, extendedKernel, extendedGram_eq_virtualBasis,
    Matrix.mul_add, Matrix.mul_neg]
  have hp :
      (1 - blockTransfer (N := N) φ)⁻¹ *
          (blockTerminal Ψ * (virtualBasis φ v N * Ψ)⁻¹ * blockInjection v *
            (1 - blockTransfer (N := N) φ)⁻¹) =
        ((1 - blockTransfer (N := N) φ)⁻¹ * blockTerminal Ψ) *
          (virtualBasis φ v N * Ψ)⁻¹ *
          (blockInjection v * (1 - blockTransfer (N := N) φ)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [hp, ← blockHistory_eq_resolvent, resolvent_mul_transfer]
  abel

/-- Exact entry expansion, with the actual finite Gram inverse and history. -/
theorem virtualKernel_apply {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) (p q : LevelSite N M) :
    virtualKernel φ v Ψ p q =
      (if p = q then 1 else 0) - (1 - blockTransfer (N := N) φ)⁻¹ p q +
        ∑ i : Fin N, ∑ j : Fin N,
          ((1 - blockTransfer (N := N) φ)⁻¹ * blockTerminal Ψ) p i *
            (virtualBasis φ v N * Ψ)⁻¹ i j * blockHistory φ v j q := by
  rw [virtualKernel_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The history term is the actual virtual basis at the observation level,
and vanishes for virtual injections born strictly after that level. -/
theorem virtualKernel_apply_basis {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) (p q : LevelSite N M) :
    virtualKernel φ v Ψ p q =
      (if p = q then 1 else 0) - (1 - blockTransfer (N := N) φ)⁻¹ p q +
        ∑ i : Fin N, ∑ j : Fin N,
          ((1 - blockTransfer (N := N) φ)⁻¹ * blockTerminal Ψ) p i *
            (virtualBasis φ v N * Ψ)⁻¹ i j *
              (if h : j.val ≤ q.1.val then
                virtualBasis φ v (q.1.val+1) ⟨j.val, by omega⟩ q.2 else 0) := by
  exact virtualKernel_apply φ v Ψ p q

#print axioms resolvent_mul_transfer
#print axioms virtualKernel_eq
#print axioms virtualKernel_apply
#print axioms virtualKernel_apply_basis
end KM.VirtualKernelExpansion
