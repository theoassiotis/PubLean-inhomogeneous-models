module
public import DetStructures.EynardMehta.VirtualGenerating
public import DetStructures.EynardMehta.ExtendedKernel
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Actual finite level-by-site transfer matrices. Their determinant-one
facts are proved from strict movement to the next level. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

abbrev LevelSite (N M : ℕ) := Fin N × Fin M

/-- The actual next-level transfer, with source level numbered from zero. -/
def blockTransfer {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R) :
    Matrix (LevelSite N M) (LevelSite N M) R := fun i j =>
  if i.1.val + 1 = j.1.val then φ (i.1.val+1) i.2 j.2 else 0

/-- Inject the actual virtual row at its birth level. -/
def blockInjection {N M : ℕ} (v : ℕ → Fin M → R) : Matrix (Fin N) (LevelSite N M) R :=
  fun i j => if i = j.1 then v i.val j.2 else 0

/-- The target site multiplier at every actual level. -/
def blockMultiplier {N M : ℕ} (g : ℕ → Fin M → R) : LevelSite N M → R :=
  fun i => g (i.1.val+1) i.2

/-- The transfer resolvent and every diagonal target perturbation have determinant one. -/
theorem blockTransfer_det_one {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (d : LevelSite N M → R) :
    (1 - blockTransfer φ * Matrix.diagonal d).det = 1 := by
  have htri : Matrix.BlockTriangular (1 - blockTransfer φ * Matrix.diagonal d) Prod.fst := by
    intro i j hij
    have hn : i.1.val + 1 ≠ j.1.val := by omega
    have hne : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hij)
    simp [Matrix.sub_apply, blockTransfer, hn, Matrix.one_apply_ne hne]
  rw [htri.det_fintype]
  have hd (k : Fin N) : (1 - blockTransfer φ * Matrix.diagonal d).toSquareBlock Prod.fst k = 1 := by
    ext i j
    have hn : i.val.1.val + 1 ≠ j.val.1.val := by
      have hi := congrArg Fin.val i.property
      have hj := congrArg Fin.val j.property
      omega
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.sub_apply,
      blockTransfer, hn, Matrix.one_apply, Subtype.ext_iff]
  simp_rw [hd, Matrix.det_one]
  simp

theorem blockTransfer_unperturbed_det {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R) :
    (1 - (blockTransfer φ : Matrix (LevelSite N M) (LevelSite N M) R)).det = 1 := by
  simpa using blockTransfer_det_one (N := N) φ (fun _ => 1)

/-- Perturbing target sites is exactly multiplication by the actual diagonal. -/
theorem blockTransfer_perturb {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (g : ℕ → Fin M → R) :
    (blockTransfer (perturbTransition φ g) : Matrix (LevelSite N M) (LevelSite N M) R) =
      blockTransfer φ * (1 + Matrix.diagonal (blockMultiplier g)) := by
  ext i j
  rw [Matrix.mul_add, Matrix.mul_one]
  by_cases h : i.1.val + 1 = j.1.val
  · simp only [Matrix.add_apply, Matrix.mul_diagonal, blockTransfer, h, ↓reduceIte,
      perturbTransition, blockMultiplier]
    ring
  · simp [blockTransfer, h]

theorem blockInjection_perturb {N M : ℕ} (v g : ℕ → Fin M → R) :
    (blockInjection (perturbVirtual v g) : Matrix (Fin N) (LevelSite N M) R) =
      blockInjection v * (1 + Matrix.diagonal (blockMultiplier g)) := by
  ext i j
  rw [Matrix.mul_add, Matrix.mul_one]
  by_cases h : i = j.1
  · simp [blockInjection, perturbVirtual, blockMultiplier, h, mul_add]
  · simp [blockInjection, h]

end DetStructures.EynardMehta
