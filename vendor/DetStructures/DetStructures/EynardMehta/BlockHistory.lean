module
public import DetStructures.EynardMehta.BlockTransfer

/-! The actual propagated virtual-row history solves the finite transfer
linear system. This identifies the chain partition with its resolvent Gram. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

/-- Transport a basis entry across an equality of its finite row dimensions. -/
theorem virtualBasis_row_congr {M a b : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (h : a = b) (i : Fin a) (j : Fin b)
    (hij : i.val = j.val) (z : Fin M) : virtualBasis φ v a i z = virtualBasis φ v b j z := by
  subst b
  have he : i = j := Fin.ext hij
  rw [he]

/-- All propagated virtual rows, zero before their birth level. -/
def blockHistory {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) : Matrix (Fin N) (LevelSite N M) R := fun i j =>
  if h : i.val ≤ j.1.val then virtualBasis φ v (j.1.val+1) ⟨i.val, by omega⟩ j.2 else 0

/-- Terminal functions are supported at the actual last level. -/
def blockTerminal {N M : ℕ} (Ψ : Matrix (Fin M) (Fin N) R) : Matrix (LevelSite N M) (Fin N) R :=
  fun i j => if i.1.val+1 = N then Ψ i.2 j else 0

theorem blockHistory_mul_transfer {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (i : Fin N) (j : LevelSite N M) :
    ((blockHistory φ v : Matrix (Fin N) (LevelSite N M) R) *
      (blockTransfer φ : Matrix (LevelSite N M) (LevelSite N M) R)) i j =
      if h : i.val < j.1.val then
        (virtualBasis φ v j.1.val * φ j.1.val) ⟨i.val,h⟩ j.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j.1.val = 0
  · rw [dite_eq_right (by omega)]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro z _
    have hn : k.val+1 ≠ j.1.val := by omega
    simp [blockTransfer, hn]
  · let k : Fin N := ⟨j.1.val-1, by have := j.1.isLt; omega⟩
    have hk : k.val+1 = j.1.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp only [blockTransfer, hk, ↓reduceIte]
      by_cases hi : i.val < j.1.val
      · have hik : i.val ≤ k.val := by omega
        simp only [blockHistory, hik, ↓reduceDIte, hi, ↓reduceDIte]
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro z _
        congr 1
        exact virtualBasis_row_congr φ v hk _ _ rfl z
      · have hik : ¬ i.val ≤ k.val := by omega
        simp [blockHistory, hik, hi]
    · intro l _ hl
      have hn : l.val+1 ≠ j.1.val := by
        intro hn
        apply hl
        apply Fin.ext
        omega
      simp [blockTransfer, hn]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim

/-- The actual virtual history satisfies the finite transfer equation. -/
theorem blockHistory_equation {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) :
    blockHistory φ v * (1-blockTransfer φ) = (blockInjection v : Matrix (Fin N) (LevelSite N M) R) := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply, blockHistory_mul_transfer]
  rcases lt_trichotomy i.val j.1.val with hi | hi | hi
  · have hle : i.val ≤ j.1.val := hi.le
    have hne : i ≠ j.1 := by intro h; exact hi.ne (congrArg Fin.val h)
    have he : (⟨i.val, by omega⟩ : Fin (j.1.val+1)) = (⟨i.val, hi⟩ : Fin j.1.val).castSucc := by
      apply Fin.ext; rfl
    simp only [blockHistory, hle, ↓reduceDIte, hi, he, virtualBasis,
      Fin.lastCases_castSucc, blockInjection, hne, ↓reduceIte, sub_self]
  · have heq : i = j.1 := Fin.ext hi
    subst i
    have he : (⟨j.1.val, by omega⟩ : Fin (j.1.val+1)) = Fin.last j.1.val := by
      apply Fin.ext; rfl
    simp [blockHistory, he, virtualBasis, blockInjection]
  · have hle : ¬ i.val ≤ j.1.val := by omega
    have hlt : ¬ i.val < j.1.val := by omega
    have hne : i ≠ j.1 := by intro h; exact hi.ne (congrArg Fin.val h).symm
    simp [blockHistory, hle, hlt, blockInjection, hne]

/-- The propagated history is exactly the actual inverse-resolvent product. -/
theorem blockHistory_eq_resolvent {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) :
    blockHistory φ v = (blockInjection v : Matrix (Fin N) (LevelSite N M) R) * (1-blockTransfer φ)⁻¹ := by
  have hunit : IsUnit (1-(blockTransfer φ : Matrix (LevelSite N M) (LevelSite N M) R)).det :=
    blockTransfer_unperturbed_det φ ▸ isUnit_one
  have h := congrArg (fun A => A * (1-blockTransfer φ)⁻¹) (blockHistory_equation (N := N) φ v)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one] at h
  exact h

/-- The terminal pairing is exactly the propagated virtual basis pairing. -/
theorem blockHistory_terminal {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) :
    blockHistory φ v * blockTerminal Ψ = virtualBasis φ v N * Ψ := by
  by_cases hN : N = 0
  · subst N
    ext i j
    exact Fin.elim0 i
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    let k : Fin N := ⟨N-1, by omega⟩
    have hk : k.val+1 = N := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · have hik : i.val ≤ k.val := by have := i.isLt; omega
      simp only [blockTerminal, hk, ↓reduceIte, blockHistory, hik, ↓reduceDIte]
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      congr 1
      exact virtualBasis_row_congr φ v hk _ _ rfl z
    · intro l _ hl
      have hn : l.val+1 ≠ N := by
        intro hn
        apply hl
        apply Fin.ext
        dsimp [k]
        omega
      simp [blockTerminal, hn]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim

/-- The source-shaped virtual-basis partition and the resolvent Gram agree. -/
theorem extendedGram_eq_virtualBasis {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (Ψ : Matrix (Fin M) (Fin N) R) :
    extendedGram (blockTransfer φ) (blockInjection v) (blockTerminal Ψ) = virtualBasis φ v N * Ψ := by
  unfold extendedGram
  rw [← blockHistory_eq_resolvent, blockHistory_terminal]

end DetStructures.EynardMehta
