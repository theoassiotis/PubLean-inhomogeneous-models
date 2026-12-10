module
public import DetStructures.EynardMehta.VirtualCorrelations

/-! Distinct test-point formulation of the finite virtual-row DPP, matching
the source's correlation convention. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

/-- A principal minor on the image set is exactly the determinant in any
injective enumeration of its distinct test points. -/
theorem principalMinor_testPoints {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ)
    {k : ℕ} (z : Fin k → ι) (hinj : Function.Injective z) :
    principalMinor K (Finset.univ.image z) = Matrix.det (fun i j => K (z i) (z j)) := by
  let s := Finset.univ.image z
  let e : Fin k ≃ s := Equiv.ofBijective
    (fun i => (⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : s)) (by
      constructor
      · intro i j h
        exact hinj (congrArg Subtype.val h)
      · intro x
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
        exact ⟨i, Subtype.ext hi⟩)
  have h := Matrix.det_submatrix_equiv_self e (K.submatrix (Subtype.val : s → ι) Subtype.val)
  exact h.symm

/-- The actual normalized finite virtual-row ensemble has the source-style
correlation determinant for every injective list of distinct test points. -/
theorem virtualEnsemble_testPoints {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → Fin M → ℝ) (Ψ : Matrix (Fin M) (Fin N) ℝ)
    (hZ : (virtualBasis φ v N * Ψ).det ≠ 0) {k : ℕ}
    (z : Fin k → LevelSite N M) (hinj : Function.Injective z) :
    (∑' q : VirtualChain M N,
      if ∀ i, z i ∈ chainOccupied N q then virtualEnsemble φ v N Ψ q else 0) =
      Matrix.det (fun i j => virtualKernel φ v Ψ (z i) (z j)) := by
  rw [← principalMinor_testPoints _ z hinj, tsum_fintype]
  have h := virtualEnsemble_correlations φ v Ψ hZ (Finset.univ.image z)
  unfold inclusionMass at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro q _
  have he : Finset.univ.image z ⊆ chainOccupied N q ↔ ∀ i, z i ∈ chainOccupied N q := by
    constructor
    · intro hs i
      exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro hs a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hs i
  by_cases hh : ∀ i, z i ∈ chainOccupied N q
  · simp [hh, he.mpr hh]
  · have hn : ¬ Finset.univ.image z ⊆ chainOccupied N q := fun h => hh (he.mp h)
    simp [hh, hn]

end DetStructures.EynardMehta
