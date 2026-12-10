module
public import DetStructures.Multilevel.Proposition222
public import DetStructures.DeterminantalDensity
public import DetStructures.PackedLaw

/-! The actual packed push-block law is the source's determinant-product
ensemble. This bridge uses the proved Gibbs evolution, without assuming
any determinantal correlation conclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- A chamber point mass has exactly its zero-extended raw-row delta density. -/
theorem rowDensity_pure {n : ℕ} (x : W n) : rowDensity (PMF.pure x) = delta x.val := by
  funext y
  by_cases hy : StrictMono y
  · by_cases hxy : x.val = y
    · have hs : (⟨y,hy⟩ : W n) = x := Subtype.ext hxy.symm
      simp [rowDensity, hy, PMF.pure_apply, hs, delta, hxy]
    · have hs : (⟨y,hy⟩ : W n) ≠ x := fun h => hxy (congrArg Subtype.val h).symm
      simp [rowDensity, hy, PMF.pure_apply, hs, delta, hxy]
  · have hxy : x.val ≠ y := fun h => hy (h ▸ x.property)
    simp [rowDensity, hy, delta, hxy]

/-- The actual evolved point mass on the packed chamber is the one-row
Doob transition density appearing in the source Gibbs ensemble. -/
theorem evolveTop_pure {n : ℕ} (E : Environment) (x : W n) (t : ℝ) (y : Row n) :
    evolveTop E (PMF.pure x) t y = doobKM E n t x.val y := by
  unfold evolveTop
  rw [tsum_eq_single x]
  · simp [PMF.pure_apply]
  · intro z hz
    simp [PMF.pure_apply, hz]

/-- Actual finite push-block dynamics started from the packed array is the
proved evolved packed Gibbs law, at every nonnegative time. -/
theorem pushBlock_packed_eq_packedGibbs (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    pushBlock E (N+1) t (packed (N+1)) = DeterminantalDensity.packedGibbs E N t := by
  funext a
  have h := (proposition222 E N (PMF.pure (packedChamber (N+1)))).2.2.1 t ht a
  rw [rowDensity_pure] at h
  have hg : gibbs E N (delta (packedChamber (N+1)).val) = delta (packed (N+1)) := by
    simpa only [packedChamber] using gibbs_packed E N
  rw [hg] at h
  have he : (∑' a₀ : State (N+1), delta (packed (N+1)) a₀ * pushBlock E (N+1) t a₀ a) =
      pushBlock E (N+1) t (packed (N+1)) a := by
    rw [tsum_eq_single (packed (N+1))]
    · simp [delta]
    · intro b hb
      simp [delta, Ne.symm hb]
  rw [he] at h
  have hw : evolveTop E (PMF.pure (packedChamber (N+1))) t =
      (fun y => doobKM E (N+1) t (packedChamber (N+1)).val y) := by
    funext y
    exact evolveTop_pure E _ t y
  rw [hw] at h
  exact h

/-- The actual packed dynamics is exactly the determinant-product density
with the paper's explicit strictly positive normalization. -/
theorem pushBlock_packed_eq_density (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) :
    pushBlock E (N+1) t (packed (N+1)) = DeterminantalDensity.density E N t R := by
  rw [DeterminantalDensity.density_eq_packedGibbs E N t ht R hR]
  exact pushBlock_packed_eq_packedGibbs E N t ht

end DetStructures
