module

public import InhomogeneousModels.HeightDualityInvolution

/-! Literal finite cardinality formula in Definition 2.39, including the
source's level rather than shifted-column indexing. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- The set counted by h_i(j) in Definition 2.39. -/
def exceedingLevels (x : InfiniteArray) (i j : ℕ) : Set ℕ :=
  {n | ∃ hin : i ≤ n, j < x.data n ⟨i,by omega⟩}

theorem exceedingLevels_eq_image (x : StableArray) {i j : ℕ} (hij : i ≤ j) :
    exceedingLevels x.val i j = (fun r : ℕ => i+r) ''
      {r : ℕ | j-i < (column x i).value r} := by
  ext n
  constructor
  · rintro ⟨hin,hn⟩
    refine ⟨n-i, ?_, by dsimp; omega⟩
    have he : x.val.data (i+(n-i)) ⟨i,by omega⟩ = x.val.data n ⟨i,by omega⟩ :=
      particle_congr x.val (by omega) rfl
    have hp := particle_eq_columnValue x.val i (n-i)
    rw [he] at hp
    change j-i < columnValue x.val i (n-i)
    omega
  · rintro ⟨r,hr,he⟩
    change i+r = n at he
    subst n
    refine ⟨by omega, ?_⟩
    have hp := particle_eq_columnValue x.val i r
    change j-i < columnValue x.val i r at hr
    omega

/-- The source height count is genuinely finite; ncard never uses its
infinite-set fallback in this construction. -/
theorem exceedingLevels_finite (x : StableArray) {i j : ℕ} (hij : i ≤ j) :
    (exceedingLevels x.val i j).Finite := by
  rw [exceedingLevels_eq_image x hij]
  apply Set.Finite.image
  have he : {r : ℕ | j-i < (column x i).value r} = Set.Iio ((column x i).cutoff (j-i)) := by
    ext r
    exact ((column x i).lt_cutoff_iff (j-i) r).symm
  rw [he]
  exact Set.finite_Iio _

theorem exceedingLevels_ncard (x : StableArray) {i j : ℕ} (hij : i ≤ j) :
    (exceedingLevels x.val i j).ncard = (column x i).cutoff (j-i) := by
  rw [exceedingLevels_eq_image x hij, Set.ncard_image_of_injective _
    (show Function.Injective (fun r : ℕ => i+r) from fun _ _ h => Nat.add_left_cancel h),
    FiniteColumn.ncard_exceeding]

/-- Exact agreement with Definition 2.39's Hgt, without shifting the count
or changing the strict particle threshold. -/
theorem heightData_eq_source_count (x : StableArray) (j : ℕ) (i : Fin (j+1)) :
    heightData x j i = (exceedingLevels x.val i.val j).ncard + i.val := by
  rw [exceedingLevels_ncard x (Nat.le_of_lt_succ i.isLt)]
  exact Nat.add_comm _ _

/-- Particle-coordinate threshold inversion in the unshifted source indices. -/
theorem height_threshold (x : StableArray) (i n j : ℕ) (hin : i ≤ n) (hij : i ≤ j) :
    n < heightData x j ⟨i,by omega⟩ ↔ j < x.val.data n ⟨i,by omega⟩ := by
  have ht := (column x i).lt_cutoff_iff (j-i) (n-i)
  have hp := particle_eq_column_at x.val n ⟨i,by omega⟩
  change x.val.data n ⟨i,by omega⟩ = i + (column x i).value (n-i) at hp
  change n < i + (column x i).cutoff (j-i) ↔ j < x.val.data n ⟨i,by omega⟩
  omega

end InhomogeneousModels.HeightDuality
