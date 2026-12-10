module

public import InhomogeneousModels.HeightDualityColumns

/-! The exact height map of Definition 2.39 is a stable legal array and an
involution (Proposition 2.40), for every source-admissible initial array. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

def heightData (x : StableArray) (n : ℕ) (i : Fin (n+1)) : ℕ :=
  i.val + (column x i.val).cutoff (n-i.val)

theorem heightData_strictMono (x : StableArray) (n : ℕ) : StrictMono (heightData x n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h₁ := FiniteColumn.cutoff_mono (f := column x i.val) (g := column x (i.val+1)) (fun r => columnValue_le_next x.val i.val r) (n-(i.val+1))
  have h₂ := (column x i.val).cutoff_antitone (show n-(i.val+1) ≤ n-i.val by omega)
  dsimp only [heightData]
  simp only [Fin.val_castSucc, Fin.val_succ]
  change (column x i.val).cutoff (n-(i.val+1)) ≤
    (column x (i.val+1)).cutoff (n-(i.val+1)) at h₁
  omega

theorem heightData_interlaces (x : StableArray) (n : ℕ) :
    Interlaces (heightData x n) (heightData x (n+1)) := by
  intro i
  have h₁ := (column x i.val).cutoff_antitone (show n-i.val ≤ n+1-i.val by omega)
  have h₂ := FiniteColumn.cutoff_mono (f := column x i.val) (g := column x (i.val+1)) (fun r => columnValue_le_next x.val i.val r) (n-i.val)
  dsimp only [heightData]
  simp only [Fin.val_castSucc, Fin.val_succ]
  change (column x i.val).cutoff (n-i.val) ≤ (column x (i.val+1)).cutoff (n-i.val) at h₂
  have he : n+1-(i.val+1) = n-i.val := by omega
  rw [he]
  omega

/-- The height map as an actual infinite interlacing array. -/
def heightArray (x : StableArray) : InfiniteArray where
  data := heightData x
  legal := by
    intro N
    refine ⟨fun n => heightData_strictMono x n.val, ?_⟩
    intro n hn
    exact heightData_interlaces x n

theorem heightArray_stable (x : StableArray) : Stable (heightArray x) := by
  intro i _hi
  refine ⟨i+(column x i).value 0, fun n hin hn => ?_⟩
  have hcut : (column x i).cutoff (n-i) = 0 :=
    (column x i).cutoff_eq_zero_of_le (by omega)
  change i + (column x i).cutoff (n-i) = i
  rw [hcut, Nat.add_zero]

/-- The source height map on precisely IA*. -/
def height (x : StableArray) : StableArray := ⟨heightArray x, heightArray_stable x⟩

/-- Each column is transposed independently, with the packed offset removed. -/
theorem column_height (x : StableArray) (i : ℕ) : column (height x) i = (column x i).transpose := by
  ext r
  change heightData x (i+r) ⟨i,by omega⟩ - i = (column x i).cutoff r
  simp [heightData]

/-- Recover an arbitrary particle, including the first particle and packed tail. -/
theorem particle_eq_column_at (x : InfiniteArray) (n : ℕ) (i : Fin (n+1)) :
    x.data n i = i.val + columnValue x i.val (n-i.val) := by
  have h := particle_eq_columnValue x i.val (n-i.val)
  have he : x.data (i.val+(n-i.val)) ⟨i.val,by omega⟩ = x.data n i := by
    exact particle_congr x (by have := i.isLt; omega) rfl
  rw [he] at h
  exact h

theorem infiniteArray_ext {x y : InfiniteArray} (he : x.data = y.data) : x = y := by
  cases x
  cases y
  cases he
  rfl

/-- Proposition 2.40: the exact height map is an involution on IA*. -/
theorem height_involutive : Function.Involutive height := by
  intro x
  apply Subtype.ext
  have he : (height (height x)).val.data = x.val.data := by
    funext n i
    change i.val + (column (height x) i.val).cutoff (n-i.val) = x.val.data n i
    rw [column_height]
    have ht := congrArg (fun f : FiniteColumn => f.value (n-i.val))
      ((column x i.val).transpose_transpose)
    change ((column x i.val).transpose).cutoff (n-i.val) = (column x i.val).value (n-i.val) at ht
    rw [ht]
    exact (particle_eq_column_at x.val n i).symm
  exact infiniteArray_ext he

def heightEquiv : StableArray ≃ StableArray := height_involutive.toPerm height

end InhomogeneousModels.HeightDuality
