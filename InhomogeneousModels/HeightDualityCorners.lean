module

public import InhomogeneousModels.HeightDualityCounting

/-! A legal single-cell addition to a column partition becomes the transposed
single-cell addition. This is the local threshold boundary used in §11. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality
namespace FiniteColumn

/-- A single particle at shifted level r moves by one. -/
def SingleAdd (f g : FiniteColumn) (r : ℕ) : Prop :=
  ∀ s, g.value s = f.value s + if s = r then 1 else 0

/-- The particle is unblocked, including the first valid level r=0. -/
def Available (f : FiniteColumn) (r : ℕ) : Prop :=
  r = 0 ∨ f.value r < f.value (r-1)

theorem singleAdd_cutoff_at {f g : FiniteColumn} {r : ℕ} (h : SingleAdd f g r) :
    f.cutoff (f.value r) = r := by
  let c := f.value r
  have hr : f.cutoff c ≤ r := by
    change f.cutoff (f.value r) ≤ r
    have he := f.lt_cutoff_iff (f.value r) r
    omega
  have hg : g.value r = c+1 := by simpa [SingleAdd, c] using h r
  have hl : r ≤ f.cutoff c := by
    by_contra hn
    have hs : f.cutoff c < r := Nat.lt_of_not_ge hn
    have he : g.value (f.cutoff c) = f.value (f.cutoff c) := by
      simpa [SingleAdd, Nat.ne_of_lt hs] using h (f.cutoff c)
    have ha := g.antitone hs.le
    have hb := f.cutoff_spec c
    rw [he] at ha
    omega
  exact le_antisymm hr hl

theorem singleAdd_available {f g : FiniteColumn} {r : ℕ} (h : SingleAdd f g r) : Available f r := by
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have hs : r-1 < r := by omega
    have ha := g.antitone hs.le
    have h₁ : g.value r = f.value r+1 := by simpa [SingleAdd] using h r
    have h₂ : g.value (r-1) = f.value (r-1) := by simpa [SingleAdd, Nat.ne_of_lt hs] using h (r-1)
    rw [h₁,h₂] at ha
    omega

/-- All threshold changes, with equality at the old site and both zero boundaries. -/
theorem singleAdd_cutoff {f g : FiniteColumn} {r : ℕ} (h : SingleAdd f g r) (j : ℕ) :
    g.cutoff j = f.cutoff j + if j = f.value r then 1 else 0 := by
  by_cases hj : j = f.value r
  · have hf := singleAdd_cutoff_at h
    have h₁ : g.value r = f.value r+1 := by simpa [SingleAdd] using h r
    have h₂ : g.value (r+1) = f.value (r+1) := by simpa [SingleAdd] using h (r+1)
    have hg₁ := (g.lt_cutoff_iff j r).2 (by omega)
    have ha := f.antitone (Nat.le_succ r)
    change f.value (r+1) ≤ f.value r at ha
    have hg₂ := g.lt_cutoff_iff j (r+1)
    rw [h₂] at hg₂
    subst j
    rw [hf]
    simp only [ite_true]
    omega
  · have he (s : ℕ) : j < g.value s ↔ j < f.value s := by
      by_cases hs : s = r
      · subst s
        rw [h r]
        simp only [ite_true]
        omega
      · rw [h s]
        simp [hs]
    have hc (s : ℕ) : s < g.cutoff j ↔ s < f.cutoff j := by
      rw [g.lt_cutoff_iff, f.lt_cutoff_iff, he]
    have ha := hc (f.cutoff j)
    have hb := hc (g.cutoff j)
    simp only [hj, ite_false, Nat.add_zero]
    omega

/-- The elementary conjugation exchanges the old site and the old level. -/
theorem singleAdd_transpose {f g : FiniteColumn} {r : ℕ} (h : SingleAdd f g r) :
    SingleAdd f.transpose g.transpose (f.value r) :=
  singleAdd_cutoff h

end FiniteColumn

/-- Column deviations increase with the column index. -/
theorem columnValue_mono_index (x : InfiniteArray) (r : ℕ) : Monotone (fun i => columnValue x i r) :=
  monotone_nat_of_le_succ (fun i => columnValue_le_next x i r)

/-- The exact nontrivial diagonal push: column k is moved precisely when it
lies beyond the ringing column and occupies the same shifted site. -/
def DiagonalMove (x y : StableArray) (i r : ℕ) : Prop :=
  ∀ k s, (column y k).value s = (column x k).value s +
    if i ≤ k ∧ s = r ∧ (column x k).value r = (column x i).value r then 1 else 0

theorem diagonalMove_single {x y : StableArray} {i r k : ℕ} (h : DiagonalMove x y i r)
    (hk : i ≤ k) (he : (column x k).value r = (column x i).value r) :
    FiniteColumn.SingleAdd (column x k) (column y k) r := by
  intro s
  simpa only [hk,he,eq_self,and_true,true_and] using h k s

theorem diagonalMove_inactive {x y : StableArray} {i r k : ℕ} (h : DiagonalMove x y i r)
    (hk : ¬ (i ≤ k ∧ (column x k).value r = (column x i).value r)) : column y k = column x k := by
  ext s
  rw [h k s]
  have hn : ¬(i ≤ k ∧ s = r ∧ (column x k).value r = (column x i).value r) := by tauto
  rw [if_neg hn, Nat.add_zero]

/-- Unblocked clocks correspond exactly under the source height map, with
all diagonal pushing interactions retained. -/
theorem diagonalMove_height {x y : StableArray} {i r : ℕ} (h : DiagonalMove x y i r) :
    DiagonalMove (height x) (height y) i ((column x i).value r) := by
  let c := (column x i).value r
  have hi := diagonalMove_single h (k := i) le_rfl rfl
  have hcuti := FiniteColumn.singleAdd_cutoff_at hi
  intro k s
  simp only [column_height, FiniteColumn.value_transpose]
  change (column y k).cutoff s = (column x k).cutoff s +
    if i ≤ k ∧ s = c ∧ (column x k).cutoff c = (column x i).cutoff c then 1 else 0
  change (column x i).cutoff c = r at hcuti
  by_cases hk : i ≤ k ∧ (column x k).value r = c
  · have hs := diagonalMove_single h hk.1 hk.2
    have hcut := FiniteColumn.singleAdd_cutoff_at hs
    have he := FiniteColumn.singleAdd_cutoff hs s
    rw [hk.2] at hcut he
    simpa only [hk.1,hcut,hcuti,eq_self,and_true,true_and] using he
  · have hinactive := diagonalMove_inactive h hk
    have hn : ¬ (i ≤ k ∧ (column x k).cutoff c = (column x i).cutoff c) := by
      rintro ⟨hik,hcut⟩
      have hmono := columnValue_mono_index x.val r hik
      change (column x i).value r ≤ (column x k).value r at hmono
      have hspec := (column x k).cutoff_spec c
      rw [hcut,hcuti] at hspec
      exact hk ⟨hik, le_antisymm hspec hmono⟩
    rw [hinactive]
    have hn' : ¬ (i ≤ k ∧ s = c ∧ (column x k).cutoff c = (column x i).cutoff c) := by tauto
    rw [if_neg hn', Nat.add_zero]

end InhomogeneousModels.HeightDuality
