module

public import InhomogeneousModels.HeightDualityThreshold

/-! Exact IA* stability (Definition 2.38) and column coordinates for the height
map of Definition 2.39, arXiv:2310.18055v2. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- The source condition: every positive-index column is eventually packed. -/
def Stable (x : InfiniteArray) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ N : ℕ, ∀ (n : ℕ) (hin : i ≤ n), N ≤ n →
    x.data n ⟨i, by omega⟩ = i

abbrev StableArray := {x : InfiniteArray // Stable x}

theorem row_strictMono (x : InfiniteArray) (n : ℕ) : StrictMono (x.data n) := by
  simpa only [truncateRaw] using (x.legal (n+1)).1 ⟨n, by omega⟩

theorem adjacent_interlaces (x : InfiniteArray) (n : ℕ) :
    Interlaces (x.data n) (x.data (n+1)) := by
  simpa only [truncateRaw] using (x.legal (n+2)).2 n (by omega)

theorem particle_congr (x : InfiniteArray) {n m : ℕ} {i : Fin (n+1)} {j : Fin (m+1)}
    (hn : n = m) (hi : i.val = j.val) : x.data n i = x.data m j := by
  cases hn
  have hij : i = j := Fin.ext hi
  rw [hij]

/-- The packed coordinate is a lower bound for every legal particle. -/
theorem index_le_particle (x : InfiniteArray) (n : ℕ) (i : Fin (n+1)) :
    i.val ≤ x.data n i := by
  suffices H : ∀ k (i : Fin (n+1)), i.val = k → k ≤ x.data n i from H i.val i rfl
  intro k
  induction k with
  | zero => intro i _; exact Nat.zero_le _
  | succ k ih =>
    intro i hi
    let j : Fin (n+1) := ⟨k, by have := i.isLt; omega⟩
    have hj := ih j rfl
    have hji := row_strictMono x n (show j < i by change k < i.val; omega)
    omega

/-- The omitted column-zero tail in Definition 2.38 follows from column one. -/
theorem stable_zero {x : InfiniteArray} (hx : Stable x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x.data n ⟨0, by omega⟩ = 0 := by
  obtain ⟨N,hN⟩ := hx 1 le_rfl
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have he := hN n hn1 ((le_max_left N 1).trans hn)
  have hl := row_strictMono x n (show (⟨0,by omega⟩ : Fin (n+1)) < ⟨1,by omega⟩ by change (0:ℕ) < 1; omega)
  omega

/-- All-column stability is equivalent to the exact source condition. -/
theorem stable_iff_all (x : InfiniteArray) : Stable x ↔
    ∀ i : ℕ, ∃ N : ℕ, ∀ (n : ℕ) (hin : i ≤ n), N ≤ n → x.data n ⟨i, by omega⟩ = i := by
  constructor
  · intro hx i
    by_cases hi : i = 0
    · subst i
      obtain ⟨N,hN⟩ := stable_zero hx
      exact ⟨N, fun n _ hn => hN n hn⟩
    · exact hx i (by omega)
  · intro hx i _
    exact hx i

/-- Column coordinates are indexed from their first valid level i. -/
def columnValue (x : InfiniteArray) (i r : ℕ) : ℕ :=
  x.data (i+r) ⟨i, by omega⟩ - i

theorem particle_eq_columnValue (x : InfiniteArray) (i r : ℕ) :
    x.data (i+r) ⟨i, by omega⟩ = i + columnValue x i r := by
  have h := index_le_particle x (i+r) ⟨i,by omega⟩
  change i ≤ x.data (i+r) ⟨i,by omega⟩ at h
  dsimp [columnValue]
  omega

theorem columnValue_antitone (x : InfiniteArray) (i : ℕ) : Antitone (columnValue x i) := by
  apply antitone_nat_of_succ_le
  intro r
  have h := (adjacent_interlaces x (i+r) ⟨i,by omega⟩).1
  simpa only [columnValue, Nat.add_succ, Fin.castSucc_mk] using Nat.sub_le_sub_right h i

/-- The two neighbouring columns are ordered after removing packed offsets. -/
theorem columnValue_le_next (x : InfiniteArray) (i r : ℕ) :
    columnValue x i r ≤ columnValue x (i+1) r := by
  have h := (adjacent_interlaces x (i+r) ⟨i,by omega⟩).2
  have h₁ := index_le_particle x (i+r) ⟨i,by omega⟩
  have h₂ := index_le_particle x (i+r+1) ⟨i+1,by omega⟩
  have he : x.data (i+r+1) ⟨i+1,by omega⟩ = x.data (i+1+r) ⟨i+1,by omega⟩ := by
    exact particle_congr x (by omega) rfl
  change x.data (i+r) ⟨i,by omega⟩ < x.data (i+r+1) ⟨i+1,by omega⟩ at h
  rw [he] at h
  simp only [Fin.val_mk] at h₁ h₂
  dsimp only [columnValue]
  omega

def column (x : StableArray) (i : ℕ) : FiniteColumn where
  value := columnValue x.val i
  antitone := columnValue_antitone x.val i
  stable := by
    obtain ⟨N,hN⟩ := (stable_iff_all x.val).1 x.property i
    refine ⟨N, fun r hr => ?_⟩
    have he := hN (i+r) (by omega) (by omega)
    simp only [columnValue, he, Nat.sub_self]

@[simp] theorem column_value (x : StableArray) (i r : ℕ) :
    (column x i).value r = columnValue x.val i r := rfl

end InhomogeneousModels.HeightDuality
