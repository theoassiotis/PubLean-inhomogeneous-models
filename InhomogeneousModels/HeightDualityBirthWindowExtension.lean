module

public import InhomogeneousModels.HeightDualityBirthWindow

/-! Canonical legal stable extensions of finite first-column windows. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

/-- Recover the legal array from ordered offset-free finite columns. -/
def columnsData (c : ℕ → FiniteColumn) (n : ℕ) (i : Fin (n+1)) : ℕ :=
  i.val + (c i.val).value (n-i.val)

theorem columnsData_strictMono (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) (n : ℕ) :
    StrictMono (columnsData c n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h₁ := (c i.val).antitone (show n-(i.val+1) ≤ n-i.val by omega)
  have h₂ := hc i.val (i.val+1) (by omega) (n-(i.val+1))
  dsimp only [columnsData]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

theorem columnsData_interlaces (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) (n : ℕ) :
    Interlaces (columnsData c n) (columnsData c (n+1)) := by
  intro i
  have h₁ := (c i.val).antitone (show n-i.val ≤ n+1-i.val by omega)
  have h₂ := hc i.val (i.val+1) (by omega) (n-i.val)
  dsimp only [columnsData]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [show n+1-(i.val+1) = n-i.val by omega]
  omega

def columnsArray (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) : InfiniteArray where
  data := columnsData c
  legal _N := ⟨fun n => columnsData_strictMono c hc n.val,
    fun n _ => columnsData_interlaces c hc n⟩

theorem columnsArray_stable (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) :
    Stable (columnsArray c hc) := by
  intro i _
  obtain ⟨R,hR⟩ := (c i).stable
  refine ⟨i+R,fun n hin hn => ?_⟩
  change i+(c i).value (n-i) = i
  rw [hR (n-i) (by omega),Nat.add_zero]

def ofColumns (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) : StableArray :=
  ⟨columnsArray c hc, columnsArray_stable c hc⟩

@[simp] theorem column_ofColumns (c : ℕ → FiniteColumn)
    (hc : ∀ i j, i ≤ j → ∀ r, (c i).value r ≤ (c j).value r) (i : ℕ) :
    column (ofColumns c hc) i = c i := by
  ext r
  change (i+(c i).value (i+r-i))-i = (c i).value r
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

def zeroColumn : FiniteColumn where
  value _ := 0
  antitone := antitone_const
  stable := ⟨0,fun _ _ => rfl⟩

@[simp] theorem zeroColumn_transpose : zeroColumn.transpose = zeroColumn := by
  ext r
  exact zeroColumn.cutoff_eq_zero_of_le (Nat.zero_le r)

namespace Window
variable {K L D : ℕ}

/-- Extend to the right by the last observed column; the zero-column case is
packed. This extension preserves order and commutes with transposition. -/
def extendColumn (x : Window K L D) (i : ℕ) : FiniteColumn :=
  if hK : 0 < K then x.cols ⟨min i (K-1),by omega⟩ else zeroColumn

theorem extendColumn_ordered (x : Window K L D) (i j : ℕ) (hij : i ≤ j) (r : ℕ) :
    (x.extendColumn i).value r ≤ (x.extendColumn j).value r := by
  unfold extendColumn
  split_ifs with hK
  · exact x.ordered _ _ (show min i (K-1) ≤ min j (K-1) from min_le_min hij le_rfl) r
  · exact le_rfl

@[simp] theorem extendColumn_of_lt (x : Window K L D) {i : ℕ} (hi : i < K) :
    x.extendColumn i = x.cols ⟨i,hi⟩ := by
  unfold extendColumn
  rw [dite_eq_left (show 0<K by omega)]
  congr 1
  apply Fin.ext
  exact min_eq_left (by omega)

def extend (x : Window K L D) : StableArray :=
  ofColumns x.extendColumn x.extendColumn_ordered

@[simp] theorem column_extend (x : Window K L D) (i : ℕ) :
    column x.extend i = x.extendColumn i := column_ofColumns _ _ i

@[simp] theorem column_extend_of_lt (x : Window K L D) {i : ℕ} (hi : i < K) :
    column x.extend i = x.cols ⟨i,hi⟩ := by
  rw [column_extend,extendColumn_of_lt x hi]

/-- The canonical extension commutes with the source height involution. -/
theorem extend_transpose (x : Window K L D) : height x.extend = x.transpose.extend := by
  apply eq_of_columns
  intro i
  rw [column_height, column_extend, column_extend]
  unfold extendColumn
  split_ifs with hK
  · rfl
  · exact zeroColumn_transpose

end Window
end InhomogeneousModels.HeightDualityBirthWindow
