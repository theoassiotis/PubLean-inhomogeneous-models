module

public import InhomogeneousModels.HeightDualityBirthGeometry

/-! The actual single-clock map on IA*, with its finite-depth birthUpdate
compatibility, stable-tail preservation, and source height conjugacy. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality

/-- A finite-depth label for the clock at level i+r and column i. -/
def clockSlot (N i r : ℕ) (h : i+r < N) : Slot N :=
  ⟨⟨i+r,h⟩,⟨i,by change i < i+r+1; omega⟩⟩

/-- The literal diagonal birth attempt written without a finite-depth cutoff. -/
def ringData (x : StableArray) (i r n : ℕ) (k : Fin (n+1)) : ℕ :=
  x.val.data n k + if (column x i).Available r ∧ i ≤ k.val ∧ n-k.val = r ∧
    (column x k.val).value r = (column x i).value r then 1 else 0

                                                                                
theorem ringData_eq_birthUpdate (x : StableArray) (i r N : ℕ) (h : i+r < N)
    (n : Fin N) (k : Fin (n.val+1)) :
    ringData x i r n.val k = birthUpdate (x.val.truncate N).val (clockSlot N i r h) n k := by
  by_cases ha : (column x i).Available r
  · have hap : (column x (clockSlot N i r h).2.val).Available
        ((clockSlot N i r h).1.val-(clockSlot N i r h).2.val) := by
      simpa only [clockSlot, Nat.add_sub_cancel_left] using ha
    have he := birthUpdate_eq_plateau x (clockSlot N i r h) ⟨n,k⟩ hap
    simpa only [ringData, ha, true_and, clockSlot, Fin.val_mk, Nat.add_sub_cancel_left,
      InfiniteArray.truncate, truncateRaw, column_value] using he.symm
  · have hblock : lowerRight (x.val.truncate N).val (clockSlot N i r h) =
        some ((x.val.truncate N).val (clockSlot N i r h).1 (clockSlot N i r h).2) := by
      by_contra hn
      have he := (available_iff_not_blocked x (clockSlot N i r h)).2 hn
      exact ha (by simpa only [clockSlot, Nat.add_sub_cancel_left] using he)
    simp only [ringData, ha, false_and, ite_false, Nat.add_zero, birthUpdate, hblock, ite_true]
    rfl

/-- Applying one physical clock attempt preserves legality at every depth. -/
def ringArray (x : StableArray) (i r : ℕ) : InfiniteArray where
  data := ringData x i r
  legal := by
    intro N
    by_cases h : i+r < N
    · have he : truncateRaw (ringData x i r) N =
          birthUpdate (x.val.truncate N).val (clockSlot N i r h) := by
        funext n k
        exact ringData_eq_birthUpdate x i r N h n k
      rw [he]
      exact birthUpdate_legal (x.val.truncate N) (clockSlot N i r h)
    · have he : truncateRaw (ringData x i r) N = (x.val.truncate N).val := by
        funext n k
        have hn : ¬((column x i).Available r ∧ i ≤ k.val ∧ n.val-k.val = r ∧
            (column x k.val).value r = (column x i).value r) := by
          have := n.isLt
          have := k.isLt
          omega
        simp only [truncateRaw, ringData, if_neg hn, Nat.add_zero, InfiniteArray.truncate]
      rw [he]
      exact (x.val.truncate N).property

/-- An individual diagonal clock changes at most one particle per column,
so every source-stable tail stays packed. -/
theorem ringArray_stable (x : StableArray) (i r : ℕ) : Stable (ringArray x i r) := by
  intro k hk
  obtain ⟨N,hN⟩ := x.property k hk
  refine ⟨max N (k+r+1), fun n hkn hn => ?_⟩
  have he := hN n hkn ((le_max_left _ _).trans hn)
  have hnr : n-k ≠ r := by have := (le_max_right N (k+r+1)).trans hn; omega
  change ringData x i r n ⟨k,by omega⟩ = k
  simp only [ringData, Fin.val_mk, hnr, false_and, and_false, ite_false, Nat.add_zero, he]

/-- The actual clock attempt on precisely the source IA* carrier. -/
def ring (x : StableArray) (i r : ℕ) : StableArray := ⟨ringArray x i r, ringArray_stable x i r⟩

theorem ring_truncate (x : StableArray) (i r N : ℕ) (h : i+r < N) :
    ((ring x i r).val.truncate N).val = birthUpdate (x.val.truncate N).val (clockSlot N i r h) := by
  funext n k
  exact ringData_eq_birthUpdate x i r N h n k

/-- Stable arrays are determined by their offset-free column partitions. -/
theorem eq_of_columns {x y : StableArray} (h : ∀ i, column x i = column y i) : x = y := by
  apply Subtype.ext
  apply infiniteArray_ext
  funext n i
  have hx := particle_eq_column_at x.val n i
  have hy := particle_eq_column_at y.val n i
  have he := congrArg (fun f : FiniteColumn => f.value (n-i.val)) (h i.val)
  change columnValue x.val i.val (n-i.val) = columnValue y.val i.val (n-i.val) at he
  omega

theorem ring_diagonalMove (x : StableArray) (i r : ℕ) (ha : (column x i).Available r) :
    DiagonalMove x (ring x i r) i r := by
  intro k s
  change ringData x i r (k+s) ⟨k,by omega⟩ - k = _
  have hp := particle_eq_columnValue x.val k s
  simp only [ringData, Fin.val_mk, ha, true_and, Nat.add_sub_cancel_left]
  change x.val.data (k+s) ⟨k,by omega⟩ = k + (column x k).value s at hp
  rw [hp]
  omega

theorem diagonalMove_unique {x y z : StableArray} {i r : ℕ}
    (hy : DiagonalMove x y i r) (hz : DiagonalMove x z i r) : y = z := by
  apply eq_of_columns
  intro k
  ext s
  exact (hy k s).trans (hz k s).symm

namespace FiniteColumn

/-- An unblocked corner is exactly its own threshold index. -/
theorem available_cutoff_at {f : FiniteColumn} {r : ℕ} (ha : Available f r) :
    f.cutoff (f.value r) = r := by
  have hle : f.cutoff (f.value r) ≤ r := by
    have he := f.lt_cutoff_iff (f.value r) r
    omega
  by_cases hr : r = 0
  · omega
  · have hc := ha.resolve_left hr
    have hge : r ≤ f.cutoff (f.value r) := by
      by_contra hn
      have hs : f.cutoff (f.value r) ≤ r-1 := by omega
      have hmono := f.antitone hs
      have hspec := f.cutoff_spec (f.value r)
      omega
    exact le_antisymm hle hge

/-- Unblocked corners are exchanged with unblocked corners, including c=0. -/
theorem available_transpose {f : FiniteColumn} {r : ℕ} (ha : Available f r) :
    Available f.transpose (f.value r) := by
  by_cases hc : f.value r = 0
  · exact Or.inl hc
  · right
    change f.cutoff (f.value r) < f.cutoff (f.value r-1)
    rw [available_cutoff_at ha]
    apply (f.lt_cutoff_iff _ _).2
    omega

end FiniteColumn

/-- The source local continuous-time clock conjugacy: old shifted space and
level exchange, and the entire actual pushed diagonal exchanges with them. -/
theorem height_ring (x : StableArray) (i r : ℕ) (ha : (column x i).Available r) :
    height (ring x i r) = ring (height x) i ((column x i).value r) := by
  have hmove := diagonalMove_height (ring_diagonalMove x i r ha)
  have hnew : (column (height x) i).Available ((column x i).value r) := by
    rw [column_height]
    exact FiniteColumn.available_transpose ha
  exact diagonalMove_unique hmove (ring_diagonalMove (height x) i _ hnew)

/-- Swapping the arguments of θ gives precisely the rate of the dual clock. -/
theorem clock_rate_transpose (θ : ℕ → ℕ → ℝ) (x : StableArray) (i r : ℕ)
    (ha : (column x i).Available r) :
    θ (i+(column x i).value r) (i+r) =
      (fun space level => θ level space)
        (i+(column (height x) i).value ((column x i).value r)) (i+(column x i).value r) := by
  rw [column_height]
  change θ _ _ = θ _ (i+(column x i).cutoff ((column x i).value r))
  rw [FiniteColumn.available_cutoff_at ha]

end InhomogeneousModels.HeightDuality
