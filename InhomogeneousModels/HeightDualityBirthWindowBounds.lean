module

public import InhomogeneousModels.HeightDualityBirthWindowHistories

/-! Every finite family of stable first-column configurations lies in one
common rectangular window. This supplies the exhaustion step in §11. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

/-- Build the exact first-column window from its two scalar bounds. -/
def ofStableBound {K L D : ℕ} (x : StableArray)
    (hx : ∀ i : Fin K, (column x i.val).value L=0 ∧ (column x i.val).value 0 ≤ D) :
    Window K L D where
  cols i := column x i.val
  ordered _i _j hij r := columnValue_mono_index x.val r hij
  tail i _r hr := Nat.eq_zero_of_le_zero (((column x i.val).antitone hr).trans_eq (hx i).1)
  bound i := (hx i).2

@[simp] theorem observeStable_ofStableBound {K L D : ℕ} (x : StableArray)
    (hx : ∀ i : Fin K, (column x i.val).value L=0 ∧ (column x i.val).value 0 ≤ D) :
    observeStable x = some (ofStableBound x hx) :=
  (observeStable_eq_some_iff _ _).2 (fun _ => rfl)

/-- One pair of finite bounds contains all the prescribed first-column
partitions, with no change to any of their coordinates. -/
theorem finiteFamily_bounded {ι : Type*} [Fintype ι] (xs : ι → StableArray) (K : ℕ) :
    ∃ L D : ℕ, ∀ j : ι, ∃ w : Window K L D, observeStable (xs j) = some w := by
  let L := ∑ j : ι, ∑ i : Fin K, (column (xs j) i.val).cutoff 0
  let D := ∑ j : ι, ∑ i : Fin K, (column (xs j) i.val).value 0
  have hb (j : ι) (i : Fin K) :
      (column (xs j) i.val).value L=0 ∧ (column (xs j) i.val).value 0 ≤ D := by
    have hL₁ : (column (xs j) i.val).cutoff 0  ≤
        ∑ k : Fin K, (column (xs j) k.val).cutoff 0 :=
      Finset.single_le_sum (f:=fun k : Fin K => (column (xs j) k.val).cutoff 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hL₂ : (∑ k : Fin K, (column (xs j) k.val).cutoff 0)  ≤  L :=
      Finset.single_le_sum (f:=fun j : ι => ∑ k : Fin K, (column (xs j) k.val).cutoff 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hD₁ : (column (xs j) i.val).value 0  ≤
        ∑ k : Fin K, (column (xs j) k.val).value 0 :=
      Finset.single_le_sum (f:=fun k : Fin K => (column (xs j) k.val).value 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hD₂ : (∑ k : Fin K, (column (xs j) k.val).value 0)  ≤  D :=
      Finset.single_le_sum (f:=fun j : ι => ∑ k : Fin K, (column (xs j) k.val).value 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact ⟨Nat.eq_zero_of_le_zero (((column (xs j) i.val).antitone (hL₁.trans hL₂)).trans
      ((column (xs j) i.val).cutoff_spec 0)),hD₁.trans hD₂⟩
  exact ⟨L,D,fun j => ⟨ofStableBound (xs j) (hb j),observeStable_ofStableBound _ _⟩⟩

namespace Window
variable {K L D L' D' : ℕ}

/-- Enlarge the rectangle without changing any column partition. -/
def enlarge (w : Window K L D) (hL : L ≤ L') (hD : D ≤ D') : Window K L' D' where
  cols := w.cols
  ordered := w.ordered
  tail i r hr := w.tail i r (hL.trans hr)
  bound i := (w.bound i).trans hD

@[simp] theorem enlarge_cols (w : Window K L D) (hL : L ≤ L') (hD : D ≤ D') (i : Fin K) :
    (w.enlarge hL hD).cols i = w.cols i := rfl

theorem enlarge_transpose (w : Window K L D) (hL : L ≤ L') (hD : D ≤ D') :
    (w.enlarge hL hD).transpose = w.transpose.enlarge hD hL := by
  apply Window.ext
  intro i r
  rfl

end Window
end InhomogeneousModels.HeightDualityBirthWindow
