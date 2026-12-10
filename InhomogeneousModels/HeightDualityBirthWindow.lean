module

public import InhomogeneousModels.HeightDualityBirthHistories
public import InhomogeneousModels.HeightDualityBirthPathObservations

/-! Finite first-column partition windows for the continuous-time argument in
§11 of arXiv:2310.18055v2. The rectangle has height L and width D after removing
the packed particle offset. Transposition exchanges its two bounds. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

/-- K ordered column partitions contained in the rectangle L × D. -/
structure Window (K L D : ℕ) where
  cols : Fin K → FiniteColumn
  ordered : ∀ (i j : Fin K), i ≤ j → ∀ r, (cols i).value r ≤ (cols j).value r
  tail : ∀ i r, L ≤ r → (cols i).value r = 0
  bound : ∀ i, (cols i).value 0 ≤ D

namespace Window
variable {K L D : ℕ}

@[ext] theorem ext {x y : Window K L D}
    (h : ∀ i r, (x.cols i).value r = (y.cols i).value r) : x = y := by
  have hc : x.cols = y.cols := funext fun i => FiniteColumn.ext (h i)
  cases x
  cases y
  cases hc
  rfl

theorem value_le (x : Window K L D) (i : Fin K) (r : ℕ) :
    (x.cols i).value r ≤ D :=
  ((x.cols i).antitone (Nat.zero_le r)).trans (x.bound i)

/-- The finite rectangular table determines the complete infinite columns. -/
def table (x : Window K L D) : Fin K → Fin L → Fin (D+1) :=
  fun i r => ⟨(x.cols i).value r, Nat.lt_succ_of_le (x.value_le i r)⟩

theorem table_injective : Function.Injective (@table K L D) := by
  intro x y h
  apply ext
  intro i r
  by_cases hr : r < L
  · exact congrArg Fin.val (congrFun (congrFun h i) ⟨r,hr⟩)
  · rw [x.tail i r (Nat.le_of_not_gt hr), y.tail i r (Nat.le_of_not_gt hr)]

instance finite : Finite (Window K L D) := Finite.of_injective table table_injective
instance fintype : Fintype (Window K L D) := Fintype.ofFinite _
instance : MeasurableSpace (Window K L D) := ⊤
instance : MeasurableSingletonClass (Window K L D) := ⟨fun _ => trivial⟩

/-- The empty-column carrier has exactly one state, including zero bounds. -/
instance zero_subsingleton : Subsingleton (Window 0 L D) :=
  ⟨fun _ _ => ext (fun i => Fin.elim0 i)⟩

/-- Partition conjugation swaps the rectangular bounds. -/
def transpose (x : Window K L D) : Window K D L where
  cols i := (x.cols i).transpose
  ordered i j hij r := FiniteColumn.cutoff_mono (x.ordered i j hij) r
  tail i r hr := (x.cols i).cutoff_eq_zero_of_le ((x.bound i).trans hr)
  bound i := by
    have h := (x.cols i).lt_cutoff_iff 0 L
    have hz := x.tail i L le_rfl
    change (x.cols i).cutoff 0 ≤ L
    omega

@[simp] theorem transpose_transpose (x : Window K L D) : x.transpose.transpose = x := by
  apply ext
  intro i r
  exact congrArg (fun f : FiniteColumn => f.value r) (x.cols i).transpose_transpose

def transposeEquiv : Window K L D ≃ Window K D L where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose

end Window
end InhomogeneousModels.HeightDualityBirthWindow
