module

public import InhomogeneousModels.HeightDualityBirthWindowObservation

/-! Stable-array window observation and its exact partition-transpose map. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

/-- The same finite observation on an actual stable array. -/
def observeStable {K L D : ℕ} (x : StableArray) : Option (Window K L D) :=
  observe le_rfl (x.val.truncate (K+L))

theorem observeStable_eq_some_iff {K L D : ℕ} (x : StableArray) (w : Window K L D) :
    observeStable x = some w ↔ ∀ i : Fin K, column x i.val = w.cols i := by
  rw [observeStable,observe_eq_some_iff]
  constructor
  · intro h i
    apply FiniteColumn.ext
    intro r
    have he (s : ℕ) (hs : s≤L) : (column x i.val).value s = (w.cols i).value s := by
      rw [column_value, ← finiteValue_truncate x.val i.val s (K+L)
        (by have := i.isLt; omega)]
      exact h i s hs
    by_cases hr : r≤L
    · exact he r hr
    · have hx : (column x i.val).value L = 0 := (he L le_rfl).trans (w.tail i L le_rfl)
      have hz := (column x i.val).antitone (show L≤r by omega)
      rw [hx] at hz
      rw [Nat.eq_zero_of_le_zero hz,w.tail i r (by omega)]
  · intro h i r hr
    rw [finiteValue_truncate x.val i.val r (K+L) (by have := i.isLt; omega)]
    exact congrArg (fun f : FiniteColumn => f.value r) (h i)

@[simp] theorem observeStable_extend {K L D : ℕ} (w : Window K L D) :
    observeStable w.extend = some w :=
  (observeStable_eq_some_iff _ _).2 (fun i => w.column_extend_of_lt i.isLt)

theorem observeStable_height_some {K L D : ℕ} (x : StableArray) (w : Window K L D)
    (h : observeStable x = some w) : observeStable (height x) = some w.transpose := by
  apply (observeStable_eq_some_iff _ _).2
  intro i
  rw [column_height,(observeStable_eq_some_iff x w).1 h i]
  rfl

/-- The live/cemetery observation commutes exactly with the source height map. -/
theorem observeStable_height {K L D : ℕ} (x : StableArray) :
    observeStable (K:=K) (L:=D) (D:=L) (height x) =
      (observeStable (K:=K) (L:=L) (D:=D) x).map Window.transpose := by
  cases he : observeStable (K:=K) (L:=L) (D:=D) x with
  | some w => exact observeStable_height_some x w he
  | none =>
    cases hh : observeStable (K:=K) (L:=D) (D:=L) (height x) with
    | none => rfl
    | some w =>
      have hback := observeStable_height_some (height x) w hh
      rw [height_involutive x,he] at hback
      cases hback

namespace Window
variable {K L D : ℕ}

/-- Ring a literal source clock, then observe the live window or its cemetery. -/
def ring (w : Window K L D) (i : Fin K) (r : ℕ) : Option (Window K L D) :=
  observeStable (HeightDuality.ring w.extend i.val r)

/-- Clock-by-clock transpose correspondence, including both boundary overflows. -/
theorem ring_transpose (w : Window K L D) (i : Fin K) (r : ℕ)
    (ha : (w.cols i).Available r) :
    (w.ring i r).map transpose = w.transpose.ring i ((w.cols i).value r) := by
  have he : (column w.extend i.val).Available r := by
    rw [column_extend_of_lt w i.isLt]
    exact ha
  rw [ring, ← observeStable_height, height_ring w.extend i.val r he,
    extend_transpose, column_extend_of_lt w i.isLt]
  rfl

end Window
end InhomogeneousModels.HeightDualityBirthWindow
