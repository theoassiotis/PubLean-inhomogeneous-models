module

public import InhomogeneousModels.HeightDualityBirthWindowProjection
public import InhomogeneousModels.HeightDualityBirthWindowColumns

/-! The exact finite live/cemetery generator of the first-column window. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

abbrev State (K L D : ℕ) := Option (Window K L D)
abbrev Clocks (K L : ℕ) := Fin K × Fin (L+1)

instance {K L D : ℕ} : MeasurableSpace (State K L D) := ⊤
instance {K L D : ℕ} : MeasurableSingletonClass (State K L D) := ⟨fun _ => trivial⟩

/-- Physical clock rates retain both the current site and the source level. -/
def rate {K L D : ℕ} (b : ℕ → Rates) (w : Window K L D) (q : Clocks K L) : ℝ :=
  (b (q.1.val+q.2.val)).atSite (q.1.val+(w.cols q.1).value q.2.val)

/-- Signed generator; the cemetery state has identically zero row. -/
def generator {K L D : ℕ} (b : ℕ → Rates) : State K L D → State K L D → ℝ
  | none, _ => 0
  | some w, v => ∑ q : Clocks K L, rate b w q *
      (DetStructures.delta (w.ring q.1 q.2.val) v - DetStructures.delta (some w) v)

/-- A clock-normalized kernel; positivity will follow from actual projection. -/
def step {K L D : ℕ} (b : ℕ → Rates) (c : ℝ) (u v : State K L D) : ℝ :=
  DetStructures.delta u v + generator b u v / c

@[simp] theorem step_none {K L D : ℕ} (b : ℕ → Rates) (c : ℝ) (v : State K L D) :
    step b c none v = DetStructures.delta none v := by simp [step,generator]

def embedClock {K L N : ℕ} (hN : K+L ≤ N) (q : Clocks K L) : Slot N :=
  clockSlot N q.1.val q.2.val (by have := q.1.isLt; have := q.2.isLt; omega)

theorem embedClock_injective {K L N : ℕ} (hN : K+L ≤ N) :
    Function.Injective (embedClock hN) := by
  intro q r h
  have hi := congrArg (fun p : Slot N => p.2.val) h
  have hn := congrArg (fun p : Slot N => p.1.val) h
  apply Prod.ext
  · apply Fin.ext; exact hi
  · apply Fin.ext
    dsimp only [embedClock,clockSlot] at hi hn
    omega

theorem embedClock_recover {K L N : ℕ} (hN : K+L ≤ N) (q : Slot N)
    (hi : q.2.val < K) (hr : q.1.val-q.2.val ≤ L) :
    embedClock hN (⟨q.2.val,hi⟩,⟨q.1.val-q.2.val,by omega⟩) = q := by
  have hrow : (embedClock hN (⟨q.2.val,hi⟩,⟨q.1.val-q.2.val,by omega⟩)).1 = q.1 := by
    apply Fin.ext
    dsimp only [embedClock,clockSlot]
    have := q.2.isLt
    omega
  apply Sigma.ext hrow
  apply (Fin.heq_ext_iff (congrArg (fun n : Fin N => n.val+1) hrow)).2
  rfl

/-- Exact contraction of the full physical generator from every source state. -/
theorem generator_projection {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (z : Array N) (v : State K L D) :
    (∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2) *
      (DetStructures.delta (observe hN (birthArray z q)) v - DetStructures.delta (observe hN z) v)) =
      generator b (observe hN z) v := by
  cases hz : observe (D:=D) hN z with
  | none =>
    simp only [generator]
    apply Finset.sum_eq_zero
    intro q _
    rw [observe_birthArray_cemetery hN z hz q,sub_self,mul_zero]
  | some w =>
    unfold generator
    symm
    apply Fintype.sum_of_injective (embedClock hN) (embedClock_injective hN)
    · intro q hq
      have hi : K ≤ q.2.val ∨ L < q.1.val-q.2.val := by
        by_contra hn
        push Not at hn
        exact hq ⟨(⟨q.2.val,by omega⟩,⟨q.1.val-q.2.val,by omega⟩),
          embedClock_recover hN q (by omega) (by omega)⟩
      rw [observe_birthArray_irrelevant hN z q hi,hz,sub_self,mul_zero]
    · intro q
      simp only [embedClock]
      rw [observe_birthArray_relevant hN z w hz q.1 q.2.val (Nat.le_of_lt_succ q.2.isLt)]
      have hp := finite_particle_eq z (embedClock hN q)
      have hv := (observe_eq_some_iff hN z w).1 hz q.1 q.2.val (Nat.le_of_lt_succ q.2.isLt)
      simp only [embedClock,clockSlot,Nat.add_sub_cancel_left] at hp
      rw [hv] at hp
      dsimp only [clockSlot,rate]
      rw [hp]

end InhomogeneousModels.HeightDualityBirthWindow
