module
public import DetStructures.Multilevel.StackDynamics
public import DetStructures.Uniformization.BoundsIndependence

/-! The actual square-array generator split into its old clocks and its new top clocks. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.Multilevel

                                                                                       
def clockGenerator (E : Environment) {n : ℕ} (a b : State n) : ℝ :=
  ∑ c : Fin n × Fin n, clockRate E a c * (delta (jump a c.1 c.2) b - delta a b)

theorem clockGenerator_eq (E : Environment) {n : ℕ} (a b : State n) :
    clockGenerator E a b = clockBound E n * (discreteStep E n a b - delta a b) :=
  (pushBlock_generator_eq E n a b).symm

theorem lower_clock_delta {n : ℕ} (a b : State n) (x z : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (hinter : Interlaces (lastRow a) x)
    (r i : Fin n) :
    delta (jump (stack a x) r.castSucc i.castSucc) (stack b z) -
        delta (stack a x) (stack b z) =
      (delta (jump a r i) b - delta a b) *
        delta (liftUpper (lastRow a) (lastRow b) x) z := by
  rw [jump_stack_lower a x ha hx hinter, delta_stack, delta_stack]
  have hin : delta (jump a r i) b * delta (liftUpper (lastRow a) (lastRow (jump a r i)) x) z =
      delta (jump a r i) b * delta (liftUpper (lastRow a) (lastRow b) x) z := by
    by_cases h : jump a r i = b
    · rw [h]
    · simp [delta, h]
  have hout : delta a b * delta x z =
      delta a b * delta (liftUpper (lastRow a) (lastRow b) x) z := by
    by_cases h : a = b
    · subst b
      rw [liftUpper_self]
    · simp [delta, h]
  rw [hin, hout, sub_mul]

theorem clockRate_stack_padding (E : Environment) {n : ℕ}
    (a : State n) (x : Row (n + 1)) (r : Fin n) :
    clockRate E (stack a x) (r.castSucc, Fin.last n) = 0 := by
  have h : ¬ (Fin.last n ≤ r.castSucc) := by
    intro h
    have := r.isLt
    change n ≤ r.val at h
    omega
  simp [clockRate, h]

theorem clockRate_stack_lower_all (E : Environment) {n : ℕ}
    (a : State n) (x : Row (n + 1)) (r i : Fin n) :
    clockRate E (stack a x) (r.castSucc, i.castSucc) = clockRate E a (r, i) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ n => exact clockRate_stack_lower E a x r i

theorem clockGenerator_stack (E : Environment) {n : ℕ}
    (a b : State n) (x z : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (hinter : Interlaces (lastRow a) x) :
    clockGenerator E (stack a x) (stack b z) =
      clockGenerator E a b * delta (liftUpper (lastRow a) (lastRow b) x) z +
      delta a b * ∑ j : Fin (n + 1), E.rate (x j) *
        (delta (TwoDynamics.upperBirth (lastRow a, x) j).2 z - delta x z) := by
  unfold clockGenerator
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlower :
      (∑ r : Fin n, ∑ i : Fin (n + 1), clockRate E (stack a x) (r.castSucc, i) *
        (delta (jump (stack a x) r.castSucc i) (stack b z) - delta (stack a x) (stack b z))) =
      (∑ c : Fin n × Fin n, clockRate E a c * (delta (jump a c.1 c.2) b - delta a b)) *
        delta (liftUpper (lastRow a) (lastRow b) x) z := by
    simp_rw [Fin.sum_univ_castSucc]
    simp only [clockRate_stack_padding, zero_mul, add_zero, clockRate_stack_lower_all,
      lower_clock_delta a b x z ha hx hinter]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlower]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [clockRate_stack_upper, jump_stack_upper a x ha hx hinter, delta_stack, delta_stack]
  ring

                                                                                        
theorem pushBlock_generator_stack (E : Environment) {n : ℕ}
    (a b : State n) (x z : Row (n + 1))
    (ha : Admissible a) (hx : StrictMono x) (hinter : Interlaces (lastRow a) x) :
    clockBound E (n + 1) *
        (discreteStep E (n + 1) (stack a x) (stack b z) - delta (stack a x) (stack b z)) =
      (clockBound E n * (discreteStep E n a b - delta a b)) *
        delta (liftUpper (lastRow a) (lastRow b) x) z +
      delta a b * ∑ j : Fin (n + 1), E.rate (x j) *
        (delta (TwoDynamics.upperBirth (lastRow a, x) j).2 z - delta x z) := by
  simpa only [clockGenerator_eq] using clockGenerator_stack E a b x z ha hx hinter

end DetStructures.Multilevel
