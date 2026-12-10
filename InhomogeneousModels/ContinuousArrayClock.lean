module

public import InhomogeneousModels.ContinuousArrayAdapter
public import DetStructures.Uniformization.BoundsIndependence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace InhomogeneousModels

                                                                                
def squareStep (a : Rates) (N : ℕ) (c : ℝ)
    (x y : DetStructures.State N) : ℝ :=
  (1 - (∑ q : Fin N × Fin N, DetStructures.clockRate a.toDetEnvironment x q) / c) *
      DetStructures.delta x y +
    ∑ q : Fin N × Fin N, DetStructures.clockRate a.toDetEnvironment x q / c *
      DetStructures.delta (DetStructures.jump x q.1 q.2) y

private theorem squareStep_eq_zero_of_not_le (a : Rates) (N : ℕ) (c : ℝ)
    (x y : DetStructures.State N) (hxy : ¬x ≤ y) : squareStep a N c x y = 0 := by
  have hne : x ≠ y := by rintro rfl; exact hxy le_rfl
  have hj (q : Fin N × Fin N) : DetStructures.jump x q.1 q.2 ≠ y := by
    intro h
    exact hxy (h ▸ DetStructures.le_jump x q.1 q.2)
  simp [squareStep, DetStructures.delta, hne, hj]

private def squareStepMatrix (a : Rates) (N B : ℕ) (c : ℝ) :
    Matrix (DetStructures.FiniteBox N B) (DetStructures.FiniteBox N B) ℝ :=
  fun x y => squareStep a N c (DetStructures.unbox x) (DetStructures.unbox y)

private theorem squareStep_matrixPower_eq_finite (a : Rates) (N B n : ℕ) (c : ℝ)
    (x y : DetStructures.FiniteBox N B) :
    DetStructures.matrixPower (squareStep a N c) n (DetStructures.unbox x) (DetStructures.unbox y) =
      (squareStepMatrix a N B c ^ n) x y := by
  induction n generalizing x with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta, Matrix.one_apply,
      (DetStructures.unbox_injective N B).eq_iff]
  | succ n ih =>
    rw [DetStructures.matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : DetStructures.State N) (hz : z ∉ Set.range (@DetStructures.unbox N B)) :
        squareStep a N c (DetStructures.unbox x) z *
          DetStructures.matrixPower (squareStep a N c) n z (DetStructures.unbox y) = 0 := by
      rw [DetStructures.matrixPower_eq_zero_of_not_le (squareStep_eq_zero_of_not_le a N c)
        n z (DetStructures.unbox y) (DetStructures.not_le_unbox_of_not_mem_range z y hz), mul_zero]
    have hs := ((DetStructures.unbox_injective N B).hasSum_iff hz).mp (hasSum_fintype
      (fun z : DetStructures.FiniteBox N B => squareStep a N c (DetStructures.unbox x)
        (DetStructures.unbox z) * DetStructures.matrixPower (squareStep a N c) n
          (DetStructures.unbox z) (DetStructures.unbox y)))
    change (∑' z : DetStructures.State N, squareStep a N c (DetStructures.unbox x) z *
      DetStructures.matrixPower (squareStep a N c) n z (DetStructures.unbox y)) =
      ∑ z : DetStructures.FiniteBox N B, squareStep a N c (DetStructures.unbox x)
        (DetStructures.unbox z) * (squareStepMatrix a N B c ^ n) z y
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]

private theorem squareStep_generator (a : Rates) (N : ℕ) (c : ℝ) (hc : c ≠ 0)
    (x y : DetStructures.State N) :
    c * (squareStep a N c x y - DetStructures.delta x y) =
      ∑ q : Fin N × Fin N, DetStructures.clockRate a.toDetEnvironment x q *
        (DetStructures.delta (DetStructures.jump x q.1 q.2) y - DetStructures.delta x y) := by
  unfold squareStep
  have hcancel : c * (∑ q : Fin N × Fin N,
      DetStructures.clockRate a.toDetEnvironment x q / c *
        DetStructures.delta (DetStructures.jump x q.1 q.2) y) =
      ∑ q : Fin N × Fin N, DetStructures.clockRate a.toDetEnvironment x q *
        DetStructures.delta (DetStructures.jump x q.1 q.2) y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    field_simp
  have hhold : c * ((1 - (∑ q : Fin N × Fin N,
      DetStructures.clockRate a.toDetEnvironment x q) / c) * DetStructures.delta x y -
      DetStructures.delta x y) =
      -(∑ q : Fin N × Fin N, DetStructures.clockRate a.toDetEnvironment x q) *
        DetStructures.delta x y := by
    field_simp
    ring
  rw [add_sub_right_comm, mul_add, hhold, hcancel]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Auxiliary clock independence for the square process, at every real time.
The finite box argument identifies both Poisson series with one matrix exponential. -/
theorem squareStep_poisson_eq_pushBlock (a : Rates) (N : ℕ) (c : ℝ) (hc : c ≠ 0)
    (t : ℝ) (x y : DetStructures.State N) :
    DetStructures.poissonEvolution c (squareStep a N c) t x y =
      DetStructures.pushBlock a.toDetEnvironment N t x y := by
  obtain ⟨B, x', y', rfl, rfl⟩ := DetStructures.exists_common_finiteBox x y
  rw [DetStructures.poissonEvolution_eq_finitePoissonFlow c (squareStep a N c)
      (squareStepMatrix a N B c) DetStructures.unbox
      (fun n => squareStep_matrixPower_eq_finite a N B n c),
    DetStructures.pushBlock_eq_finitePoissonFlow,
    DetStructures.finitePoissonFlow_eq_exp_generator,
    DetStructures.finitePoissonFlow_eq_exp_generator]
  have hgen : c • (squareStepMatrix a N B c - 1) =
      DetStructures.clockBound a.toDetEnvironment N •
        (DetStructures.pushBlockStepMatrix a.toDetEnvironment N B - 1) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      squareStepMatrix, DetStructures.pushBlockStepMatrix]
    have hdelta : DetStructures.delta (DetStructures.unbox i) (DetStructures.unbox j) =
        if i = j then 1 else 0 := by
      simp only [DetStructures.delta, (DetStructures.unbox_injective N B).eq_iff]
    rw [← hdelta, squareStep_generator a N c hc, DetStructures.pushBlock_generator_eq]
  rw [hgen]

private def slotSquare {N : ℕ} (q : Slot N) : Fin N × Fin N := (q.1, detClockIndex q)

private theorem slotSquare_injective (N : ℕ) : Function.Injective (@slotSquare N) := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  have hnm : n = m := congrArg Prod.fst h
  subst m
  have hij : i = j := Fin.ext (congrArg (fun q : Fin N × Fin N => q.2.val) h)
  subst j
  rfl

private theorem slotSquare_range_iff {N : ℕ} (q : Fin N × Fin N) :
    q ∈ Set.range (@slotSquare N) ↔ q.2 ≤ q.1 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact Nat.le_of_lt_succ r.2.isLt
  · intro h
    refine ⟨⟨q.1, ⟨q.2.val, Nat.lt_succ_of_le h⟩⟩, ?_⟩
    rfl

private theorem sum_square_active {N : ℕ} (f : Fin N × Fin N → ℝ)
    (hf : ∀ q, ¬q.2 ≤ q.1 → f q = 0) :
    (∑ q : Fin N × Fin N, f q) = ∑ q : Slot N, f (slotSquare q) := by
  symm
  exact Fintype.sum_of_injective slotSquare (slotSquare_injective N) _ _
    (fun q hq => hf q (by simpa only [slotSquare_range_iff] using hq)) (fun _ => rfl)

private theorem clockRate_slot {N : ℕ} (a : Rates) (x : Array N) (q : Slot N) :
    DetStructures.clockRate a.toDetEnvironment (toDetState x.val) (slotSquare q) =
      a.atSite (x.val q.1 q.2) := by
  have hq : detClockIndex q ≤ q.1 := Nat.le_of_lt_succ q.2.isLt
  simp only [slotSquare, DetStructures.clockRate, hq, ite_true, Rates.toDetEnvironment]
  congr 1
  simp [toDetState, detClockIndex, q.2.isLt]

private theorem toDetArray_injective (N : ℕ) :
    Function.Injective (fun x : Array N => toDetState x.val) := by
  intro x y h
  exact Subtype.ext (toDetState_injective h)

/-- One embedded attempt agrees after reindexing the active square clocks by triangular slots. -/
theorem arrayHolding_eq_squareStep (a : Rates) (N : ℕ) (x y : Array N) :
    arrayHolding a x y =
      squareStep a N (arrayClock a N) (toDetState x.val) (toDetState y.val) := by
  have hsum : (∑ q : Fin N × Fin N,
      DetStructures.clockRate a.toDetEnvironment (toDetState x.val) q) =
      ∑ q : Slot N, a.atSite (x.val q.1 q.2) := by
    rw [sum_square_active _ (fun q hq => by simp [DetStructures.clockRate, hq])]
    simp only [clockRate_slot]
  have hdelta : DetStructures.delta (toDetState x.val) (toDetState y.val) = (delta x y : ℝ) := by
    simp only [DetStructures.delta, delta, (toDetArray_injective N).eq_iff]
  have hjumps : (∑ q : Fin N × Fin N,
      DetStructures.clockRate a.toDetEnvironment (toDetState x.val) q / arrayClock a N *
        DetStructures.delta (DetStructures.jump (toDetState x.val) q.1 q.2) (toDetState y.val)) =
      ∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N *
        (delta (birthUpdate x.val q) y.val : ℝ) := by
    rw [sum_square_active _ (fun q hq => by simp [DetStructures.clockRate, hq])]
    apply Finset.sum_congr rfl
    intro q _
    rw [clockRate_slot]
    change _ * DetStructures.delta
      (DetStructures.jump (toDetState x.val) q.1 (detClockIndex q)) (toDetState y.val) = _
    rw [← toDetState_birthUpdate]
    simp only [DetStructures.delta, delta, toDetState_injective.eq_iff]
  unfold arrayHolding squareStep
  rw [hsum, hjumps, hdelta, Finset.sum_div]

private theorem squareStep_support_legal (a : Rates) (N : ℕ) (c : ℝ) (x : Array N)
    (y : DetStructures.State N) (hy : y ∉ Set.range (fun z : Array N => toDetState z.val)) :
    squareStep a N c (toDetState x.val) y = 0 := by
  have hbad : ¬DetStructures.Admissible y := by
    intro hy'
    exact hy ⟨⟨fromDetState y, fromDetState_legal hy'⟩, toDetState_fromDetState hy'⟩
  have hne : toDetState x.val ≠ y := by
    intro he
    exact hbad (he ▸ toDetState_admissible x.property)
  have hj (q : Fin N × Fin N) : DetStructures.jump (toDetState x.val) q.1 q.2 ≠ y := by
    intro he
    exact hbad (he ▸ DetStructures.jump_admissible _ (toDetState_admissible x.property) _ _)
  simp [squareStep, DetStructures.delta, hne, hj]

private theorem arrayHolding_power_eq (a : Rates) (N n : ℕ) (x y : Array N) :
    DetStructures.matrixPower (arrayHolding a) n x y =
      DetStructures.matrixPower (squareStep a N (arrayClock a N)) n
        (toDetState x.val) (toDetState y.val) := by
  induction n generalizing x with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta, (toDetArray_injective N).eq_iff]
  | succ n ih =>
    rw [DetStructures.matrixPower, DetStructures.matrixPower]
    calc
      _ = ∑' z : Array N, squareStep a N (arrayClock a N) (toDetState x.val) (toDetState z.val) *
          DetStructures.matrixPower (squareStep a N (arrayClock a N)) n
            (toDetState z.val) (toDetState y.val) := by
        apply tsum_congr
        intro z
        rw [arrayHolding_eq_squareStep, ih]
      _ = _ := (toDetArray_injective N).tsum_eq
        (f := fun z : DetStructures.State N =>
          squareStep a N (arrayClock a N) (toDetState x.val) z *
            DetStructures.matrixPower (squareStep a N (arrayClock a N)) n z (toDetState y.val)) (by
        intro z hz
        by_contra hnot
        exact hz (by
          dsimp only
          rw [squareStep_support_legal a N (arrayClock a N) x z hnot, zero_mul]))

private theorem kernelPower_eq_matrixPower {S : Type*} [DecidableEq S]
    (q : S → S → ℝ) (n : ℕ) (x y : S) : kernelPower q n x y = DetStructures.matrixPower q n x y := by
  induction n generalizing x with
  | zero =>
    simp only [kernelPower, DetStructures.matrixPower, delta, DetStructures.delta]
    split_ifs <;> rfl
  | succ n ih => simp only [kernelPower, compose, DetStructures.matrixPower, ih]

                                                                          
                                                                                           
theorem arrayBirth_eq_pushBlock (a : Rates) (N : ℕ) (t : ℝ) (x y : Array N) :
    arrayBirth a t x y =
      DetStructures.pushBlock a.toDetEnvironment N t (toDetState x.val) (toDetState y.val) := by
  have hc : arrayClock a N ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).ne'
  rw [← squareStep_poisson_eq_pushBlock a N (arrayClock a N) hc]
  rw [DetStructures.poissonEvolution_eq_tsum_weights]
  unfold arrayBirth uniformized
  apply tsum_congr
  intro n
  rw [kernelPower_eq_matrixPower, arrayHolding_power_eq a N n]
  ring

end InhomogeneousModels
