module

public import KM.BoundedAlternating
public import KM.DoobSemigroup
public import KM.GibbsState
public import KM.UniformizationClock

/-! Checked finite-depth base cases for Gibbs evolution.  The positive-depth
transfer from the alternating array generator to the Gibbs tower is a separate
obligation; no preservation or coupling assumption is used below. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.GibbsEvolution

/-- Literal singleton array, with its single active coordinate. -/
def singletonState (x : ℕ) : State 1 := fun _ _ => x

def singletonEquiv : ℕ ≃ State 1 where
  toFun := singletonState
  invFun := fun a => a 0 0
  left_inv := fun _ => rfl
  right_inv := by
    intro a
    funext i j
    simp only [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    rfl

@[simp] theorem singletonState_apply (x : ℕ) (i j : Fin 1) :
    singletonState x i j = x := rfl

@[simp] theorem entry_singleton (x : ℕ) : entry (singletonState x) 0 0 = x := rfl

@[simp] theorem singleton_admissible (x : ℕ) : Admissible (singletonState x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i hi
    have hl := l.isLt
    have hri : rowSize l.val = 1 := by unfold rowSize; omega
    have hii := i.isLt
    omega
  · intro l i j hij hj
    have hl := l.isLt
    unfold rowSize at hj
    omega
  · intro l hl hld
    omega

@[simp] theorem enabled_singleton_right (x : ℕ) :
    Enabled (singletonState x) 0 0 .right := by
  simp [Enabled, rowSize]

@[simp] theorem enabled_singleton_left (x : ℕ) :
    Enabled (singletonState x) 0 0 .left ↔ 0 < x := by
  simp [Enabled, rowSize, entry_singleton]

@[simp] theorem clockMove_singleton_right (x : ℕ) :
    clockMove (singletonState x) 0 0 .right = singletonState (x + 1) := by
  funext i j
  simp only [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [clockMove, propagatedRows, attemptedRow, movedPosition, rowSize, singletonState,
    entry, Enabled]

@[simp] theorem clockMove_singleton_left (x : ℕ) :
    clockMove (singletonState x) 0 0 .left = singletonState (x - 1) := by
  by_cases hx : 0 < x
  · funext i j
    simp only [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [clockMove, propagatedRows, attemptedRow, movedPosition, rowSize, singletonState,
      entry, Enabled, hx]
  · have he : x = 0 := by omega
    subst x
    simp [clockMove, enabled_singleton_left]

private theorem sum_direction (f : Direction → ℝ) :
    (∑ q : Direction, f q) = f .right + f .left := by
  change (∑ q ∈ ({Direction.right, Direction.left} : Finset Direction), f q) = _
  simp

private theorem sum_clock_one (f : Clock 1 → ℝ) :
    (∑ c : Clock 1, f c) = f (0, 0, .right) + f (0, 0, .left) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
  exact sum_direction _

@[simp] theorem clockRate_singleton_right (E : BoundedPaths.Environment) (x : ℕ) :
    clockRate E.rates (singletonState x) (0, 0, .right) = E.rates.birth x := by
  simp [clockRate, rowSize, Level.ofHeight, Level.isDual, activeRates]

@[simp] theorem clockRate_singleton_left (E : BoundedPaths.Environment) (x : ℕ) :
    clockRate E.rates (singletonState x) (0, 0, .left) = E.rates.death x := by
  simp [clockRate, rowSize, Level.ofHeight, Level.isDual, activeRates]

@[simp] theorem clock_one (E : BoundedPaths.Environment) :
    BoundedAlternating.clock E 1 = 3 * E.clock := by
  have hd : Fintype.card Direction = 2 := by decide
  unfold BoundedAlternating.clock
  simp only [Clock, Fintype.card_prod, Fintype.card_fin, hd, one_mul, Nat.cast_ofNat]
  norm_num

/-- The original one-particle holding matrix restricted to its live sites. -/
def singletonHolding (E : BoundedPaths.Environment) (x y : ℕ) : ℝ :=
  BoundedPaths.holding E false (some x) (some y)

theorem singletonHolding_countingProbability (E : BoundedPaths.Environment) (x : ℕ) :
    DetStructures.CountingProbability (singletonHolding E x) := by
  have h := BoundedPaths.holding_hasSum E false (some x)
  have hs : HasSum (singletonHolding E x) 1 := by
    apply ((show Function.Injective (@some ℕ) from fun _ _ h => Option.some.inj h).hasSum_iff ?_).mpr h
    intro z hz
    cases z with
    | none => exact BoundedPaths.holding_original_to_cemetery E x
    | some n => exact False.elim (hz ⟨n, rfl⟩)
  exact ⟨fun y => BoundedPaths.holding_nonneg E false (some x) (some y), hs.summable,
    hs.tsum_eq⟩

private theorem atom_singleton (x y : ℕ) (r : ℝ) :
    BoundedAlternating.atom (singletonState x) r (singletonState y) =
      BoundedPaths.atom (some x) r (some y) := by
  change (if singletonEquiv y = singletonEquiv x then r else 0) =
    (if some y = some x then r else 0)
  simp only [singletonEquiv.injective.eq_iff, Option.some.injEq]

theorem holding_singleton (E : BoundedPaths.Environment) (x y : ℕ) :
    BoundedAlternating.holding E (singletonState x) (singletonState y) =
      UniformizationClock.lazify (1 / 3) (singletonHolding E) x y := by
  simp only [BoundedAlternating.holding, singleton_admissible, ite_true, sum_clock_one,
    clockMove_singleton_right, clockMove_singleton_left,
    clockRate_singleton_right, clockRate_singleton_left, clock_one,
    BoundedAlternating.totalRate, sum_clock_one]
  simp only [atom_singleton,
    singletonHolding, UniformizationClock.lazify, BoundedPaths.holding,
    BoundedPaths.birthRate, BoundedPaths.deathRate, Bool.false_eq_true, ite_false,
    BoundedPaths.atom, DetStructures.delta, Option.some.injEq]
  cases x with
  | zero =>
    simp only [Nat.cast_zero, BoundedPaths.original_death_zero]
    simp only [zero_div, add_zero, BoundedPaths.down, Option.some_ne_none,
      ite_false, Nat.zero_add, Nat.zero_sub]
    split_ifs <;> first | omega | (field_simp [E.clock_pos.ne']; ring)
  | succ x =>
    simp only [BoundedPaths.down, Nat.add_sub_cancel, Option.some.injEq]
    split_ifs <;> first | omega | (field_simp [E.clock_pos.ne']; ring)

/-- The live original clock never reaches the cemetery, so restriction of
all its powers is exact, including at zero. -/
theorem matrixPower_singletonHolding (E : BoundedPaths.Environment) (k x y : ℕ) :
    DetStructures.matrixPower (BoundedPaths.holding E false) k (some x) (some y) =
      DetStructures.matrixPower (singletonHolding E) k x y := by
  induction k generalizing x with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta]
  | succ k ih =>
    simp only [DetStructures.matrixPower]
    have hinj : Function.Injective (@some ℕ) := fun _ _ h => Option.some.inj h
    rw [← hinj.tsum_eq (by
      intro z hz
      cases z with
      | none =>
        exact False.elim (hz (by simp [BoundedPaths.holding_original_to_cemetery]))
      | some n => exact ⟨n, rfl⟩)]
    apply tsum_congr
    intro z
    rw [ih]
    rfl

/-- At depth one the exact alternating clock kernel is the actual original
birth--death kernel, including reflection at zero and arbitrary live starts. -/
theorem kernel_singleton (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x y : ℕ) :
    BoundedAlternating.kernel E 1 t (singletonState x) (singletonState y) =
      BoundedPaths.kernel E false t (some x) (some y) := by
  have he : BoundedAlternating.kernel E 1 t (singletonState x) (singletonState y) =
      DetStructures.poissonEvolution (BoundedAlternating.clock E 1)
        (UniformizationClock.lazify (1 / 3) (singletonHolding E)) t x y := by
    unfold BoundedAlternating.kernel DetStructures.poissonEvolution
    congr 1
    apply tsum_congr
    intro k
    congr 1
    rw [show singletonState x = singletonEquiv x from rfl,
      show singletonState y = singletonEquiv y from rfl,
      FiniteBoxComparison.matrixPower_equiv]
    congr 1
    funext u v
    exact holding_singleton E u v
  rw [he, clock_one]
  have hc := UniformizationClock.natural_clock_thinning
    (singletonHolding_countingProbability E) E.clock E.clock_pos.le 2 t ht x y
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] at hc
  rw [hc]
  unfold BoundedPaths.kernel DetStructures.poissonEvolution
  congr 1
  apply tsum_congr
  intro k
  rw [matrixPower_singletonHolding]

/-- The literal one-coordinate chamber used by the source KM determinant. -/
def singletonChamber (E : BoundedPaths.Environment) (x : ℕ) :
    Chamber E.rates.lattice 1 := LinkIntertwining.oneChamber (BoundedPaths.liveSite E x)

/-- The first original Doob transform has h=1 and is the same checked
birth--death kernel, without spectral hypotheses. -/
theorem original_zero_eq_kernel (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    DoobTransform.original E.rates E.halfLine 0 t (singletonChamber E x)
      (singletonChamber E y) = BoundedPaths.kernel E false t (some x) (some y) := by
  simp only [DoobTransform.original, DoobTransform.scale, RecursiveHarmonic.original_zero,
    mul_one, div_one, LinkIntertwining.kmDet_one]
  exact FiniteBoxComparison.transition_eq_kernel E false t ht x y

/-- Concrete Gibbs-evolution base case at the level of the actual state and
actual Doob chamber row. There is only one row at this depth. -/
theorem kernel_singleton_eq_original (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    BoundedAlternating.kernel E 1 t (singletonState x) (singletonState y) =
      DoobTransform.original E.rates E.halfLine 0 t (singletonChamber E x)
        (singletonChamber E y) :=
  (kernel_singleton E t ht x y).trans (original_zero_eq_kernel E t ht x y).symm

/-- The actual original Doob row, packaged as a probability mass function.
Its mass is literally `ofReal` of the checked stochastic KM h-transform. -/
def originalTopPMF (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice (n + 1)) : PMF (Chamber E.rates.lattice (n + 1)) :=
  ⟨fun y => ENNReal.ofReal (DoobTransform.original E.rates E.halfLine n t x y), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (DoobTransform.original_nonneg E n t ht x)
      (DoobTransform.original_hasSum E n t ht x).summable,
      (DoobTransform.original_hasSum E n t ht x).tsum_eq, ENNReal.ofReal_one]⟩

@[simp] theorem originalTopPMF_apply (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice (n + 1)) :
    originalTopPMF E n t ht x y =
      ENNReal.ofReal (DoobTransform.original E.rates E.halfLine n t x y) := rfl

@[simp] theorem originalState_singletonChamber (E : BoundedPaths.Environment) (x : ℕ) :
    GibbsState.originalState E.rates E.halfLine 0 (singletonChamber E x) =
      singletonState x := by
  funext l i
  rw [GibbsState.originalState_zero_apply]
  simp [singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite, singletonState]

@[simp] theorem singletonState_packed : singletonState 0 = packed 1 := by
  funext l i
  fin_cases l
  fin_cases i
  rfl

/-- Literal packed Gibbs evolution at depth one: the actual alternating
clock law equals the actual state-realized Gibbs PMF with actual Doob top.
No spectral input, preservation premise or coupling premise occurs. -/
theorem packed_originalStateLaw_zero (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (a : State 1) :
    BoundedAlternating.kernel E 1 t (packed 1) a =
      (GibbsState.originalStateLaw E.positive E.halfLine 0
        (originalTopPMF E 0 t ht (singletonChamber E 0)) a).toReal := by
  obtain ⟨y, rfl⟩ := singletonEquiv.surjective a
  rw [show singletonEquiv y = singletonState y from rfl, ← singletonState_packed,
    kernel_singleton_eq_original E t ht 0 y]
  have h := GibbsState.originalStateLaw_apply E.positive E.halfLine 0
    (originalTopPMF E 0 t ht (singletonChamber E 0)) (singletonChamber E y)
  rw [originalState_singletonChamber] at h
  rw [h]
  simp only [GibbsTower.originalTop, GibbsTower.originalWeight, mul_one,
    originalTopPMF_apply]
  exact (ENNReal.toReal_ofReal (DoobTransform.original_nonneg E 0 t ht _ _)).symm

#print axioms packed_originalStateLaw_zero
#print axioms kernel_singleton
#print axioms kernel_singleton_eq_original

end KM.GibbsEvolution
