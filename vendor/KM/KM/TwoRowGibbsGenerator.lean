module

public import KM.GibbsEvolution

                                                                     
                                                                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.TwoRowGibbsGenerator
open GibbsEvolution

private theorem sum_direction (f : Direction → ℝ) :
    (∑ q : Direction, f q) = f .right + f .left := by
  change (∑ q ∈ ({Direction.right, Direction.left} : Finset Direction), f q) = _
  simp

/-- Two singleton rows, with all dummy coordinates literally zero. -/
def twoRowState (x y : ℕ) : State 2 :=
  fun l i => if i.val = 0 then if l.val = 0 then x else y else 0

@[simp] theorem twoRowState_zero (x y : ℕ) : twoRowState x y 0 0 = x := rfl
@[simp] theorem twoRowState_one (x y : ℕ) : twoRowState x y 1 0 = y := rfl

@[simp] theorem entry_twoRow_zero (x y : ℕ) : entry (twoRowState x y) 0 0 = x := rfl
@[simp] theorem entry_twoRow_one (x y : ℕ) : entry (twoRowState x y) 1 0 = y := rfl

@[simp] theorem twoRowState_admissible (x y : ℕ) :
    Admissible (twoRowState x y) ↔ x ≤ y := by
  constructor
  · intro h
    exact (h.2.2 1 (by omega) (by omega) 0 (by simp [rowSize])).1
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro l i hi
      fin_cases l <;> fin_cases i <;> simp_all [rowSize, twoRowState]
    · intro l i j hij hj
      fin_cases l <;> simp only [rowSize] at hj <;> omega
    · intro l hl hld
      have he : l = 1 := by omega
      subst l
      simp only [Adjacent, Nat.reduceMod, ite_true, rowSize, Nat.reduceDiv, zero_add,
        Nat.reduceSub, Nat.lt_one_iff]
      intro i hi
      subst i
      exact ⟨h, by omega⟩

@[simp] theorem twoRowState_packed : twoRowState 0 0 = packed 2 := by
  funext l i
  fin_cases l <;> fin_cases i <;> rfl

@[simp] theorem twoRowState_inj (x y u v : ℕ) :
    twoRowState x y = twoRowState u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨congrArg (fun a : State 2 => a 0 0) h,
      congrArg (fun a : State 2 => a 1 0) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem clockMove_twoRow_bottom_right (x y : ℕ) :
    clockMove (twoRowState x y) 0 0 .right = twoRowState (x + 1) (max (x + 1) y) := by
  funext l i
  fin_cases l <;> fin_cases i <;>
    simp [clockMove, Enabled, propagatedRows, repairRow, attemptedRow, movedPosition,
      rowSize, twoRowState, entry]

theorem clockMove_twoRow_bottom_left (x y : ℕ) (hxy : x ≤ y) :
    clockMove (twoRowState x y) 0 0 .left = twoRowState (x - 1) y := by
  by_cases hx : 0 < x
  · funext l i
    fin_cases l <;> fin_cases i <;>
      simp [clockMove, Enabled, propagatedRows, repairRow, attemptedRow, movedPosition,
        rowSize, twoRowState, entry, hx, max_eq_right (show x - 1 ≤ y by omega)]
  · have he : x = 0 := by omega
    subst x
    simp [clockMove, Enabled, entry, twoRowState, rowSize]

theorem clockMove_twoRow_top_right (x y : ℕ) (hxy : x ≤ y) :
    clockMove (twoRowState x y) 1 0 .right = twoRowState x (y + 1) := by
  have hxy' : x ≤ y + 1 := by omega
  funext l i
  fin_cases l <;> fin_cases i <;>
    simp [clockMove, Enabled, propagatedRows, attemptedRow, movedPosition,
      Adjacent, rowSize, twoRowState, entry, hxy']

theorem clockMove_twoRow_top_left (x y : ℕ) :
    clockMove (twoRowState x y) 1 0 .left =
      if x < y then twoRowState x (y - 1) else twoRowState x y := by
  by_cases hxy : x < y
  · have hy : 0 < y := by omega
    have hxy' : x ≤ y - 1 := by omega
    funext l i
    fin_cases l <;> fin_cases i <;>
      simp [clockMove, Enabled, propagatedRows, attemptedRow, movedPosition,
        Adjacent, rowSize, twoRowState, entry, hxy, hy, hxy']
  · have hn : ¬ (0 < y ∧ x ≤ y - 1) := by omega
    simp [clockMove, Enabled, Adjacent, rowSize, entry, twoRowState, attemptedRow,
      movedPosition, hn, hxy]

/-- The complete actual depth-two generator, including the diagonal,
reflection, the bottom-right push and the top-left blocked clock. -/
theorem generator_twoRow (E : BoundedPaths.Environment) (x y : ℕ) (hxy : x ≤ y)
    (b : State 2) :
    arrayGenerator E.rates 2 (twoRowState x y) b =
      E.rates.birth x *
        (DetStructures.delta (twoRowState (x + 1) (max (x + 1) y)) b -
          DetStructures.delta (twoRowState x y) b) +
      E.rates.death x *
        (DetStructures.delta (twoRowState (x - 1) y) b -
          DetStructures.delta (twoRowState x y) b) +
      E.rates.death ((y : ℤ) + 1) *
        (DetStructures.delta (twoRowState x (y + 1)) b -
          DetStructures.delta (twoRowState x y) b) +
      (if x < y then E.rates.birth y *
        (DetStructures.delta (twoRowState x (y - 1)) b -
          DetStructures.delta (twoRowState x y) b) else 0) := by
  rw [← BoundedAlternating.clockGenerator_eq_arrayGenerator]
  simp only [BoundedAlternating.clockGenerator, twoRowState_admissible, hxy, ite_true]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    sum_direction, add_zero]
  simp only [show (0 : Fin 1).succ = (1 : Fin 2) from rfl,
    clockRate, Fin.val_zero, Fin.val_one, rowSize, Nat.reduceDiv, zero_add,
    Nat.reduceLT, ite_true, ite_false, Level.ofHeight, Nat.reduceMod,
    Level.isDual, activeRates, dualRates, twoRowState_zero, twoRowState_one,
    clockMove_twoRow_bottom_right, clockMove_twoRow_bottom_left x y hxy,
    clockMove_twoRow_top_right x y hxy, clockMove_twoRow_top_left, zero_mul]
  by_cases h : x < y
  · simp only [h, ite_true]
    simp only [Bool.false_eq_true, Nat.one_ne_zero, ite_false, ite_true]
    ring
  · simp [h]


/-- Finite detailed balance cancels every internal bottom-row flux. -/
theorem weighted_birth_death_telescope {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (g : ℕ → ℝ) (k : ℕ) :
    (∑ u ∈ Finset.range (k + 1), weight R u *
      (R.birth u * (g (u + 1) - g u) + R.death u * (g (u - 1) - g u))) =
      weight R k * R.birth k * (g (k + 1) - g k) := by
  induction k with
  | zero => simp [hR.2.2 hL]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hb := hR.weight_detailed_balance (x := (k : ℤ)) (Or.inr (Int.natCast_nonneg k))
    simp only [Nat.cast_add, Nat.cast_one] at *
    rw [show (k + 1 : ℕ) - 1 = k by omega]
    simp only [mul_add, ← mul_assoc]
    rw [← hb]
    ring

/-- All bottom clocks averaged with the literal reversible weights leave
only their top boundary push. No stochastic preservation is assumed. -/
theorem weighted_bottom_push {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (f : ℕ → ℕ → ℝ) (y : ℕ) :
    (∑ u ∈ Finset.range (y + 1), weight R u *
      (R.birth u * (f (u + 1) (max (u + 1) y) - f u y) +
        R.death u * (f (u - 1) y - f u y))) =
      weight R y * R.birth y * (f (y + 1) (y + 1) - f y y) := by
  have he (u : ℕ) (hu : u ∈ Finset.range y) : max (u + 1) y = y := by
    exact max_eq_right (by have := Finset.mem_range.mp hu; omega)
  cases y with
  | zero => simp [hR.2.2 hL]
  | succ y =>
    rw [Finset.sum_range_succ]
    have hs : (∑ u ∈ Finset.range (y + 1), weight R u *
        (R.birth u * (f (u + 1) (max (u + 1) (y + 1)) - f u (y + 1)) +
          R.death u * (f (u - 1) (y + 1) - f u (y + 1)))) =
        weight R y * R.birth y * (f (y + 1) (y + 1) - f y (y + 1)) := by
      convert weighted_birth_death_telescope hR hL (fun u => f u (y + 1)) y using 1
      apply Finset.sum_congr rfl
      intro u hu
      rw [he u hu]
    rw [hs]
    have hb := hR.weight_detailed_balance (x := (y : ℤ)) (Or.inr (Int.natCast_nonneg y))
    simp only [max_eq_left (show y + 1 ≤ y + 1 + 1 by omega),
      show y + 1 - 1 = y by omega, Nat.cast_add, Nat.cast_one]
    simp only [mul_add, ← mul_assoc]
    rw [← hb]
    ring

/-- Finite unnormalized Gibbs fibre, applied to an arbitrary array test. -/
def fibre (R : Rates) (y : ℕ) (f : State 2 → ℝ) : ℝ :=
  ∑ u ∈ Finset.range (y + 1), weight R u * f (twoRowState u y)

/-- Exact weighted generator transfer before h-normalization. The lower
wall, pushed birth, blocked top death, and diagonal are all included. -/
theorem weighted_generator_fibre (E : BoundedPaths.Environment) (y : ℕ)
    (b : State 2) :
    (∑ u ∈ Finset.range (y + 1), weight E.rates u *
      arrayGenerator E.rates 2 (twoRowState u y) b) =
      E.rates.death ((y : ℤ) + 1) * fibre E.rates (y + 1)
          (fun a => DetStructures.delta a b) +
        E.rates.birth y * (∑ u ∈ Finset.range y, weight E.rates u *
          DetStructures.delta (twoRowState u (y - 1)) b) -
        (E.rates.death ((y : ℤ) + 1) + E.rates.birth y) *
          fibre E.rates y (fun a => DetStructures.delta a b) := by
  let f : ℕ → ℕ → ℝ := fun u v => DetStructures.delta (twoRowState u v) b
  have he : (∑ u ∈ Finset.range (y + 1), weight E.rates u *
      arrayGenerator E.rates 2 (twoRowState u y) b) =
      (∑ u ∈ Finset.range (y + 1), weight E.rates u *
        (E.rates.birth u * (f (u + 1) (max (u + 1) y) - f u y) +
          E.rates.death u * (f (u - 1) y - f u y))) +
      E.rates.death ((y : ℤ) + 1) *
        ((∑ u ∈ Finset.range (y + 1), weight E.rates u * f u (y + 1)) -
          (∑ u ∈ Finset.range (y + 1), weight E.rates u * f u y)) +
      E.rates.birth y *
        ((∑ u ∈ Finset.range y, weight E.rates u * f u (y - 1)) -
          (∑ u ∈ Finset.range y, weight E.rates u * f u y)) := by
    have ht : (∑ u ∈ Finset.range (y + 1), weight E.rates u *
        (if u < y then E.rates.birth y * (f u (y - 1) - f u y) else 0)) =
        E.rates.birth y *
          ((∑ u ∈ Finset.range y, weight E.rates u * f u (y - 1)) -
            (∑ u ∈ Finset.range y, weight E.rates u * f u y)) := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
      calc
        _ = ∑ u ∈ Finset.range y,
            E.rates.birth y * (weight E.rates u * f u (y - 1) - weight E.rates u * f u y) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [ite_eq_left (Finset.mem_range.mp hu)]
          ring
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    calc
      _ = (∑ u ∈ Finset.range (y + 1), weight E.rates u *
          (E.rates.birth u * (f (u + 1) (max (u + 1) y) - f u y) +
            E.rates.death u * (f (u - 1) y - f u y))) +
          (∑ u ∈ Finset.range (y + 1), weight E.rates u *
            (E.rates.death ((y : ℤ) + 1) * (f u (y + 1) - f u y))) +
          (∑ u ∈ Finset.range (y + 1), weight E.rates u *
            (if u < y then E.rates.birth y * (f u (y - 1) - f u y) else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u hu
        rw [generator_twoRow E u y (by have := Finset.mem_range.mp hu; omega)]
        dsimp only [f]
        ring
      _ = _ := by
        rw [ht]
        congr 1
        congr 1
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        ring
  rw [he, weighted_bottom_push E.positive E.halfLine]
  have hb := E.positive.weight_detailed_balance (x := (y : ℤ)) (Or.inr (Int.natCast_nonneg y))
  unfold fibre
  change _ = E.rates.death ((y : ℤ) + 1) *
      (∑ u ∈ Finset.range (y + 1 + 1), weight E.rates u * f u (y + 1)) +
    E.rates.birth y * (∑ u ∈ Finset.range y, weight E.rates u * f u (y - 1)) -
      (E.rates.death ((y : ℤ) + 1) + E.rates.birth y) *
        (∑ u ∈ Finset.range (y + 1), weight E.rates u * f u y)
  rw [Finset.sum_range_succ (n := y + 1) (f := fun u => weight E.rates u * f u (y + 1))]
  rw [Finset.sum_range_succ (n := y) (f := fun u => weight E.rates u * f u y)]
  simp only [Nat.cast_add, Nat.cast_one]
  have hb' := congrArg (fun r : ℝ => r * f (y + 1) (y + 1)) hb
  nlinarith only [hb']

@[simp] theorem fibre_delta_twoRow (R : Rates) (y z w : ℕ) :
    fibre R y (fun a => DetStructures.delta a (twoRowState z w)) =
      if y = w ∧ z ≤ y then weight R z else 0 := by
  by_cases hyw : y = w
  · subst w
    simp [fibre, DetStructures.delta, twoRowState_inj, mul_ite, eq_comm]
  · simp [fibre, DetStructures.delta, twoRowState_inj, hyw]

private theorem range_delta_twoRow (R : Rates) (y z w : ℕ) :
    (∑ u ∈ Finset.range y, weight R u * DetStructures.delta (twoRowState u (y - 1))
      (twoRowState z w)) = if y - 1 = w ∧ z < y then weight R z else 0 := by
  by_cases hyw : y - 1 = w
  · subst w
    simp [DetStructures.delta, twoRowState_inj, mul_ite, eq_comm]
  · simp [DetStructures.delta, twoRowState_inj, hyw]

                                                                    
                                                                           
theorem weighted_generator_twoRow (E : BoundedPaths.Environment) (y z w : ℕ) :
    (∑ u ∈ Finset.range (y + 1), weight E.rates u *
      arrayGenerator E.rates 2 (twoRowState u y) (twoRowState z w)) =
      generator E.rates true y w * (if z ≤ w then weight E.rates z else 0) := by
  rw [weighted_generator_fibre, fibre_delta_twoRow, fibre_delta_twoRow, range_delta_twoRow]
  simp only [generator, activeRates, ite_true, dualRates,
    show InLattice E.rates.lattice (y : ℤ) from Or.inr (Int.natCast_nonneg y),
    show InLattice E.rates.lattice (w : ℤ) from Or.inr (Int.natCast_nonneg w),
    and_self, ite_true]
  by_cases hzw : z ≤ w
  · by_cases hw : w = y
    · subst w
      simp only [hzw, and_true, ite_true,
        show ¬ y + 1 = y by omega, false_and, ite_false]
      split_ifs <;> first | omega | ring
    · by_cases hup : w = y + 1
      · subst w
        simp only [hzw, and_true, ite_true, show ¬ y = y + 1 by omega, false_and,
          ite_false, Nat.cast_add, Nat.cast_one]
        split_ifs <;> first | omega | ring
      · by_cases hdown : (w : ℤ) = (y : ℤ) - 1
        · have hy : 0 < y := by omega
          have hwy : y - 1 = w := by omega
          have hz : z < y := by omega
          simp [hzw, hdown, hwy, hz, show ¬ y = w by omega,
            show ¬ y + 1 = w by omega, show (y : ℤ) - 1 ≠ (y : ℤ) + 1 by omega]
        · have hbad : ¬ (y - 1 = w ∧ z < y) := by omega
          simp [hzw, hdown, hbad, show ¬ y = w by omega,
            show ¬ y + 1 = w by omega, show (w : ℤ) ≠ (y : ℤ) by omega,
            show (w : ℤ) ≠ (y : ℤ) + 1 by omega]
  · have h₁ : ¬ (y + 1 = w ∧ z ≤ y + 1) := by omega
    have h₂ : ¬ (y = w ∧ z ≤ y) := by omega
    have h₃ : ¬ (y - 1 = w ∧ z < y) := by omega
    simp [hzw, h₁, h₂, h₃]

/-- The actual harmonic singleton sum from source (27). -/
def harmonicSum (R : Rates) (y : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (y + 1), weight R u

theorem harmonicSum_pos (E : BoundedPaths.Environment) (y : ℕ) :
    0 < harmonicSum E.rates y := by
  unfold harmonicSum
  apply Finset.sum_pos
  · intro u hu
    exact E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Natural labels for all singleton chambers of the actual half-line. -/
def singletonChamberEquiv (E : BoundedPaths.Environment) : ℕ ≃ Chamber E.rates.lattice 1 where
  toFun := singletonChamber E
  invFun := fun x => (x.val 0).val.toNat
  left_inv x := by simp [singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite]
  right_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have hn := HalfLineChambers.site_nonneg E.rates E.halfLine (x.val 0)
    simpa only [singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite,
      Fin.fin_one_eq_zero i] using Int.toNat_of_nonneg hn

@[simp] theorem linkSame_singleton (E : BoundedPaths.Environment) (y u : ℕ) :
    linkSame E.rates (singletonChamber E y) (singletonChamber E u) =
      if u ≤ y then weight E.rates u else 0 := by
  have hi : InterlacesSame (singletonChamber E u) (singletonChamber E y) ↔ u ≤ y := by
    simp [InterlacesSame, singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite]
  simp only [linkSame, hi]
  simp [singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite]

theorem dual_zero_eq_harmonicSum (E : BoundedPaths.Environment) (y : ℕ) :
    RecursiveHarmonic.dual E.rates E.halfLine 0 (singletonChamber E y) =
      harmonicSum E.rates y := by
  change (∑' u, linkSame E.rates (singletonChamber E y) u) = _
  rw [← (singletonChamberEquiv E).tsum_eq]
  change (∑' u, linkSame E.rates (singletonChamber E y) (singletonChamber E u)) = _
  simp only [linkSame_singleton]
  rw [tsum_eq_sum (s := Finset.range (y + 1)) (by
    intro u hu
    have hn : ¬ u ≤ y := by simp only [Finset.mem_range] at hu; omega
    simp [hn])]
  apply Finset.sum_congr rfl
  intro u hu
  exact ite_eq_left (by have := Finset.mem_range.mp hu; omega)

/-- Actual singleton h-transformed killed-dual generator. -/
def dualGenerator (E : BoundedPaths.Environment) (y w : ℕ) : ℝ :=
  generator E.rates true y w *
    RecursiveHarmonic.dual E.rates E.halfLine 0 (singletonChamber E w) /
      RecursiveHarmonic.dual E.rates E.halfLine 0 (singletonChamber E y)

/-- Fully normalized singleton Gibbs-generator intertwining. Both sides use
actual source objects; the only hypotheses are the numerical bounded-rate
environment. This is a proved prerequisite, not a preservation premise. -/
theorem gibbs_generator_intertwining_zero (E : BoundedPaths.Environment) (y z w : ℕ) :
    (∑ u ∈ Finset.range (y + 1), weight E.rates u / harmonicSum E.rates y *
      arrayGenerator E.rates 2 (twoRowState u y) (twoRowState z w)) =
      dualGenerator E y w *
        (if z ≤ w then weight E.rates z / harmonicSum E.rates w else 0) := by
  have hy := (harmonicSum_pos E y).ne'
  have hw := (harmonicSum_pos E w).ne'
  simp only [dualGenerator, dual_zero_eq_harmonicSum]
  have hs : (∑ u ∈ Finset.range (y + 1), weight E.rates u / harmonicSum E.rates y *
      arrayGenerator E.rates 2 (twoRowState u y) (twoRowState z w)) =
      (∑ u ∈ Finset.range (y + 1), weight E.rates u *
        arrayGenerator E.rates 2 (twoRowState u y) (twoRowState z w)) /
          harmonicSum E.rates y := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  rw [hs, weighted_generator_twoRow]
  by_cases h : z ≤ w
  · simp only [h, ite_true]
    field_simp [hy, hw]
  · simp [h]

@[simp] theorem normalizedSame_singleton (E : BoundedPaths.Environment) (y u : ℕ) :
    NormalizedLinks.same E.rates E.halfLine (singletonChamber E y) (singletonChamber E u) =
      if u ≤ y then weight E.rates u / harmonicSum E.rates y else 0 := by
  simp only [NormalizedLinks.same, RecursiveHarmonic.original_zero,
    dual_zero_eq_harmonicSum, linkSame_singleton, mul_one]
  split_ifs <;> simp

/-- The fully supplied transfer written with the actual normalized source
link on both sides, so it has exactly the desired Gibbs-generator meaning. -/
theorem normalizedSame_generator_intertwining_zero (E : BoundedPaths.Environment)
    (y z w : ℕ) :
    (∑ u ∈ Finset.range (y + 1),
      NormalizedLinks.same E.rates E.halfLine (singletonChamber E y) (singletonChamber E u) *
        arrayGenerator E.rates 2 (twoRowState u y) (twoRowState z w)) =
      dualGenerator E y w * NormalizedLinks.same E.rates E.halfLine
        (singletonChamber E w) (singletonChamber E z) := by
  simp only [normalizedSame_singleton]
  rw [← gibbs_generator_intertwining_zero]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ite_eq_left (by have := Finset.mem_range.mp hu; omega)]

/-- The actual singleton dual Doob kernel is a constant h-scaling of the
actual killed-dual path kernel at every nonnegative time. -/
theorem dual_zero_eq_kernel (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y w : ℕ) :
    DoobTransform.dual E.rates E.halfLine 0 t (singletonChamber E y)
      (singletonChamber E w) =
        BoundedPaths.kernel E true t (some y) (some w) * harmonicSum E.rates w /
          harmonicSum E.rates y := by
  simp only [DoobTransform.dual, DoobTransform.lower, DoobTransform.scale,
    NormalizedLinks.lower, dual_zero_eq_harmonicSum, LinkIntertwining.kmDet_one]
  change transition E.rates true t (BoundedPaths.liveSite E y) (BoundedPaths.liveSite E w) *
      harmonicSum E.rates w / harmonicSum E.rates y = _
  rw [FiniteBoxComparison.transition_eq_kernel E true t ht]

/-- The h-generator used in the proved intertwining is the derivative of
the actual Doob kernel (expressed at nonnegative times by the checked path
kernel), rather than an assumed marginal generator. -/
theorem scaled_dual_kernel_hasDerivAt_zero (E : BoundedPaths.Environment) (y w : ℕ) :
    HasDerivAt (fun t => BoundedPaths.kernel E true t (some y) (some w) *
      harmonicSum E.rates w / harmonicSum E.rates y) (dualGenerator E y w) 0 := by
  have h := ((BoundedPaths.kernel_hasDerivAt_zero E true (some y) (some w)).mul_const
    (harmonicSum E.rates w)).div_const (harmonicSum E.rates y)
  rw [BoundedPaths.generator_live_eq_source] at h
  simpa only [dualGenerator, dual_zero_eq_harmonicSum] using h

#print axioms normalizedSame_generator_intertwining_zero
#print axioms scaled_dual_kernel_hasDerivAt_zero
#print axioms gibbs_generator_intertwining_zero
#print axioms weighted_generator_twoRow
#print axioms weighted_generator_fibre
#print axioms weighted_bottom_push
#print axioms generator_twoRow

end KM.TwoRowGibbsGenerator
