module

public import KM.BlockKernelIdentities
public import KM.Graphical.NaturalSiegmundDuality
public import KM.Graphical.BilateralSiegmundDuality
public import KM.BilateralMinimalSemigroup

/-! Lower CDF and upper tail differences of the actual minimal kernels
in the source's full admissible domain. Both weighted D blocks use the
proved one-particle Siegmund duality and rate reversibility. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace KM.Graphical.AdmissibleBlockEntries
open BlockKernels

theorem row_le_one (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    (∑' y, transitionMass R dual t x y) ≤ 1 := by
  by_cases hL : R.lattice = .halfLine
  · exact RateRowSubMarkov.transitionMass_row_le_one hA.1 hL dual t ht x
  · have hB : R.lattice = .bilateral := by cases h : R.lattice <;> simp_all
    exact BilateralMinimalSemigroup.transitionMass_row_le_one hA.1 hB
      (by simpa only [hB] using hA.2) dual t ht x

theorem cumulative_ne_top (R : Rates) (hA : AdmissibleRates R)
    (dual upper : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) (c : ℤ) :
    cumulativeMass R dual upper t x c ≠ ∞ := by
  unfold cumulativeMass
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  refine le_trans (ENNReal.tsum_le_tsum ?_) (row_le_one R hA dual t ht x)
  intro z
  split_ifs <;> simp

theorem target_ne_top (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) (c : ℤ) :
    targetMass R dual t x c ≠ ∞ := by
  unfold targetMass
  split_ifs with h
  · have hterm := ENNReal.le_tsum
      (f := fun z : Site R.lattice => transitionMass R dual t x z) (⟨c,h⟩ : Site R.lattice)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (hterm.trans (row_le_one R hA dual t ht x))
  · exact ENNReal.zero_ne_top

theorem lower_step (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    cumulativeInt R dual false t x c =
      cumulativeInt R dual false t x (c - 1) + transitionInt R dual t x c := by
  by_cases hx : InLattice R.lattice x
  · have h := congrArg ENNReal.toReal (cumulativeMass_lower_step R dual t ⟨x,hx⟩ c)
    rw [ENNReal.toReal_add (cumulative_ne_top R hA dual false t ht _ _)
      (target_ne_top R hA dual t ht _ _), targetMass_toReal] at h
    simpa only [cumulativeInt, dite_eq_left hx] using h
  · simp [cumulativeInt, transitionInt, hx]

theorem upper_step (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    cumulativeInt R dual true t x c =
      cumulativeInt R dual true t x (c + 1) + transitionInt R dual t x c := by
  by_cases hx : InLattice R.lattice x
  · have h := congrArg ENNReal.toReal (cumulativeMass_upper_step R dual t ⟨x,hx⟩ c)
    rw [ENNReal.toReal_add (cumulative_ne_top R hA dual true t ht _ _)
      (target_ne_top R hA dual t ht _ _), targetMass_toReal] at h
    simpa only [cumulativeInt, dite_eq_left hx] using h
  · simp [cumulativeInt, transitionInt, hx]

theorem cumulative_duality (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    cumulativeInt R false false t x.val y.val = cumulativeInt R true true t y.val x.val := by
  have hS : SiegmundDuality R := by
    cases hL : R.lattice with
    | halfLine =>
      exact NaturalSiegmundDuality.siegmund_duality R hA.1 hL (by simpa only [hL] using hA.2)
    | bilateral =>
      exact BilateralSiegmundDuality.siegmund_duality R hA.1 hL (by simpa only [hL] using hA.2)
  have h := congrArg ENNReal.toReal (hS t ht x y)
  change (cumulativeMass R false false t x y.val).toReal =
    (cumulativeMass R true true t y x.val).toReal at h
  simpa only [cumulativeInt, dite_eq_left x.property, dite_eq_left y.property] using h

theorem predecessor_duality (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site R.lattice) :
    cumulativeInt R true true t (y.val - 1) y'.val =
      cumulativeInt R false false t y'.val (y.val - 1) := by
  by_cases hy : InLattice R.lattice (y.val - 1)
  · exact (cumulative_duality R hA t ht y' ⟨y.val-1,hy⟩).symm
  · have hnone (z : Site R.lattice) : ¬ z.val ≤ y.val - 1 := by
      intro hz
      exact hy (z.property.imp_right (fun h => h.trans hz))
    simp [cumulativeInt, hy, y'.property, cumulativeMass, hnone]

theorem up_D_cumulative (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site R.lattice) :
    transition R true t y y' =
      -(dualWeight R y'.val / dualWeight R y.val) *
        (cumulativeInt R false false t (y.val + 1) y'.val -
          cumulativeInt R false false t y.val y'.val) := by
  let yp : Site R.lattice := ⟨y.val + 1, y.property.imp_right (by omega)⟩
  have hp : cumulativeInt R false false t (y.val + 1) y'.val =
      cumulativeInt R true true t y'.val (y.val + 1) := cumulative_duality R hA t ht yp y'
  rw [hp, cumulative_duality R hA t ht y y']
  have hs := upper_step R hA true t ht y'.val y.val
  rw [transitionInt_live] at hs
  have hb := transition_balance R hA.1 true t y y'
  simp only [Reversibility.rateWeight, ↓reduceIte] at hb
  have hw := (hA.1.dualWeight_pos y.property).ne'
  have hd : cumulativeInt R true true t y'.val (y.val + 1) -
      cumulativeInt R true true t y'.val y.val = - transition R true t y' y := by linarith
  rw [hd]
  field_simp
  nlinarith

theorem same_D_cumulative (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site R.lattice) :
    transition R false t y y' =
      -(weight R y'.val / weight R y.val) *
        (cumulativeInt R true true t (y.val - 1) y'.val -
          cumulativeInt R true true t y.val y'.val) := by
  rw [predecessor_duality R hA t ht y y', ← cumulative_duality R hA t ht y' y]
  have hs := lower_step R hA false t ht y'.val y.val
  rw [transitionInt_live] at hs
  have hb := transition_balance R hA.1 false t y y'
  simp only [Reversibility.rateWeight, Bool.false_eq_true, ↓reduceIte] at hb
  have hw := (hA.1.weight_pos y.property).ne'
  have hd : cumulativeInt R false false t y'.val (y.val - 1) -
      cumulativeInt R false false t y'.val y.val = - transition R false t y' y := by linarith
  rw [hd]
  field_simp
  nlinarith

#print axioms up_D_cumulative
#print axioms same_D_cumulative
end KM.Graphical.AdmissibleBlockEntries
