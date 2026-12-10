module

public import InhomogeneousModels.BernoulliCouplingOneStep
public import InhomogeneousModels.BernoulliCouplingLink
public import InhomogeneousModels.BernoulliCouplingProcess

/-! The normalized two-level upper intertwining for the literal Bernoulli
coupling. This combines the source Q determinant/backward-induction result
of Proposition 5.10 with the checked block summation (66), and cancels the
positive row h functions as in (69). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- Nonzero killed Bernoulli mass enforces each literal unit-move bound. -/
theorem killedMass_bernoulli_moves (a : Rates) (α : ℝ) {n : ℕ} (x x' : W n)
    (h : KilledDiscrete.killedMass a (.bernoulli α) x.val x'.val ≠ 0) :
    BernoulliRowMoves x.val x'.val := by
  have hp : (∏ i, bernoulliMass a α (x.val i) (x'.val i)) ≠ 0 := by
    simpa [KilledDiscrete.killedMass, KilledDiscrete.SurvivesStep, x.property, x'.property,
      KilledDiscrete.independentMass, KilledDiscrete.mass] using h
  intro i
  exact KilledDiscrete.bernoulliMass_support a α _ _
    ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i))

/-- The exact array-induction input. The identity is algebraic for every
real parameter; for `BernoulliBound a α` both sides are probability masses. -/
theorem bernoulli_discreteTwoLevelLink (a : Rates) (α : ℝ) :
    DiscreteTwoLevelLink a (.bernoulli α) := by
  intro n y y' x'
  by_cases hint' : Interlaces x'.val y'.val
  · have h := Q_rowLink_hasSum a [α] y y' x' hint'
    convert h using 1
    · funext x
      by_cases hint : Interlaces x.val y.val
      · rw [Q_singleton_eq_killed_coupling a α x x' y y' hint hint']
        unfold discreteRowKernel discreteUpperMass
        ring
      · simp [rowLink, weightedLink, hint]
    · simp only [scalarKernel_singleton]
      rw [KilledDiscrete.det_bernoulliMass]
      simp [discreteRowKernel, KilledDiscrete.killedMass, KilledDiscrete.SurvivesStep,
        y.property, y'.property, KilledDiscrete.independentMass, KilledDiscrete.mass]
  · have hz (x : W n) : rowLink a y x * discreteRowKernel a (.bernoulli α) x x' *
        discreteUpperMass a (.bernoulli α) x x' y y' = 0 := by
      by_cases hint : Interlaces x.val y.val
      · by_cases hk : KilledDiscrete.killedMass a (.bernoulli α) x.val x'.val = 0
        · simp [discreteRowKernel, hk]
        · have hm := killedMass_bernoulli_moves a α x x' hk
          have hu : bernoulliRowMass a α y.val x'.val y'.val = 0 := by
            by_contra hh
            exact hint' (bernoulliRowMass_support a α y x x' hint hm y'.val hh).2.1
          simp [discreteUpperMass, hu]
      · simp [rowLink, weightedLink, hint]
    have hr : discreteRowKernel a (.bernoulli α) y y' * rowLink a y' x' = 0 := by
      simp [rowLink, weightedLink, hint']
    rw [hr]
    have he : (fun x : W n => rowLink a y x * discreteRowKernel a (.bernoulli α) x x' *
        discreteUpperMass a (.bernoulli α) x x' y y') = fun _ => (0 : ℝ) := funext hz
    rw [he]
    exact hasSum_zero

end BernoulliCoupling
end InhomogeneousModels
