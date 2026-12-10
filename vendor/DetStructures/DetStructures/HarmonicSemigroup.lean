module

public import DetStructures.HarmonicSemigroup.Discrete
public import DetStructures.Uniformization.Semigroup

                                                                                
                                                                         
                                                                             
                                                                             
                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- Exact correspondence with the Poissonization of the independently checked
stochastic discrete h-transform. -/
theorem chamberKM_eq_poissonEvolution (E : Environment) (n : ℕ) (t : ℝ) (x y : W n) :
    chamberKM E n t x y = poissonEvolution (KM.jointClock E n) (HS.doobStep E) t x y := by
  rw [HS.doobStep_poissonEvolution, KM.killed_eq_karlinMcGregor]
  rfl

/-- Equation (20) is an actual stochastic semigroup at every chamber size. -/
theorem chamberKM_stochasticSemigroup (E : Environment) (n : ℕ) :
    StochasticSemigroup (chamberKM E n) := by
  have he : chamberKM E n = poissonEvolution (KM.jointClock E n) (HS.doobStep E) := by
    funext t x y
    exact chamberKM_eq_poissonEvolution E n t x y
  rw [he]
  exact poissonEvolution_stochasticSemigroup (HS.doobStep_countingProbability E)
    (KM.jointClock E n) (KM.jointClock_pos E n).le

/-- Proposition 2.18: the recursive h is harmonic for the actual killed birth
semigroup, with the weighted endpoint series proved summable. -/
theorem karlinMcGregor_harmonic (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : W n) :
    HasSum (fun y : W n => karlinMcGregor E n t x.val y.val * h E n y.val) (h E n x.val) := by
  have hp := (chamberKM_stochasticSemigroup E n).2.1 t ht x
  have hs : HasSum (chamberKM E n t x) 1 := hp.1.hasSum_iff.mpr hp.2
  convert hs.mul_left (h E n x.val) using 1
  · funext y
    unfold chamberKM doobKM
    have hx := (h_pos E x.val x.property).ne'
    field_simp
  · ring

end DetStructures
