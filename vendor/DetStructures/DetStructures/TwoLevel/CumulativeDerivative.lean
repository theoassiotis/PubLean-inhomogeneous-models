module

public import DetStructures.TwoLevel.BirthDerivative

/-! Finite cumulative backward differentiation for the actual birth law.
These scalar identities are prerequisites for the remaining two-level
block determinant backward equation; no two-level identification is asserted. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace DetStructures

/-- The cumulative birth mass satisfies the backward equation at every real time. -/
theorem cumulative_hasDerivAt (E : Environment) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s => cumulative E s x y)
      (E.rate x * (cumulative E t (x + 1) y - cumulative E t x y)) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.range (y + 1))
    (fun z _ => birth_hasDerivAt E t x z)
  simpa only [cumulative, ← Finset.mul_sum, Finset.sum_sub_distrib] using hs

/-- The C-block scalar entry satisfies the same spatial backward equation,
including the change of its spatial-rate prefactor after a source birth. -/
theorem birth_forward_difference_hasDerivAt (E : Environment) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s => -E.rate x * (birth E s (x + 1) y - birth E s x y))
      (E.rate x *
        (-E.rate (x + 1) * (birth E t (x + 2) y - birth E t (x + 1) y) -
          -E.rate x * (birth E t (x + 1) y - birth E t x y))) t := by
  convert ((birth_hasDerivAt E t (x + 1) y).sub (birth_hasDerivAt E t x y)).const_mul (-E.rate x) using 1
  ring

end DetStructures
