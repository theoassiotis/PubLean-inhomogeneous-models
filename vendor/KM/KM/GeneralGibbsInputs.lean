module

public import KM.Graphical.BlockDoobPathProjectionLaw

/-! Source data for the corrected Propositions 3.6 and 3.8. Depth n + 1
means n strictly increasing steps in the first array and n successive
equal-size/upward pairs in the alternating array. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace KM.GeneralGibbs

open Graphical Graphical.BlockDoobProjection Graphical.BlockDoobPathHistory
open AdmissibleDoobHorizon (Eigenfunction)

/-- Independent rate data in a fixed common lattice. For an even row
the physical rates are the Siegmund dual of these inverse-dual rates. -/
structure BaseRates (L : Lattice) where
  birth : ℤ → ℝ
  death : ℤ → ℝ
  admissible : AdmissibleRates ⟨L, birth, death⟩

def BaseRates.rates {L : Lattice} (R : BaseRates L) : Rates :=
  ⟨L, R.birth, R.death⟩

/-- An upward step is indexed by the lower rank. It uses the upper
original rates and the lower dual determinant in (41) or (47). -/
structure UpStep (L : Lattice) (k : ℕ) where
  base : BaseRates L
  h : Chamber L k → ℝ
  c : ℝ
  eigen : Eigenfunction base.rates true h c

/-- An equal-size step uses the inverse-dual rates in (48). The summation
condition prevents a totalized real series from standing for a finite lift. -/
structure SameStep (L : Lattice) (k : ℕ) where
  base : BaseRates L
  h : Chamber L k → ℝ
  c : ℝ
  eigen : Eigenfunction base.rates false h c
  finiteLift : SameLiftFinite base.rates h

section Steps

variable {L : Lattice} {k : ℕ}

/-- The positive harmonic lift in (41) or (47). -/
abbrev UpStep.lift (S : UpStep L k) : Chamber L (k+1) → ℝ := upLift S.base.rates S.h

/-- The positive harmonic lift in (48). -/
abbrev SameStep.lift (S : SameStep L k) : Chamber L k → ℝ := sameLift S.base.rates S.h

abbrev UpStep.lowerKernel (S : UpStep L k) : ℝ → Chamber L k → Chamber L k → ℝ :=
  BlockDoobProjectionAlgebra.kernel (kmDet S.base.rates true) S.h S.c

abbrev SameStep.lowerKernel (S : SameStep L k) : ℝ → Chamber L k → Chamber L k → ℝ :=
  BlockDoobProjectionAlgebra.kernel (kmDet S.base.rates false) S.h S.c

abbrev UpStep.upperKernel (S : UpStep L k) : ℝ → Chamber L (k+1) → Chamber L (k+1) → ℝ :=
  upTopKernel S.base.rates S.h S.c

abbrev SameStep.upperKernel (S : SameStep L k) : ℝ → Chamber L k → Chamber L k → ℝ :=
  sameTopKernel S.base.rates S.h S.c

abbrev UpStep.rowLink (S : UpStep L k) : Chamber L (k+1) → Chamber L k → ℝ :=
  upRowLink S.base.rates S.h

abbrev SameStep.rowLink (S : SameStep L k) : Chamber L k → Chamber L k → ℝ :=
  sameRowLink S.base.rates S.h

/-- The isolated even-row clocks kill at −1 on the half-line. The array
generator blocks inadmissible attempts at the wall. -/
abbrev SameStep.freeUpperRates (S : SameStep L k) : Rates := dualRates S.base.rates

theorem UpStep.upper_stochastic (S : UpStep L k) : DetStructures.StochasticSemigroup S.upperKernel :=
  upTopKernel_stochasticSemigroup S.base.rates S.base.admissible S.eigen

theorem SameStep.upper_stochastic (S : SameStep L k) : DetStructures.StochasticSemigroup S.upperKernel :=
  sameTopKernel_stochasticSemigroup S.base.rates S.base.admissible S.eigen S.finiteLift

theorem UpStep.rowLink_probability (S : UpStep L k) (x : Chamber L (k+1)) :
    DetStructures.CountingProbability (S.rowLink x) :=
  upRowLink_probability S.base.rates S.base.admissible.1 S.h S.eigen.1 x

theorem SameStep.rowLink_probability (S : SameStep L k) (x : Chamber L k) :
    DetStructures.CountingProbability (S.rowLink x) :=
  sameRowLink_probability S.base.rates S.base.admissible.1 S.h S.eigen.1 S.finiteLift x

theorem SameStep.finiteLift_of_halfLine (R : BaseRates .halfLine) (h : Chamber .halfLine k → ℝ) :
    SameLiftFinite R.rates h :=
  sameLiftFinite_halfLine R.rates rfl h

end Steps

/-- The actual un-tilted first row, represented by its rank-one determinant. -/
abbrev bottomKernel {L : Lattice} (R : BaseRates L) :
    ℝ → Chamber L 1 → Chamber L 1 → ℝ := kmDet R.rates false

structure Increasing (L : Lattice) (n : ℕ) where
  bottom : BaseRates L
  up : (i : Fin n) → UpStep L (i.val + 1)

structure Alternating (L : Lattice) (n : ℕ) where
  bottom : BaseRates L
  same : (i : Fin n) → SameStep L (i.val + 1)
  up : (i : Fin n) → UpStep L (i.val + 1)

section Compatibility

variable {L : Lattice} {n : ℕ}

/-- Equation (43) at the bottom, and (42) for every interior row. -/
def Increasing.Compatible (D : Increasing L n) : Prop :=
  (∀ hn : 0 < n, ∀ t ≥ 0, bottomKernel D.bottom t = (D.up ⟨0, hn⟩).lowerKernel t) ∧
  ∀ (i : Fin n) (hi : i.val + 1 < n) (t : ℝ), 0 ≤ t →
    (D.up i).upperKernel t = (D.up ⟨i.val + 1, hi⟩).lowerKernel t

/-- Equation (49) on odd shared rows, including the actual bottom
semigroup with H₀,₀ = 1 and c₀,₀ = 0. -/
def Alternating.OddCompatible (D : Alternating L n) : Prop :=
  (∀ hn : 0 < n, ∀ t ≥ 0, bottomKernel D.bottom t = (D.same ⟨0, hn⟩).lowerKernel t) ∧
  ∀ (i : Fin n) (hi : i.val + 1 < n) (t : ℝ), 0 ≤ t →
    (D.up i).upperKernel t = (D.same ⟨i.val + 1, hi⟩).lowerKernel t

/-- Equation (50) on every even shared row. -/
def Alternating.EvenCompatible (D : Alternating L n) : Prop :=
  ∀ (i : Fin n) (t : ℝ), 0 ≤ t → (D.same i).upperKernel t = (D.up i).lowerKernel t

abbrev Alternating.Compatible (D : Alternating L n) : Prop :=
  D.OddCompatible ∧ D.EvenCompatible

end Compatibility

/-- Gelfand–Tsetlin states of top rank n + 1 with strictly increasing row sizes. -/
structure IncreasingState (L : Lattice) (n : ℕ) where
  row : (i : Fin (n+1)) → Chamber L (i.val + 1)
  interlaces : ∀ i : Fin n, InterlacesUp (row i.castSucc) (row i.succ)

/-- The alternating state in (46). The top row is odd, and there are
exactly n even rows. -/
structure AlternatingState (L : Lattice) (n : ℕ) where
  odd : (i : Fin (n+1)) → Chamber L (i.val + 1)
  even : (i : Fin n) → Chamber L (i.val + 1)
  sameInterlaces : ∀ i : Fin n, InterlacesSame (odd i.castSucc) (even i)
  upInterlaces : ∀ i : Fin n, InterlacesUp (even i) (odd i.succ)

/-- The literal Gibbs product (44) or (45) on the increasing array.
The caller supplies the initial or evolved top-row mass. -/
def Increasing.gibbsMass {L : Lattice} {n : ℕ} (D : Increasing L n)
    (top : Chamber L (n+1) → ℝ) (a : IncreasingState L n) : ℝ :=
  top (a.row (Fin.last n)) *
    ∏ i : Fin n, (D.up i).rowLink (a.row i.succ) (a.row i.castSucc)

/-- The literal Gibbs product (51) or (52) on the alternating array. -/
def Alternating.gibbsMass {L : Lattice} {n : ℕ} (D : Alternating L n)
    (top : Chamber L (n+1) → ℝ) (a : AlternatingState L n) : ℝ :=
  top (a.odd (Fin.last n)) *
    ∏ i : Fin n, (D.up i).rowLink (a.odd i.succ) (a.even i) *
      (D.same i).rowLink (a.even i) (a.odd i.castSucc)

end KM.GeneralGibbs
