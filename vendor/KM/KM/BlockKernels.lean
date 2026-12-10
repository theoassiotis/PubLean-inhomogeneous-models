module

public import KM.FiniteBoxComparison

                                                                       
                                                                           
                                                                           
                                                                                 
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal
namespace KM.BlockKernels

def forwardDifference (f : ℤ → ℝ) (x : ℤ) : ℝ := f (x + 1) - f x
def backwardDifference (f : ℤ → ℝ) (x : ℤ) : ℝ := f (x - 1) - f x

/-- A live-state tail for upper=true, and a lower cumulative mass otherwise.
For the killed dual, the cemetery is excluded from both sums. -/
def cumulativeMass (R : Rates) (dual upper : Bool) (t : ℝ)
    (x : Site R.lattice) (cutoff : ℤ) : ℝ≥0∞ :=
  ∑' z : Site R.lattice,
    if (if upper then cutoff ≤ z.val else z.val ≤ cutoff)
    then transitionMass R dual t x z else 0

/-- Extension by zero off the live lattice, including the dual cemetery -1.
Finiteness is required before interpreting this real-valued cumulative mass. -/
def cumulativeInt (R : Rates) (dual upper : Bool) (t : ℝ) (x cutoff : ℤ) : ℝ :=
  if hx : InLattice R.lattice x then
    (cumulativeMass R dual upper t ⟨x, hx⟩ cutoff).toReal else 0

def transitionInt (R : Rates) (dual : Bool) (t : ℝ) (x y : ℤ) : ℝ :=
  if hx : InLattice R.lattice x then
    if hy : InLattice R.lattice y then transition R dual t ⟨x, hx⟩ ⟨y, hy⟩ else 0
  else 0

structure UpState (R : Rates) (n : ℕ) where
  x : Chamber R.lattice (n + 1)
  y : Chamber R.lattice n
  interlaces : InterlacesUp y x

structure SameState (R : Rates) (n : ℕ) where
  x : Chamber R.lattice n
  y : Chamber R.lattice n
  interlaces : InterlacesSame y x

/-- Display (16), with original x-level and dual y-level. The two mixed
differences are kept literally, avoiding an assumed duality identity. -/
def upMatrix (R : Rates) {n : ℕ} (t : ℝ) (a b : UpState R n) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ := fun i j =>
  match i, j with
  | .inl i, .inl j => transition R false t (a.x.val i) (b.x.val j)
  | .inl i, .inr j => dualWeight R (b.y.val j).val *
      (cumulativeInt R false false t (a.x.val i).val (b.y.val j).val -
        if i.val ≤ j.val then 1 else 0)
  | .inr i, .inl j => (dualWeight R (a.y.val i).val)⁻¹ *
      forwardDifference (fun y => backwardDifference
        (fun z => cumulativeInt R false false t y z) (b.x.val j).val) (a.y.val i).val
  | .inr i, .inr j => transition R true t (a.y.val i) (b.y.val j)

def upKernel (R : Rates) {n : ℕ} (t : ℝ) (a b : UpState R n) : ℝ :=
  Matrix.det (upMatrix R t a b)

/-- Display (19), with dual x-level, original y-level, upper tails and the
opposite (backward, forward) mixed-difference convention. -/
def sameMatrix (R : Rates) {n : ℕ} (t : ℝ) (a b : SameState R n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun i j =>
  match i, j with
  | .inl i, .inl j => transition R true t (a.x.val i) (b.x.val j)
  | .inl i, .inr j => weight R (b.y.val j).val *
      (cumulativeInt R true true t (a.x.val i).val (b.y.val j).val -
        if j.val ≤ i.val then 1 else 0)
  | .inr i, .inl j => (weight R (a.y.val i).val)⁻¹ *
      backwardDifference (fun y => forwardDifference
        (fun z => cumulativeInt R true true t y z) (b.x.val j).val) (a.y.val i).val
  | .inr i, .inr j => transition R false t (a.y.val i) (b.y.val j)

def sameKernel (R : Rates) {n : ℕ} (t : ℝ) (a b : SameState R n) : ℝ :=
  Matrix.det (sameMatrix R t a b)

theorem cumulativeMass_eq_pathLaw (E : BoundedPaths.Environment)
    (dual upper : Bool) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (cutoff : ℤ) :
    cumulativeMass E.rates dual upper t (BoundedPaths.liveSite E n) cutoff =
      BoundedPaths.pathLaw E dual (some n) {ω | ∃ k : ℕ,
        BoundedPaths.process t ω = some k ∧
          (if upper then cutoff ≤ (k : ℤ) else (k : ℤ) ≤ cutoff)} := by
  rw [FiniteBoxComparison.pathLaw_live_event E dual t ht]
  unfold cumulativeMass
  rw [← (FiniteBoxComparison.liveEquiv E).tsum_eq]
  apply tsum_congr
  intro k
  change (if (if upper then cutoff ≤ (k : ℤ) else (k : ℤ) ≤ cutoff) then
      transitionMass E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E k)
      else 0) = _
  rw [← FiniteBoxComparison.kernel_matches_minimal E dual t ht n k]
  split_ifs <;> rfl

theorem cumulativeMass_le_one (E : BoundedPaths.Environment)
    (dual upper : Bool) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (cutoff : ℤ) :
    cumulativeMass E.rates dual upper t (BoundedPaths.liveSite E n) cutoff ≤ 1 := by
  rw [cumulativeMass_eq_pathLaw E dual upper t ht]
  exact prob_le_one

end KM.BlockKernels
