module

public import KM.GeneralGibbsBoundedPaths

/-! Specialize the actual bounded path law to the independently chosen
rates in each of the two source arrays. -/

@[expose] public section

noncomputable section

open scoped BigOperators
namespace KM.GeneralGibbs

/-- The physical rates used by the array clock on the common lattice.
At even rows the dual rate into the wall is allowed here. `clockMove`
blocks the attempt in the interacting array. -/
def PhysicalRates (L : Lattice) (R : Rates) : Prop :=
  ∀ x, InLattice L x → 0 ≤ R.birth x ∧ 0 ≤ R.death x

theorem BaseRates.physical {L : Lattice} (R : BaseRates L) : PhysicalRates L R.rates := by
  intro x hx
  refine ⟨(R.admissible.1.1 x hx).le, ?_⟩
  by_cases h : L = .bilateral ∨ x ≠ 0
  · exact (R.admissible.1.2.1 x hx h).le
  · have hL : L = .halfLine := by cases L <;> simp_all
    have hx₀ : x = 0 := by by_contra hx₀; exact h (Or.inr hx₀)
    have hd : R.rates.death 0 = 0 := R.admissible.1.2.2 hL
    rw [hx₀, hd]

theorem BaseRates.dual_physical {L : Lattice} (R : BaseRates L) :
    PhysicalRates L (dualRates R.rates) := by
  intro x hx
  refine ⟨?_, (R.admissible.1.1 x hx).le⟩
  have hx' : InLattice L (x+1) := by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  apply (R.admissible.1.2.1 (x+1) hx' ?_).le
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem Increasing.freeRates_physical {L : Lattice} {n : ℕ} (D : Increasing L n)
    (l : Fin (n+1)) : PhysicalRates L (D.freeRates l) := by
  unfold freeRates
  split
  · exact D.bottom.physical
  · exact (D.up _).base.physical

theorem Alternating.freeRates_physical {L : Lattice} {n : ℕ} (D : Alternating L n)
    (l : Fin (2*n+1)) : PhysicalRates L (D.freeRates l) := by
  unfold freeRates
  split
  · exact D.bottom.physical
  · split
    · exact (D.same _).base.dual_physical
    · exact (D.up _).base.physical

/-- A common bound on the two site rates yields a uniformization bound
for the finite array. Dummy coordinates have rate zero. -/
def BoundedArrayRates.ofSiteBound {L : Lattice} {A : Layout} {d : ℕ}
    (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l)) (C : ℝ) (hC : 0 < C)
    (hB : ∀ l x, InLattice L x → (R l).birth x ≤ C ∧ (R l).death x ≤ C) :
    BoundedArrayRates L A d where
  rates := R
  clock := (Fintype.card (Clock d) + 1) * C
  clock_pos := mul_pos (by positivity) hC
  nonnegative a c := by
    unfold clockRate
    split
    next hi =>
      have hx := a.prop.2.1 c.1 c.2.1.val hi
      have h : InLattice L (a.val c.1 c.2.1) := by
        simpa [atCoord, c.1.isLt, c.2.1.isLt] using hx
      cases hd : c.2.2 with
      | right => exact (hR c.1 _ h).1
      | left => exact (hR c.1 _ h).2
    next => exact le_rfl
  total_le a := by
    calc
      _ ≤ ∑ _ : Clock d, C := by
        apply Finset.sum_le_sum
        intro c _
        unfold clockRate
        split
        next hi =>
          have hx := a.prop.2.1 c.1 c.2.1.val hi
          have h : InLattice L (a.val c.1 c.2.1) := by
            simpa [atCoord, c.1.isLt, c.2.1.isLt] using hx
          cases hd : c.2.2 with
          | right => exact (hB c.1 _ h).1
          | left => exact (hB c.1 _ h).2
        next => exact hC.le
      _ ≤ _ := by simp [Finset.sum_const, nsmul_eq_mul, add_mul, hC.le]

/-- The increasing array with its actual row rates and any positive site
bound valid at every active row. -/
def Increasing.boundedRates {L : Lattice} {n : ℕ} (D : Increasing L n)
    (C : ℝ) (hC : 0 < C)
    (hB : ∀ l x, InLattice L x →
      (D.freeRates l).birth x ≤ C ∧ (D.freeRates l).death x ≤ C) :
    BoundedArrayRates L .increasing (n+1) :=
  BoundedArrayRates.ofSiteBound D.freeRates D.freeRates_physical C hC hB

/-- The alternating array with its actual original and dual row rates. -/
def Alternating.boundedRates {L : Lattice} {n : ℕ} (D : Alternating L n)
    (C : ℝ) (hC : 0 < C)
    (hB : ∀ l x, InLattice L x →
      (D.freeRates l).birth x ≤ C ∧ (D.freeRates l).death x ≤ C) :
    BoundedArrayRates L .alternating (2*n+1) :=
  BoundedArrayRates.ofSiteBound D.freeRates D.freeRates_physical C hC hB

end KM.GeneralGibbs
