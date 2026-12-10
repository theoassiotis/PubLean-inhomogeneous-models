module

public import KM.GeneralGibbsInputs
public import KM.NaturalBoundaryLyapunov
public import KM.ReflectedDualLyapunov
public import KM.BilateralNaturalComparisons
public import KM.BilateralDualNatural

/-! Proper one-site potentials for the original and physical dual rates.
At the half-line wall the down attempt is blocked, as in the Section3 array.
The source dual rates themselves are unchanged. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped Topology
namespace KM.GeneralGibbs
open NaturalBoundaryLyapunov

structure SitePotential (L : Lattice) (R : Rates) where
  value : ℤ → ℝ
  nonneg : ∀ x, 0 ≤ value x
  proper : ∀ M : ℝ, ∃ B : ℕ, ∀ x, InLattice L x → (B : ℤ) ≤ |x| → M ≤ value x
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  drift_le : ∀ x, InLattice L x →
    R.birth x * (value (x+1)-value x) +
      (if InLattice L (x-1) then R.death x * (value (x-1)-value x) else 0) ≤ bound

def halfValue (Q : Rates) (x : ℤ) : ℝ := potential Q x.toNat

@[simp] theorem halfValue_nat (Q : Rates) (n : ℕ) : halfValue Q n = potential Q n := by
  simp [halfValue]

/-- A reflected comparison may differ from the physical rate only in the
zero death channel, which is blocked by the requested site generator. -/
def halfLineComparison (Q S : Rates) (hQ : PositiveRates Q) (hL : Q.lattice = .halfLine)
    (hg : Tendsto (potential Q) atTop atTop)
    (hb : ∀ n : ℕ, Q.birth n = S.birth n)
    (hd : ∀ n : ℕ, Q.death ((n : ℤ)+1) = S.death ((n : ℤ)+1)) :
    SitePotential .halfLine S where
  value := halfValue Q
  nonneg x := potential_nonneg hQ x.toNat
  proper M := by
    obtain ⟨B,hB⟩ := tendsto_atTop_atTop.1 hg M
    refine ⟨B,fun x hx hBx => hB x.toNat ?_⟩
    have hx0 : 0 ≤ x := by simpa [InLattice] using hx
    rw [abs_of_nonneg hx0] at hBx
    have hcast := Int.toNat_of_nonneg hx0
    omega
  bound := 1
  bound_nonneg := zero_le_one
  drift_le x hx := by
    have hx0 : 0 ≤ x := by simpa [InLattice] using hx
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ℤ) = x := ⟨x.toNat,Int.toNat_of_nonneg hx0⟩
    cases n with
    | zero =>
      have h := (generator_potential hQ hL 0).le
      have hb0 : S.birth 0 = Q.birth 0 := (hb 0).symm
      simpa [halfValue,InLattice,hb0,hQ.2.2 hL] using h
    | succ n =>
      have h := (generator_potential hQ hL (n+1)).le
      have hb' : S.birth ((n : ℤ)+1) = Q.birth ((n : ℤ)+1) := by simpa using (hb (n+1)).symm
      have hd' := (hd n).symm
      have hp : ((n : ℤ)+1+1).toNat = n+1+1 := by omega
      simpa [halfValue,InLattice,hb',hd',hp] using h

/-- Original half-line potential, growing by literal source series(8). -/
def originalHalfLine (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : SitePotential .halfLine R :=
  halfLineComparison R R hR hL (potential_tendsto_atTop hR hN) (fun _ => rfl) (fun _ => rfl)

/-- Physical dual potential: only the auxiliary comparison reflects; the
exported physical `dualRates R` is unchanged and the array blocks its wall down jump. -/
def dualHalfLine (R : Rates) (hR : PositiveRates R) (hN : NaturalHalfLine R) :
    SitePotential .halfLine (dualRates R) :=
  halfLineComparison (ReflectedDualLyapunov.reflectedDual R) (dualRates R)
    (ReflectedDualLyapunov.reflectedDual_positive hR) rfl
    (ReflectedDualLyapunov.reflected_potential_tendsto_atTop hR hN)
    (fun _ => rfl) (fun n => by
      simp [ReflectedDualLyapunov.reflectedDual,dualRates,show (n : ℤ)+1 ≠ 0 by omega])

/-- The two reflected tail potentials vanish at the origin and on the
opposite half-line, so their sum gives a concrete two-sided potential. -/
def bilateralValue (R : Rates) (x : ℤ) : ℝ :=
  potential (BilateralNaturalComparisons.rightReflected R) x.toNat +
    potential (BilateralNaturalComparisons.leftReflected R) (-x).toNat

@[simp] theorem bilateralValue_nat (R : Rates) (n : ℕ) :
    bilateralValue R n = potential (BilateralNaturalComparisons.rightReflected R) n := by
  simp [bilateralValue]

@[simp] theorem bilateralValue_neg_nat (R : Rates) (n : ℕ) :
    bilateralValue R (-(n : ℤ)) = potential (BilateralNaturalComparisons.leftReflected R) n := by
  simp [bilateralValue]

theorem bilateral_drift_pos (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (n : ℕ) :
    R.birth ((n : ℤ)+1) * (bilateralValue R ((n : ℤ)+1+1)-bilateralValue R ((n : ℤ)+1)) +
      R.death ((n : ℤ)+1) * (bilateralValue R ((n : ℤ)+1-1)-bilateralValue R ((n : ℤ)+1)) = 1 := by
  have h := generator_potential (BilateralNaturalComparisons.right_positive hR hL) rfl (n+1)
  have hplus : (n : ℤ)+1+1 = ((n+1+1 : ℕ) : ℤ) := by omega
  have hsame : (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) := by omega
  have hminus : (n : ℤ)+1-1 = (n : ℤ) := by omega
  rw [hplus,hminus,hsame,bilateralValue_nat,bilateralValue_nat,bilateralValue_nat]
  simpa [BilateralNaturalComparisons.rightReflected,show (n : ℤ)+1 ≠ 0 by omega] using h

theorem bilateral_drift_neg (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (n : ℕ) :
    R.birth (-((n : ℤ)+1)) * (bilateralValue R (-((n : ℤ)+1)+1)-bilateralValue R (-((n : ℤ)+1))) +
      R.death (-((n : ℤ)+1)) * (bilateralValue R (-((n : ℤ)+1)-1)-bilateralValue R (-((n : ℤ)+1))) = 1 := by
  have h := generator_potential (BilateralNaturalComparisons.left_positive hR hL) rfl (n+1)
  have hplus : -((n : ℤ)+1)+1 = -(n : ℤ) := by ring
  have hsame : -((n : ℤ)+1) = -((n+1 : ℕ) : ℤ) := by omega
  have hminus : -((n : ℤ)+1)-1 = -((n+1+1 : ℕ) : ℤ) := by omega
  rw [hplus,hminus,hsame,bilateralValue_neg_nat,bilateralValue_neg_nat,bilateralValue_neg_nat]
  simpa [BilateralNaturalComparisons.leftReflected,show (n : ℤ)+1 ≠ 0 by omega,add_comm] using h

theorem bilateral_drift_zero (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    R.birth 0 * (bilateralValue R 1-bilateralValue R 0) +
      R.death 0 * (bilateralValue R (-1)-bilateralValue R 0) = 2 := by
  have hr := generator_potential (BilateralNaturalComparisons.right_positive hR hL) rfl 0
  have hl := generator_potential (BilateralNaturalComparisons.left_positive hR hL) rfl 0
  have hr' : R.birth 0 * potential (BilateralNaturalComparisons.rightReflected R) 1 = 1 := by
    simpa [BilateralNaturalComparisons.rightReflected] using hr
  have hl' : R.death 0 * potential (BilateralNaturalComparisons.leftReflected R) 1 = 1 := by
    simpa [BilateralNaturalComparisons.leftReflected] using hl
  have hzero : bilateralValue R 0 = 0 := by simp [bilateralValue]
  rw [hzero,sub_zero,sub_zero]
  change R.birth 0 * bilateralValue R ((1 : ℕ) : ℤ) +
    R.death 0 * bilateralValue R (-((1 : ℕ) : ℤ)) = 2
  rw [bilateralValue_nat,bilateralValue_neg_nat,hr',hl']
  norm_num

/-- A proper two-sided potential from the four literal natural-boundary
series, with generator bound2 (exact drift1 away from0 and drift2 at0). -/
def bilateralPotential (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) : SitePotential .bilateral R where
  value := bilateralValue R
  nonneg x := add_nonneg
    (potential_nonneg (BilateralNaturalComparisons.right_positive hR hL) x.toNat)
    (potential_nonneg (BilateralNaturalComparisons.left_positive hR hL) (-x).toNat)
  proper M := by
    have hgR := potential_tendsto_atTop (BilateralNaturalComparisons.right_positive hR hL)
      (BilateralNaturalComparisons.right_naturalHalfLine hR hL hN)
    have hgL := potential_tendsto_atTop (BilateralNaturalComparisons.left_positive hR hL)
      (BilateralNaturalComparisons.left_naturalHalfLine hR hL hN)
    obtain ⟨Br,hBr⟩ := tendsto_atTop_atTop.1 hgR M
    obtain ⟨Bl,hBl⟩ := tendsto_atTop_atTop.1 hgL M
    refine ⟨max Br Bl,fun x _ hx => ?_⟩
    by_cases hx0 : 0 ≤ x
    · have hB : (Br : ℤ) ≤ x := by
        rw [abs_of_nonneg hx0] at hx
        have hmax : (Br : ℤ) ≤ (max Br Bl : ℕ) := by exact_mod_cast le_max_left Br Bl
        exact hmax.trans hx
      have hnat : Br ≤ x.toNat := by have := Int.toNat_of_nonneg hx0; omega
      exact (hBr _ hnat).trans (le_add_of_nonneg_right
        (potential_nonneg (BilateralNaturalComparisons.left_positive hR hL) (-x).toNat))
    · have hxn : 0 ≤ -x := by omega
      have hB : (Bl : ℤ) ≤ -x := by
        rw [abs_of_neg (lt_of_not_ge hx0)] at hx
        have hmax : (Bl : ℤ) ≤ (max Br Bl : ℕ) := by exact_mod_cast le_max_right Br Bl
        exact hmax.trans hx
      have hnat : Bl ≤ (-x).toNat := by have := Int.toNat_of_nonneg hxn; omega
      exact (hBl _ hnat).trans (le_add_of_nonneg_left
        (potential_nonneg (BilateralNaturalComparisons.right_positive hR hL) x.toNat))
  bound := 2
  bound_nonneg := by norm_num
  drift_le x _ := by
    rw [ite_eq_left (show InLattice .bilateral (x-1) from Or.inl rfl)]
    cases x with
    | ofNat n =>
      cases n with
      | zero => exact le_of_eq (bilateral_drift_zero R hR hL)
      | succ n => exact (bilateral_drift_pos R hR hL n).le.trans (by norm_num)
    | negSucc n =>
      exact (bilateral_drift_neg R hR hL n).le.trans (by norm_num)

/-- Proper bounded-drift potential for each admissible original BaseRates
on its full source lattice, without a global bound on any jump rate. -/
def BaseRates.originalPotential {L : Lattice} (R : BaseRates L) : SitePotential L R.rates := by
  cases L with
  | halfLine => exact originalHalfLine R.rates R.admissible.1 rfl R.admissible.2
  | bilateral => exact bilateralPotential R.rates R.admissible.1 rfl R.admissible.2

/-- Proper bounded-drift potential for the physical dual rates. At zero on
the half-line, only the generator's prohibited down attempt is blocked. -/
def BaseRates.dualPotential {L : Lattice} (R : BaseRates L) : SitePotential L (dualRates R.rates) := by
  cases L with
  | halfLine => exact dualHalfLine R.rates R.admissible.1 R.admissible.2
  | bilateral =>
    exact bilateralPotential (dualRates R.rates)
      (BilateralDualNatural.dual_positive R.admissible.1 rfl) rfl
      (BilateralDualNatural.dual_naturalBilateral R.admissible.1 rfl R.admissible.2)

/-- Uniform interface for the physical rate choice used by an array row. -/
def BaseRates.sitePotential {L : Lattice} (R : BaseRates L) (dual : Bool) :
    SitePotential L (activeRates R.rates dual) := by
  cases dual
  · exact R.originalPotential
  · exact R.dualPotential

#print axioms halfLineComparison
#print axioms originalHalfLine
#print axioms dualHalfLine
#print axioms bilateralPotential
#print axioms BaseRates.originalPotential
#print axioms BaseRates.dualPotential
#print axioms BaseRates.sitePotential

end KM.GeneralGibbs
