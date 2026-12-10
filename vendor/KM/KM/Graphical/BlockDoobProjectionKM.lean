module

public import KM.Graphical.BlockDoobProjectionAlgebra
public import KM.AdmissibleDoobHorizon
public import KM.Graphical.AdmissibleKilledCemeteryMarkov
public import KM.Graphical.CoalescingCDF

/-! The killed chamber kernel and its positive-eigenfunction transform on
both source lattices. These are the single-level kernels in §2.3. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal

namespace KM.Graphical.BlockDoobProjectionKM

open AdmissibleKilledProcess
open BlockDoobProjectionAlgebra (kernel_stochasticSemigroup)
open RecursiveHarmonic (hasSum_of_ofReal_tsum)

private theorem chamberLive_injective (R : Rates) (n : ℕ) :
    Function.Injective (@chamberLive R n) := by
  intro x y h
  simpa only [liveChamber_chamberLive] using congrArg liveChamber h

private def liveEquiv (R : Rates) (n : ℕ) :
    Chamber R.lattice n ≃ {z : AdmissibleKilledProcess.State R n // z ≠ none} where
  toFun x := ⟨some (chamberLive x), by simp⟩
  invFun z := match hz : z.val with
    | none => False.elim (z.property hz)
    | some w => liveChamber w
  left_inv x := by simp [liveChamber_chamberLive]
  right_inv := by
    rintro ⟨z,hz⟩
    cases z with
    | none => exact (hz rfl).elim
    | some w => rfl

private theorem mass_of_live (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (t : ℝ≥0) {n : ℕ} (x y : Chamber R.lattice n) :
    AdmissibleKilledCemeteryMarkov.kernel R dual t (some (chamberLive x)) (some (chamberLive y)) =
      ENNReal.ofReal (kmDet R dual t x y) := by
  simpa only [AdmissibleKilledCemeteryMarkov.kernel, AdmissibleKilledCemeteryMarkov.pathLaw,
    liveChamber_chamberLive] using
    AdmissibleKilledKM.cadlagLaw_liveEndpoint_eq_kmDet R hA dual x y t t.2

theorem kmDet_nonneg (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) {n : ℕ} (x y : Chamber R.lattice n) :
    0 ≤ kmDet R dual t x y :=
  CoalescingCDF.kmDet_nonneg R hA dual x y ⟨t, ht⟩

theorem kmDet_zero (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) :
    kmDet R dual 0 x y = DetStructures.delta x y := by
  have hm := (mass_of_live R hA dual 0 x y).symm.trans
    (AdmissibleKilledCemeteryMarkov.kernel_zero R hA dual (some (chamberLive x)) (some (chamberLive y)))
  rw [NNReal.coe_zero] at hm
  have h := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (kmDet_nonneg R hA dual 0 le_rfl x y)] at h
  by_cases he : x = y <;> simpa [Option.some.injEq, (chamberLive_injective R n).eq_iff,
    DetStructures.delta, eq_comm (a := y) (b := x), he] using h

theorem kmDet_add (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) {n : ℕ} (x y : Chamber R.lattice n) :
    HasSum (fun z => kmDet R dual s x z * kmDet R dual t z y) (kmDet R dual (s+t) x y) := by
  apply hasSum_of_ofReal_tsum _ _
    (fun z => mul_nonneg (kmDet_nonneg R hA dual s hs x z) (kmDet_nonneg R hA dual t ht z y))
    (kmDet_nonneg R hA dual (s+t) (add_nonneg hs ht) x y)
  let st : ℝ≥0 := ⟨s, hs⟩
  let dt : ℝ≥0 := ⟨t, ht⟩
  let f (z : AdmissibleKilledProcess.State R n) :=
    AdmissibleKilledCemeteryMarkov.kernel R dual st (some (chamberLive x)) z *
    AdmissibleKilledCemeteryMarkov.kernel R dual dt z (some (chamberLive y))
  have hf (z : Chamber R.lattice n) :
      ENNReal.ofReal (kmDet R dual s x z * kmDet R dual t z y) =
        f (some (chamberLive z)) := by
    rw [ENNReal.ofReal_mul (kmDet_nonneg R hA dual s hs x z)]
    unfold f
    rw [mass_of_live R hA, mass_of_live R hA]
    rfl
  have hnever : Function.support f ⊆ {z | z ≠ none} := by
    intro z hz hznone
    subst z
    exact hz (by simp [f, AdmissibleKilledCemeteryMarkov.kernel_none])
  have hCK := AdmissibleKilledCemeteryMarkov.kernel_comp R hA dual st dt
    (some (chamberLive x)) (some (chamberLive y))
  have hduration : ((st+dt : ℝ≥0) : ℝ) = s+t := NNReal.coe_add st dt
  rw [mass_of_live R hA, hduration] at hCK
  calc
    _ = ∑' z : Chamber R.lattice n, f (some (chamberLive z)) := tsum_congr hf
    _ = ∑' z : {a : AdmissibleKilledProcess.State R n // a ≠ none}, f z.val :=
      (liveEquiv R n).tsum_eq (fun z => f z.val)
    _ = ∑' z : AdmissibleKilledProcess.State R n, f z := tsum_subtype_eq_of_support_subset hnever
    _ = _ := hCK

/-- Same single-level Doob kernel as the terminal-density construction. -/
theorem doobKernel_eq_horizon_kernel (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c t : ℝ) (x y : Chamber R.lattice n) :
    BlockDoobProjectionAlgebra.kernel (kmDet R dual) h c t x y =
      AdmissibleDoobHorizon.kernel R dual h c t x y := by
  unfold BlockDoobProjectionAlgebra.kernel DoobTransform.scale
    AdmissibleDoobHorizon.kernel AdmissibleDoobHorizon.coeff
  simp only [div_eq_mul_inv]
  ring

theorem stochasticSemigroup (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : AdmissibleDoobHorizon.Eigenfunction R dual h c) :
    DetStructures.StochasticSemigroup (BlockDoobProjectionAlgebra.kernel (kmDet R dual) h c) :=
  kernel_stochasticSemigroup _ h c (fun t ht => kmDet_nonneg R hA dual t ht) he.1 he.2
    (kmDet_zero R hA dual) (fun s t hs ht => kmDet_add R hA dual s t hs ht)

#print axioms kmDet_add
#print axioms stochasticSemigroup

end KM.Graphical.BlockDoobProjectionKM
