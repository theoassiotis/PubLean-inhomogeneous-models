module

public import KM.GeneralGibbsGlobal
public import KM.GeneralGibbsStatements

/-! The §3 array may start from an arbitrary counting probability,
in particular the Gibbs product with a prescribed top-row law. -/

@[expose] public section

noncomputable section

open MeasureTheory
open DetStructures (CountingProbability fdd)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Start the literal array by drawing its initial admissible state. -/
def globalPathLawFrom (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (w : LegalState L A d → ℝ) :
    Measure (ArrayPath L A d) :=
  Measure.sum (fun a => ENNReal.ofReal (w a) • globalLaw R hR P a)

theorem globalPathLawFrom_probability (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) {w : LegalState L A d → ℝ} (hw : CountingProbability w) :
    IsProbabilityMeasure (globalPathLawFrom R hR P w) := by
  constructor
  rw [globalPathLawFrom, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw.1 hw.2.1, hw.2.2, ENNReal.ofReal_one]

theorem globalPathLawFrom_arrayPathFDD (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) {w : LegalState L A d → ℝ} (hw : CountingProbability w) :
    ArrayPathFDD (globalPathLawFrom R hR P w) R w := by
  intro m u hu z
  have hM : MeasurableSet {f : ArrayPath L A d | (fun j => PathSpace.eval (u j) f) = z} :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _) measurable_const
  rw [globalPathLawFrom, Measure.sum_apply _ hM]
  simp only [Measure.smul_apply, smul_eq_mul, globalLaw_fdd R hR P _ u hu z]
  simp_rw [DetStructures.Path.fdd_delta, ← ENNReal.ofReal_mul (hw.1 _), ← mul_assoc]
  let q := ∏ j : Fin m, minimalKernel R ((u j.succ : ℝ) - u j.castSucc) (z j.castSucc) (z j.succ)
  have hK := minimalKernel_stochasticSemigroup (A := A) R hR P
  have hprob (s : ℝ) (hs : 0 ≤ s) (a : LegalState L A d) : CountingProbability (minimalKernel R s a) :=
    ⟨hK.1 s hs a, hK.2.1 s hs a⟩
  have hq : 0 ≤ q := Finset.prod_nonneg fun j _ =>
    hK.1 _ (sub_nonneg.mpr (show (u j.castSucc : ℝ) ≤ u j.succ from hu j.castSucc_le_succ)) _ _
  have hn (a : LegalState L A d) : 0 ≤ w a * minimalKernel R (u 0) a (z 0) :=
    mul_nonneg (hw.1 a) (hK.1 _ (u 0).2 _ _)
  have hs : Summable (fun a => w a * minimalKernel R (u 0) a (z 0)) :=
    Summable.of_nonneg_of_le hn
      (fun a => mul_le_of_le_one_right (hw.1 a)
        (DetStructures.countingProbability_le_one (hprob _ (u 0).2 a) _)) hw.2.1
  change (∑' a, ENNReal.ofReal ((w a * minimalKernel R (u 0) a (z 0)) * q)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hn a) hq) (hs.mul_right q),
    tsum_mul_right, fdd]
  rfl

def Increasing.gibbsPathLaw {n : ℕ} (D : Increasing L n)
    (w : Chamber L (n+1) → ℝ) : Measure (ArrayPath L .increasing (n+1)) :=
  globalPathLawFrom D.freeRates D.freeRates_physical D.sitePotentials (D.legalGibbsMass w)

def Alternating.gibbsPathLaw {n : ℕ} (D : Alternating L n)
    (w : Chamber L (n+1) → ℝ) : Measure (ArrayPath L .alternating (2*n+1)) :=
  globalPathLawFrom D.freeRates D.freeRates_physical D.sitePotentials (D.legalGibbsMass w)

theorem Increasing.gibbsPathLaw_probability {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    IsProbabilityMeasure (D.gibbsPathLaw w) :=
  globalPathLawFrom_probability D.freeRates D.freeRates_physical D.sitePotentials
    (D.legalGibbsMass_probability hw)

theorem Alternating.gibbsPathLaw_probability {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    IsProbabilityMeasure (D.gibbsPathLaw w) :=
  globalPathLawFrom_probability D.freeRates D.freeRates_physical D.sitePotentials
    (D.legalGibbsMass_probability hw)

theorem Increasing.gibbsPathLaw_arrayPathFDD {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    ArrayPathFDD (D.gibbsPathLaw w) D.freeRates (D.legalGibbsMass w) :=
  globalPathLawFrom_arrayPathFDD D.freeRates D.freeRates_physical D.sitePotentials
    (D.legalGibbsMass_probability hw)

theorem Alternating.gibbsPathLaw_arrayPathFDD {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    ArrayPathFDD (D.gibbsPathLaw w) D.freeRates (D.legalGibbsMass w) :=
  globalPathLawFrom_arrayPathFDD D.freeRates D.freeRates_physical D.sitePotentials
    (D.legalGibbsMass_probability hw)

end KM.GeneralGibbs
