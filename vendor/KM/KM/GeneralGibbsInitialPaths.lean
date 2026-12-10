module

public import KM.GeneralGibbsSourceBounds
public import KM.GeneralGibbsStateEquiv
public import KM.GeneralGibbsProbability

/-! The bounded clock array started from the full Gibbs product of an
arbitrary top probability mass, on the same path carrier as its generator. -/

@[expose] public section

noncomputable section

open MeasureTheory
open DetStructures (CountingProbability delta fdd)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

def boundedPathLawFrom (E : BoundedArrayRates L A d) (ν : LegalState L A d → ℝ) :
    Measure (PathSpace.Space (LegalState L A d)) :=
  Measure.sum (fun a => ENNReal.ofReal (ν a) • boundedPathLaw E a)

theorem boundedPathLawFrom_probability (E : BoundedArrayRates L A d)
    {ν : LegalState L A d → ℝ} (hν : CountingProbability ν) :
    IsProbabilityMeasure (boundedPathLawFrom E ν) := by
  constructor
  rw [boundedPathLawFrom, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hν.1 hν.2.1, hν.2.2, ENNReal.ofReal_one]

theorem boundedPathLawFrom_fdd (E : BoundedArrayRates L A d)
    {ν : LegalState L A d → ℝ} (hν : CountingProbability ν) {m : ℕ}
    (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (z : Fin (m+1) → LegalState L A d) :
    boundedPathLawFrom E ν {f | (fun j => PathSpace.eval (t j) f) = z} =
      ENNReal.ofReal (fdd (kernel E) ν (fun j => (t j : ℝ)) z) := by
  have hM : MeasurableSet {f : PathSpace.Space (LegalState L A d) |
      (fun j => PathSpace.eval (t j) f) = z} :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun j => PathSpace.measurable_eval _) measurable_const
  rw [boundedPathLawFrom, Measure.sum_apply _ hM]
  simp only [Measure.smul_apply, smul_eq_mul, boundedPathLaw_fdd E _ t ht z]
  simp_rw [DetStructures.Path.fdd_delta, ← ENNReal.ofReal_mul (hν.1 _), ← mul_assoc]
  let q := ∏ j : Fin m, kernel E ((t j.succ : ℝ) - t j.castSucc) (z j.castSucc) (z j.succ)
  have hK := kernel_stochasticSemigroup E
  have hd (s : ℝ) (hs : 0 ≤ s) (a : LegalState L A d) :
      CountingProbability (kernel E s a) := ⟨hK.1 s hs a, hK.2.1 s hs a⟩
  have hq : 0 ≤ q := Finset.prod_nonneg fun j _ =>
    hK.1 _ (sub_nonneg.mpr (show (t j.castSucc : ℝ) ≤ t j.succ from ht j.castSucc_le_succ)) _ _
  have hn (a : LegalState L A d) : 0 ≤ ν a * kernel E (t 0) a (z 0) :=
    mul_nonneg (hν.1 a) (hK.1 _ (t 0).prop _ _)
  have hs : Summable (fun a => ν a * kernel E (t 0) a (z 0)) :=
    Summable.of_nonneg_of_le hn
      (fun a => mul_le_of_le_one_right (hν.1 a)
        (DetStructures.countingProbability_le_one (hd _ (t 0).prop a) _)) hν.2.1
  change (∑' a, ENNReal.ofReal ((ν a * kernel E (t 0) a (z 0)) * q)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hn a) hq) (hs.mul_right q),
    tsum_mul_right, fdd]

private theorem probability_comp_equiv {α β : Type*} (e : α ≃ β) {w : β → ℝ}
    (hw : CountingProbability w) : CountingProbability (w ∘ e) := by
  have hs : HasSum w 1 := hw.2.2 ▸ hw.2.1.hasSum
  have h := e.hasSum_iff.2 hs
  exact ⟨fun a => hw.1 (e a), h.summable, h.tsum_eq⟩

def Increasing.legalGibbsMass {n : ℕ} (D : Increasing L n)
    (w : Chamber L (n+1) → ℝ) : LegalState L .increasing (n+1) → ℝ :=
  D.gibbsMass w ∘ (increasingStateEquiv L n).symm

def Alternating.legalGibbsMass {n : ℕ} (D : Alternating L n)
    (w : Chamber L (n+1) → ℝ) : LegalState L .alternating (2*n+1) → ℝ :=
  D.gibbsMass w ∘ (alternatingStateEquiv L n).symm

theorem Increasing.legalGibbsMass_probability {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.legalGibbsMass w) :=
  probability_comp_equiv _ (D.gibbsMass_probability hw)

theorem Alternating.legalGibbsMass_probability {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.legalGibbsMass w) :=
  probability_comp_equiv _ (D.gibbsMass_probability hw)

end KM.GeneralGibbs
