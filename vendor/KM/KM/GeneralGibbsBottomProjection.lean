module

public import KM.GeneralGibbsBottom
public import KM.GeneralGibbsGlobalProjection

/-! Projection of the actual §3 array onto its original bottom chain.
The initial law of that chain is the actual bottom marginal. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open DetStructures (CountingProbability countingPushforward fdd)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

def bottomChamberEquiv (L : Lattice) (A : Layout) : LegalState L A 1 ≃ Chamber L 1 :=
  (bottomEquiv L A).trans (LinkIntertwining.oneEquiv L)

private theorem countingPushforward_equiv {X Y : Type*} (e : X ≃ Y) (w : X → ℝ) (x : Y) :
    countingPushforward e w x = w (e.symm x) := by
  classical
  unfold countingPushforward
  rw [tsum_eq_single (e.symm x)]
  · simp
  · intro a ha
    have h : e a ≠ x := fun h => ha (e.eq_symm_apply.mpr h)
    simp [h]

private theorem fdd_bottom_relabel (D : BaseRates L) (w : LegalState L A 1 → ℝ)
    {m : ℕ} (t : Fin (m+1) → ℝ) (z : Fin (m+1) → Chamber L 1) :
    fdd (minimalKernel (fun _ => D.rates)) w t (fun j => (bottomChamberEquiv L A).symm (z j)) =
      fdd (bottomKernel D) (countingPushforward (bottomChamberEquiv L A) w) t z := by
  classical
  let e := bottomChamberEquiv L A
  have he (s : ℝ) (a b : LegalState L A 1) :
      minimalKernel (fun _ => D.rates) s a b = bottomKernel D s (e a) (e b) :=
    minimalKernel_bottom D s a b
  change fdd _ w t (fun j => e.symm (z j)) = fdd _ (countingPushforward e w) t z
  unfold fdd
  simp only [he, Equiv.apply_symm_apply, countingPushforward_equiv]
  congr 1
  simpa only [Equiv.apply_symm_apply] using
    (e.symm.tsum_eq (fun a => w a * bottomKernel D (t 0) (e a) (z 0))).symm

/-- Whole finite-dimensional bottom-path law for any admissible initial array
distribution. Only the first row's rates determine its transition matrix. -/
theorem globalPathLawFrom_bottom_row (D : BaseRates L) (R : Fin (d+1) → Rates)
    (h0 : R 0 = D.rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) {w : LegalState L A (d+1) → ℝ}
    (hw : CountingProbability w) :
    RowPathFDD (globalPathLawFrom R hR P w) w
      (bottomChamberEquiv L A ∘ restrictLegal (Nat.succ_le_succ (Nat.zero_le d))) (bottomKernel D) := by
  let h : 1 ≤ d+1 := Nat.succ_le_succ (Nat.zero_le d)
  let π : LegalState L A (d+1) → LegalState L A 1 := restrictLegal h
  let e := bottomChamberEquiv L A
  let p := e ∘ π
  let S (_ : Fin 1) := D.rates
  let v := countingPushforward π w
  let ν := globalPathLawFrom S (fun _ => D.physical) (fun _ => D.originalPotential) v
  let μ := globalPathLawFrom R hR P w
  let restrictPath := NaturalAlternatingHorizon.mapStates π
  have hp : Measurable restrictPath :=
    NaturalAlternatingHorizon.mapStates_measurable (measurable_of_countable _)
  have hRS (l : Fin 1) : S l = R (Fin.castLE h l) := by
    rw [show l = 0 from Subsingleton.elim _ _, show Fin.castLE h (0 : Fin 1) = 0 from rfl]
    exact h0.symm
  have hmap : μ.map restrictPath = ν :=
    globalPathLawFrom_map_restrict_of_rates_eq h R S hRS hR (fun _ => D.physical)
      P (fun _ => D.originalPotential) hw
  have hv : CountingProbability v := DetStructures.countingPushforward_countingProbability π hw
  intro m u hu z
  let E : Set (ArrayPath L A 1) := {f | (fun j => PathSpace.eval (u j) f) = fun j => e.symm (z j)}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _) measurable_const
  have hpE : restrictPath ⁻¹' E =
      {f : ArrayPath L A (d+1) | (fun j => p (PathSpace.eval (u j) f)) = z} := by
    ext f
    change ((fun j => π (PathSpace.eval (u j) f)) = fun j => e.symm (z j)) ↔
      (fun j => e (π (PathSpace.eval (u j) f))) = z
    simp only [funext_iff, Equiv.eq_symm_apply]
  have hvE := globalPathLawFrom_arrayPathFDD S (fun _ => D.physical) (fun _ => D.originalPotential) hv
    m u hu (fun j => e.symm (z j))
  change μ {f | (fun j => p (PathSpace.eval (u j) f)) = z} =
    ENNReal.ofReal (fdd (bottomKernel D) (countingPushforward p w) (fun j => (u j : ℝ)) z)
  rw [← hpE, ← Measure.map_apply hp hE, hmap]
  change ν E = _
  rw [show ν E = ENNReal.ofReal (fdd (minimalKernel S) v (fun j => (u j : ℝ))
    (fun j => e.symm (z j))) from hvE, fdd_bottom_relabel]
  congr 1
  exact congrArg (fun v' => fdd (bottomKernel D) v' (fun j => (u j : ℝ)) z)
    (funext (DetStructures.MarkovFunctions.countingPushforward_comp π e hw))

private theorem increasing_bottom_projection {n : ℕ} (a : LegalState L .increasing (n+1)) :
    bottomChamberEquiv L .increasing (restrictLegal (show 1 ≤ n+1 by omega) a) =
      ((increasingStateEquiv L n).symm a).row 0 := by
  let x := (increasingStateEquiv L n).symm a
  apply (LinkIntertwining.oneEquiv L).symm.injective
  change bottomSite (restrictLegal _ a) = (x.row 0).val 0
  apply Subtype.ext
  have h := congrArg (fun b : LegalState L .increasing (n+1) => b.val 0 0)
    ((increasingStateEquiv L n).apply_symm_apply a)
  change ((x.row 0).val 0).val = a.val 0 0 at h
  exact h.symm

private theorem alternating_bottom_projection {n : ℕ} (a : LegalState L .alternating (2*n+1)) :
    bottomChamberEquiv L .alternating (restrictLegal (show 1 ≤ 2*n+1 by omega) a) =
      ((alternatingStateEquiv L n).symm a).odd 0 := by
  let x := (alternatingStateEquiv L n).symm a
  apply (LinkIntertwining.oneEquiv L).symm.injective
  change bottomSite (restrictLegal _ a) = (x.odd 0).val 0
  apply Subtype.ext
  have h := congrArg (fun b : LegalState L .alternating (2*n+1) => b.val 0 0)
    ((alternatingStateEquiv L n).apply_symm_apply a)
  have hgrid : ((alternatingStateEquiv L n) x).val 0 0 = ((x.odd 0).val 0).val := by
    change padRow (alternatingRows x 0) 0 = _
    simp [alternatingRows, padRow, Layout.size_zero]
    rfl
  exact (hgrid.symm.trans h).symm

theorem Increasing.gibbsPathLaw_bottom_row {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
      (fun a => ((increasingStateEquiv L n).symm a).row 0) (bottomKernel D.bottom) := by
  have hb := globalPathLawFrom_bottom_row D.bottom D.freeRates
    (by simp [Increasing.freeRates]) D.freeRates_physical D.sitePotentials (D.legalGibbsMass_probability hw)
  simpa only [Increasing.gibbsPathLaw, Fin.val_zero, Nat.zero_add, Function.comp_def, increasing_bottom_projection] using hb

theorem Alternating.gibbsPathLaw_bottom_row {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
      (fun a => ((alternatingStateEquiv L n).symm a).odd 0) (bottomKernel D.bottom) := by
  have hb := globalPathLawFrom_bottom_row D.bottom D.freeRates
    (by simp [Alternating.freeRates]) D.freeRates_physical D.sitePotentials (D.legalGibbsMass_probability hw)
  simpa only [Alternating.gibbsPathLaw, Fin.val_zero, Nat.zero_add, Function.comp_def, alternating_bottom_projection] using hb

/-- At depth one the bottom chamber is the whole array, so its scalar
evolution is the endpoint evolution of the complete Gibbs law. -/
private theorem oneRow_endpoint_of_projection
    (μ : Measure (ArrayPath L A 1)) (D : BaseRates L) (w : Chamber L 1 → ℝ)
    (h : RowPathFDD μ (w ∘ bottomChamberEquiv L A) (bottomChamberEquiv L A) (bottomKernel D))
    (t : ℝ≥0) (a : LegalState L A 1) :
    μ {f | PathSpace.eval (t : ℝ) f = a} =
      ENNReal.ofReal (evolveTop w (bottomKernel D) t (bottomChamberEquiv L A a)) := by
  let e := bottomChamberEquiv L A
  have h₀ := h 0 (fun _ => t) monotone_const (fun _ => e a)
  have he : {f : ArrayPath L A 1 | (fun _ : Fin 1 => e (PathSpace.eval (t : ℝ) f)) =
      (fun _ => e a)} = {f | PathSpace.eval (t : ℝ) f = a} := by
    ext f
    exact ⟨fun hf => e.injective (congrFun hf 0), fun hf => funext fun _ => congrArg e hf⟩
  rw [he] at h₀
  simpa only [fdd, Fin.prod_univ_zero, mul_one, countingPushforward_equiv,
    Function.comp_apply, Equiv.apply_symm_apply, e, evolveTop] using h₀

private theorem increasing0_bottom (a : LegalState L .increasing 1) :
    ((increasingStateEquiv L 0).symm a).row 0 = bottomChamberEquiv L .increasing a := by
  have h := increasing_bottom_projection (L := L) (n := 0) a
  exact h.symm

private theorem alternating0_bottom (a : LegalState L .alternating 1) :
    ((alternatingStateEquiv L 0).symm a).odd 0 = bottomChamberEquiv L .alternating a := by
  have h := alternating_bottom_projection (L := L) (n := 0) a
  exact h.symm

private theorem increasing0_legalGibbsMass (D : Increasing L 0) (w : Chamber L 1 → ℝ) :
    D.legalGibbsMass w = w ∘ bottomChamberEquiv L .increasing := by
  funext a
  simp only [Increasing.legalGibbsMass, Function.comp_apply, Increasing.gibbsMass,
    Fin.prod_univ_zero, mul_one]
  exact congrArg w (increasing0_bottom a)

private theorem alternating0_legalGibbsMass (D : Alternating L 0) (w : Chamber L 1 → ℝ) :
    D.legalGibbsMass w = w ∘ bottomChamberEquiv L .alternating := by
  funext a
  simp only [Alternating.legalGibbsMass, Function.comp_apply, Alternating.gibbsMass,
    Fin.prod_univ_zero, mul_one]
  exact congrArg w (alternating0_bottom a)

theorem Increasing.gibbsPathLaw_endpoint_zeroDepth (D : Increasing L 0)
    {w : Chamber L 1 → ℝ} (hw : CountingProbability w) (t : ℝ≥0) (a : LegalState L .increasing 1) :
    D.gibbsPathLaw w {f | PathSpace.eval (t : ℝ) f = a} =
      ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel t) a) := by
  have h := D.gibbsPathLaw_bottom_row hw
  rw [increasing0_legalGibbsMass D w] at h
  simp_rw [increasing0_bottom] at h
  rw [increasing0_legalGibbsMass]
  exact oneRow_endpoint_of_projection (D.gibbsPathLaw w) D.bottom w h t a

theorem Alternating.gibbsPathLaw_endpoint_zeroDepth (D : Alternating L 0)
    {w : Chamber L 1 → ℝ} (hw : CountingProbability w) (t : ℝ≥0) (a : LegalState L .alternating 1) :
    D.gibbsPathLaw w {f | PathSpace.eval (t : ℝ) f = a} =
      ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel t) a) := by
  have h := D.gibbsPathLaw_bottom_row hw
  rw [alternating0_legalGibbsMass D w] at h
  simp_rw [alternating0_bottom] at h
  rw [alternating0_legalGibbsMass]
  exact oneRow_endpoint_of_projection (D.gibbsPathLaw w) D.bottom w h t a

end KM.GeneralGibbs
