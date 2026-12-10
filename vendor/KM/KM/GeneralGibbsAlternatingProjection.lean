module

public import KM.GeneralGibbsAlternatingInduction
public import KM.GeneralGibbsLinkedPaths

/-! Source row path projections and the Gibbs endpoint law for the
alternating layout. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory
open DetStructures (CountingProbability countingPushforward delta)
open scoped BigOperators ENNReal

namespace KM.GeneralGibbs

open AppendCarrier AppendLift AppendTransfer AdjacentGeometry AdjacentSource

variable {L : Lattice} {n : ℕ}

/-- The odd top row of the full source array. -/
def alternatingTopRow (a : LegalState L .alternating (2*n+1)) : Chamber L (n+1) :=
  ((alternatingStateEquiv L n).symm a).odd (Fin.last n)

/-- The even top row of the intermediate prefix. -/
def alternatingEvenTopRow (a : LegalState L .alternating (2*n+2)) : Chamber L (n+1) :=
  rowEquiv (alternatingEvenSize n) (canonicalTop a)

def Alternating.topGibbsLink (D : Alternating L n) (x : Chamber L (n+1)) :
    LegalState L .alternating (2*n+1) → ℝ := D.legalGibbsMass (delta x)

def Alternating.evenTopGibbsLink (D : Alternating L (n+1)) (x : Chamber L (n+1)) :
    LegalState L .alternating (2*n+2) → ℝ :=
  D.evenPrefixLink ((rowEquiv (alternatingEvenSize n)).symm x)

theorem Alternating.topGibbsLink_probability (D : Alternating L n) (x : Chamber L (n+1)) :
    CountingProbability (D.topGibbsLink x) :=
  D.legalGibbsMass_probability (DetStructures.delta_countingProbability _)

theorem Alternating.topGibbsLink_support (D : Alternating L n) (x : Chamber L (n+1))
    (a : LegalState L .alternating (2*n+1)) (h : alternatingTopRow a ≠ x) :
    D.topGibbsLink x a = 0 := by
  unfold Alternating.topGibbsLink Alternating.legalGibbsMass Alternating.gibbsMass
  simp only [Function.comp_apply]
  change delta x (alternatingTopRow a) * _ = 0
  rw [delta, ite_eq_right (Ne.symm h), zero_mul]

theorem Alternating.legalGibbsMass_eq_topGibbsLink (D : Alternating L n)
    (w : Chamber L (n+1) → ℝ) :
    D.legalGibbsMass w = fun a => w (alternatingTopRow a) * D.topGibbsLink (alternatingTopRow a) a := by
  funext a
  unfold Alternating.topGibbsLink Alternating.legalGibbsMass Alternating.gibbsMass alternatingTopRow
  simp only [Function.comp_apply, delta, ite_true, one_mul]

theorem Alternating.evenTopGibbsLink_probability (D : Alternating L (n+1)) (x : Chamber L (n+1)) :
    CountingProbability (D.evenTopGibbsLink x) :=
  D.evenPrefixLink_probability _

theorem Alternating.evenTopGibbsLink_support (D : Alternating L (n+1)) (x : Chamber L (n+1))
    (a : LegalState L .alternating (2*n+2)) (h : alternatingEvenTopRow a ≠ x) :
    D.evenTopGibbsLink x a = 0 :=
  D.evenPrefixLink_support _ _ (fun he => h ((Equiv.eq_symm_apply _).mp he))

private theorem hasSum_of_stochastic_tsum {α : Type*}
    (P : ℝ → α → α → ℝ) (hP : DetStructures.StochasticSemigroup P)
    {w : α → ℝ} (hw : CountingProbability w)
    (t : ℝ) (ht : 0 ≤ t) (b : α) (v : ℝ) (he : (∑' a, w a * P t a b) = v) :
    HasSum (fun a => w a * P t a b) v := by
  rw [← he]
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun a => mul_nonneg (hw.1 a) (hP.1 t ht a b))
    (fun a => mul_le_of_le_one_right (hw.1 a)
      (DetStructures.countingProbability_le_one ⟨hP.1 t ht a, hP.2.1 t ht a⟩ b)) hw.2.1

theorem Alternating.topGibbsLink_intertwining (D : Alternating L n) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber L (n+1)) (b : LegalState L .alternating (2*n+1)) :
    HasSum (fun a => D.topGibbsLink x a * minimalKernel D.freeRates t a b)
      (D.topKernel t x (alternatingTopRow b) * D.topGibbsLink (alternatingTopRow b) b) := by
  let e := rowEquiv (L := L) (alternatingOddSize n)
  have h := D.oddPrefixLink_intertwining hD t ht (e.symm x) b
  have hx : D.oddPrefixLink (e.symm x) = D.topGibbsLink x := by
    change D.topGibbsLink (e (e.symm x)) = _
    rw [e.apply_symm_apply]
  have hb : e (canonicalTop b) = alternatingTopRow b := alternating_odd_canonicalTop (n := n) b
  have hlink : D.oddPrefixLink (canonicalTop b) = D.topGibbsLink (alternatingTopRow b) := by
    change D.topGibbsLink (e (canonicalTop b)) = _
    rw [hb]
  apply hasSum_of_stochastic_tsum _ D.minimalKernel_stochasticSemigroup
    (D.topGibbsLink_probability x) t ht b
  rw [hx, hlink] at h
  have hxe : rowEquiv (alternatingOddSize n) (e.symm x) = x := e.apply_symm_apply x
  erw [hxe, hb] at h
  exact h

theorem Alternating.evenTopGibbsLink_intertwining (D : Alternating L (n+1)) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber L (n+1)) (b : LegalState L .alternating (2*n+2)) :
    HasSum (fun a => D.evenTopGibbsLink x a * minimalKernel D.evenRates t a b)
      ((D.same (Fin.last n)).upperKernel t x (alternatingEvenTopRow b) *
        D.evenTopGibbsLink (alternatingEvenTopRow b) b) := by
  let e := rowEquiv (L := L) (alternatingEvenSize n)
  have h := D.evenPrefixLink_intertwining hD t ht (e.symm x) b
  have hlink : D.evenTopGibbsLink (alternatingEvenTopRow b) b =
      D.evenPrefixLink (canonicalTop b) b := by
    unfold Alternating.evenTopGibbsLink alternatingEvenTopRow
    rw [Equiv.symm_apply_apply]
  apply hasSum_of_stochastic_tsum _ (KM.GeneralGibbs.minimalKernel_stochasticSemigroup D.evenRates
    D.evenRates_physical D.evenRates_sitePotentials) (D.evenTopGibbsLink_probability x) t ht b
  rw [hlink]
  have hxe : rowEquiv (alternatingEvenSize n) (e.symm x) = x := e.apply_symm_apply x
  erw [hxe] at h
  exact h

theorem Alternating.gibbsPathLaw_top_row (D : Alternating L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w) alternatingTopRow D.topKernel := by
  rw [Alternating.gibbsPathLaw, D.legalGibbsMass_eq_topGibbsLink]
  exact globalPathLawFrom_linked_row D.freeRates D.freeRates_physical D.sitePotentials
    alternatingTopRow D.topGibbsLink D.topGibbsLink_probability D.topGibbsLink_support
    D.topKernel (D.topGibbsLink_intertwining hD) hw

theorem Alternating.gibbsPathLaw_endpoint (D : Alternating L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) (t : ℝ) (ht : 0 ≤ t)
    (b : LegalState L .alternating (2*n+1)) :
    D.gibbsPathLaw w {f | PathSpace.eval t f = b} =
      ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel t) b) := by
  rw [Alternating.gibbsPathLaw, D.legalGibbsMass_eq_topGibbsLink w,
    D.legalGibbsMass_eq_topGibbsLink (evolveTop w D.topKernel t)]
  exact globalPathLawFrom_linked_endpoint D.freeRates D.freeRates_physical D.sitePotentials
    alternatingTopRow D.topGibbsLink D.topGibbsLink_probability D.topGibbsLink_support
    D.topKernel (D.topGibbsLink_intertwining hD) hw t ht b

private theorem restrict_append_density {A : Layout} {d m k : ℕ}
    (hlo : A.size d = m) (hhi : A.size (d+1) = k)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (M : CanonicalRow L (A.size (d+1)) → ProjectedState (L := L) (A := A) (d := d) → ℝ)
    (hΛ : ∀ y, CountingProbability (Λ y))
    (hsΛ : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hM : ∀ y, CountingProbability (M y))
    (hsM : ∀ x p, p.val.2 ≠ x → M x p = 0)
    {w : Chamber L k → ℝ} (hw : CountingProbability w) :
    ∃ v : Chamber L m → ℝ, CountingProbability v ∧
      countingPushforward lowerPrefix
        (fun a => w (rowEquiv hhi (canonicalTop a)) * appendPrefixLink Λ M (canonicalTop a) a) =
      fun b => v (rowEquiv hlo (canonicalTop b)) * Λ (canonicalTop b) b := by
  let high := rowEquiv (L := L) hhi
  let low := rowEquiv (L := L) hlo
  let w' := w ∘ high
  have hw' : CountingProbability w' :=
    ⟨fun x => hw.1 (high x), high.summable_iff.mpr hw.2.1, (high.tsum_eq w).trans hw.2.2⟩
  let π (p : ProjectedState (L := L) (A := A) (d := d)) := p.val.1
  let x (p : ProjectedState (L := L) (A := A) (d := d)) := p.val.2
  let ν := countingPushforward π (fun p => w' (x p) * M (x p) p)
  have hν : CountingProbability ν :=
    DetStructures.countingPushforward_countingProbability π
      (DetStructures.MarkovFunctions.linked_countingProbability x M hM hsM hw')
  refine ⟨ν ∘ low.symm,
    ⟨fun y => hν.1 _, low.symm.summable_iff.mpr hν.2.1, (low.symm.tsum_eq ν).trans hν.2.2⟩, ?_⟩
  change countingPushforward lowerPrefix
    (fun a => w' (canonicalTop a) * appendPrefixLink Λ M (canonicalTop a) a) = _
  rw [appendPrefixLink_prefix_countingPushforward Λ M hΛ hsΛ hM hsM hw']
  funext b
  change ν (canonicalTop b) * _ = ν (low.symm (low (canonicalTop b))) * _
  rw [low.symm_apply_apply]

private def Alternating.evenGibbsMass (D : Alternating L (n+1)) (v : Chamber L (n+1) → ℝ)
    (a : LegalState L .alternating (2*n+2)) : ℝ :=
  v (alternatingEvenTopRow a) * D.evenTopGibbsLink (alternatingEvenTopRow a) a

private theorem Alternating.evenGibbsMass_probability (D : Alternating L (n+1))
    {v : Chamber L (n+1) → ℝ} (hv : CountingProbability v) :
    CountingProbability (D.evenGibbsMass v) :=
  DetStructures.MarkovFunctions.linked_countingProbability alternatingEvenTopRow D.evenTopGibbsLink
    D.evenTopGibbsLink_probability D.evenTopGibbsLink_support hv

private theorem Alternating.restrict_odd_initial (D : Alternating L (n+1))
    {w : Chamber L (n+2) → ℝ} (hw : CountingProbability w) :
    ∃ v : Chamber L (n+1) → ℝ, CountingProbability v ∧
      countingPushforward lowerPrefix (D.legalGibbsMass w) = D.evenGibbsMass v := by
  obtain ⟨v, hv, he⟩ := restrict_append_density (alternatingEvenSize n) (alternatingOddSize (n+1))
    D.evenPrefixLink
    (upAdjacentLink (D.up (Fin.last n)) (alternatingOddUp n) (alternatingEvenSize n)
      (alternatingOddSize (n+1))) D.evenPrefixLink_probability D.evenPrefixLink_support
    (upAdjacentLink_probability _ _ _ _) (upAdjacentLink_support _ _ _ _) hw
  refine ⟨v, hv, ?_⟩
  have hleft : D.legalGibbsMass w = fun a => w (rowEquiv (alternatingOddSize (n+1)) (canonicalTop a)) *
      appendPrefixLink D.evenPrefixLink
        (upAdjacentLink (D.up (Fin.last n)) (alternatingOddUp n) (alternatingEvenSize n)
          (alternatingOddSize (n+1))) (canonicalTop a) a := by
    rw [D.legalGibbsMass_eq_topGibbsLink]
    funext a
    have ha : rowEquiv (alternatingOddSize (n+1)) (canonicalTop a) = alternatingTopRow a :=
      alternating_odd_canonicalTop (n := n+1) a
    rw [← ha, ← D.oddPrefixLink_append]
    rfl
  rw [hleft]
  refine he.trans ?_
  funext a
  unfold Alternating.evenGibbsMass Alternating.evenTopGibbsLink alternatingEvenTopRow
  rw [Equiv.symm_apply_apply]

private theorem Alternating.restrict_even_initial (D : Alternating L (n+1))
    {v : Chamber L (n+1) → ℝ} (hv : CountingProbability v) :
    ∃ u : Chamber L (n+1) → ℝ, CountingProbability u ∧
      countingPushforward lowerPrefix (D.evenGibbsMass v) = D.dropPair.legalGibbsMass u := by
  obtain ⟨u, hu, he⟩ := restrict_append_density (alternatingOddSize n) (alternatingEvenSize n)
    D.dropPair.oddPrefixLink
    (sameAdjacentLink (D.same (Fin.last n)) (alternatingEvenSame n)
      (alternatingOddSize n) (alternatingEvenSize n))
    D.dropPair.oddPrefixLink_probability D.dropPair.oddPrefixLink_support
    (sameAdjacentLink_probability _ _ _ _) (sameAdjacentLink_support _ _ _ _) hv
  refine ⟨u, hu, ?_⟩
  have hleft : D.evenGibbsMass v =
      fun a => v (rowEquiv (alternatingEvenSize n) (canonicalTop a)) *
        D.evenPrefixLink (canonicalTop a) a := by
    funext a
    unfold Alternating.evenGibbsMass Alternating.evenTopGibbsLink alternatingEvenTopRow
    rw [Equiv.symm_apply_apply]
  rw [hleft, show countingPushforward lowerPrefix
      (fun a => v (rowEquiv (alternatingEvenSize n) (canonicalTop a)) * D.evenPrefixLink (canonicalTop a) a) =
      fun b => u (rowEquiv (alternatingOddSize n) (canonicalTop b)) *
        D.dropPair.oddPrefixLink (canonicalTop b) b from he, D.dropPair.legalGibbsMass_eq_topGibbsLink]
  funext b
  have hb : rowEquiv (alternatingOddSize n) (canonicalTop b) = alternatingTopRow b :=
    alternating_odd_canonicalTop (n := n) b
  rw [← hb]
  rfl

/-- Every nonbottom row has its specified source semigroup under the actual
global law initialized from the Gibbs product. -/
theorem Alternating.gibbsPathLaw_rows (D : Alternating L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    (∀ i : Fin n, RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
      (fun a => ((alternatingStateEquiv L n).symm a).even i) (D.same i).upperKernel) ∧
    (∀ i : Fin n, RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
      (fun a => ((alternatingStateEquiv L n).symm a).odd i.succ) (D.up i).upperKernel) := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v, hv, hᵥ⟩ := D.restrict_odd_initial hw
    obtain ⟨u, hu, hᵤ⟩ := D.restrict_even_initial hv
    have hprev := ih D.dropPair (D.dropPair_compatible hD) hu
    have heven : RowPathFDD
        (globalPathLawFrom D.evenRates D.evenRates_physical D.evenRates_sitePotentials (D.evenGibbsMass v))
        (D.evenGibbsMass v) alternatingEvenTopRow (D.same (Fin.last n)).upperKernel :=
      globalPathLawFrom_linked_row D.evenRates D.evenRates_physical D.evenRates_sitePotentials
        alternatingEvenTopRow D.evenTopGibbsLink D.evenTopGibbsLink_probability
        D.evenTopGibbsLink_support (D.same (Fin.last n)).upperKernel
        (D.evenTopGibbsLink_intertwining hD) hv
    have liftEven {k : ℕ} (π : LegalState L .alternating (2*n+2) → Chamber L k)
        (P : ℝ → Chamber L k → Chamber L k → ℝ)
        (h : RowPathFDD
          (globalPathLawFrom D.evenRates D.evenRates_physical D.evenRates_sitePotentials
            (D.evenGibbsMass v)) (D.evenGibbsMass v) π P) :
        RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w) (π ∘ lowerPrefix) P := by
      apply globalPathLawFrom_row_of_restrict (Nat.le_succ (2*n+2)) D.freeRates D.evenRates
        (fun _ => rfl) D.freeRates_physical D.evenRates_physical D.sitePotentials
        D.evenRates_sitePotentials π P (D.legalGibbsMass_probability hw)
      change RowPathFDD
        (globalPathLawFrom D.evenRates D.evenRates_physical D.evenRates_sitePotentials
          (countingPushforward lowerPrefix (D.legalGibbsMass w)))
        (countingPushforward lowerPrefix (D.legalGibbsMass w)) π P
      exact hᵥ.symm ▸ h
    have liftOdd {k : ℕ} (π : LegalState L .alternating (2*n+1) → Chamber L k)
        (P : ℝ → Chamber L k → Chamber L k → ℝ)
        (h : RowPathFDD (D.dropPair.gibbsPathLaw u) (D.dropPair.legalGibbsMass u) π P) :
        RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w) ((π ∘ lowerPrefix) ∘ lowerPrefix) P := by
      apply liftEven
      apply globalPathLawFrom_row_of_restrict (Nat.le_succ (2*n+1)) D.evenRates D.dropPair.freeRates
        (congrFun D.dropPair_freeRates) D.evenRates_physical D.dropPair.freeRates_physical
        D.evenRates_sitePotentials D.dropPair.sitePotentials π P (D.evenGibbsMass_probability hv)
      change RowPathFDD
        (globalPathLawFrom D.dropPair.freeRates D.dropPair.freeRates_physical D.dropPair.sitePotentials
          (countingPushforward lowerPrefix (D.evenGibbsMass v)))
        (countingPushforward lowerPrefix (D.evenGibbsMass v)) π P
      rwa [hᵤ]
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Function.comp_def, alternatingEvenTopRow, alternating_even_canonicalTop] using
          liftEven alternatingEvenTopRow _ heven
      · simpa only [Function.comp_def, alternating_even_dropPair, Alternating.dropPair, Fin.val_castSucc] using
          liftOdd _ _ (hprev.1 j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact D.gibbsPathLaw_top_row hD hw
      · simpa only [Function.comp_def, alternating_odd_dropPair, Fin.succ_castSucc,
          Alternating.dropPair, Fin.val_castSucc, Fin.val_succ] using
          liftOdd _ _ (hprev.2 j)

                                                      
theorem proposition38 : Proposition38 := by
  intro L n D hD w hw
  obtain ⟨he, ho⟩ := D.gibbsPathLaw_rows hD hw
  exact ⟨D.gibbsPathLaw w, D.gibbsPathLaw_probability hw, D.gibbsPathLaw_arrayPathFDD hw,
    D.gibbsPathLaw_bottom_row hw, he, ho, fun t ht => D.gibbsPathLaw_endpoint hD hw t ht.le⟩

end KM.GeneralGibbs
