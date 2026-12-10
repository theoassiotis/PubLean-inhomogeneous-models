module

public import KM.GeneralGibbsBottomProjection
public import KM.GeneralGibbsAdjacentSource
public import KM.GeneralGibbsLinkedPaths

/-! The source Gibbs link for a strictly increasing array is the literal
product (44), conditioned on its actual top row. The bottom equality
starts the induction by adjacent append steps. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ENNReal
open DetStructures (CountingProbability countingPushforward delta)

namespace KM.GeneralGibbs

open AppendCarrier AppendLift AdjacentGeometry

variable {L : Lattice} {n : ℕ}

/-- Delete the top row, preserving every earlier source rate and link. -/
def Increasing.dropTop (D : Increasing L (n+1)) : Increasing L n :=
  ⟨D.bottom, fun i => D.up i.castSucc⟩

theorem Increasing.dropTop_compatible (D : Increasing L (n+1)) (hD : D.Compatible) :
    D.dropTop.Compatible := by
  constructor
  · intro hn t ht
    exact hD.1 (by omega) t ht
  · intro i hi t ht
    exact hD.2 i.castSucc (by exact Nat.lt_succ_of_lt hi) t ht

theorem Increasing.dropTop_freeRates (D : Increasing L (n+1)) :
    D.dropTop.freeRates = fun l => D.freeRates (Fin.castLE (Nat.le_succ (n+1)) l) := by
  funext l
  by_cases h : l.val = 0 <;> simp [Increasing.freeRates, h, Increasing.dropTop, Fin.castSucc]

theorem Increasing.freeRates_last (D : Increasing L (n+1)) :
    D.freeRates (Fin.last (n+1)) = (D.up (Fin.last n)).base.rates := by
  simp [Increasing.freeRates, Fin.last]

theorem Increasing.dropTop_topKernel (D : Increasing L (n+1)) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) :
    D.dropTop.topKernel t = (D.up (Fin.last n)).lowerKernel t := by
  cases n with
  | zero => exact hD.1 (by decide) t ht
  | succ n => exact hD.2 (Fin.last n).castSucc (by simp) t ht

/-- Identify a row in the earlier source array with the same row in the full one. -/
theorem increasing_row_lowerPrefix (a : LegalState L .increasing (n+2)) (l : Fin (n+1)) :
    ((increasingStateEquiv L n).symm (lowerPrefix a)).row l =
      ((increasingStateEquiv L (n+1)).symm a).row l.castSucc := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change atCoord (lowerPrefix a).val l.val i.val = atCoord a.val l.val i.val
  exact congrFun (atCoord_lowerPrefix a l.isLt) i.val

/-- The canonical top row and the source chamber describe the same coordinates. -/
theorem increasing_row_canonicalTop (a : LegalState L .increasing (n+1)) :
    rowEquiv rfl (canonicalTop a) = ((increasingStateEquiv L n).symm a).row (Fin.last n) := by
  rfl

/-- The Gibbs probability of the complete array conditional on the given top row. -/
def Increasing.prefixLink (D : Increasing L n) (x : CanonicalRow L (n+1))
    (a : LegalState L .increasing (n+1)) : ℝ :=
  D.legalGibbsMass (delta (rowEquiv rfl x)) a

theorem Increasing.prefixLink_apply (D : Increasing L n) (x : CanonicalRow L (n+1))
    (a : LegalState L .increasing (n+1)) :
    D.prefixLink x a = delta x (canonicalTop a) *
      ∏ i : Fin n, (D.up i).rowLink (((increasingStateEquiv L n).symm a).row i.succ)
        (((increasingStateEquiv L n).symm a).row i.castSucc) := by
  classical
  unfold Increasing.prefixLink Increasing.legalGibbsMass Increasing.gibbsMass
  simp only [Function.comp_apply]
  rw [← increasing_row_canonicalTop]
  let e : CanonicalRow L (n+1) ≃ Chamber L (n+1) := rowEquiv rfl
  have h : delta (e x) (e (canonicalTop a)) = delta x (canonicalTop a) := by
    by_cases hx : x = canonicalTop a
    · simp only [delta, hx, ite_true]
    · rw [delta, ite_eq_right (fun h => hx (e.injective h)), delta, ite_eq_right hx]
  exact congrArg (fun z : ℝ => z * _) h

theorem Increasing.prefixLink_probability (D : Increasing L n) (x : CanonicalRow L (n+1)) :
    CountingProbability (D.prefixLink x) :=
  D.legalGibbsMass_probability (DetStructures.delta_countingProbability _)

theorem Increasing.prefixLink_support (D : Increasing L n) (x : CanonicalRow L (n+1))
    (a : LegalState L .increasing (n+1)) (h : canonicalTop a ≠ x) : D.prefixLink x a = 0 := by
  rw [Increasing.prefixLink_apply]
  rw [delta, ite_eq_right (Ne.symm h), zero_mul]

/-- At depth zero the only row is the whole array, so the initial link
is a point mass on the unique array with the prescribed bottom row. -/
theorem Increasing.prefixLink_intertwining_zero (D : Increasing L 0)
    (t : ℝ) (x : CanonicalRow L 1) (b : LegalState L .increasing 1) :
    (∑' a, D.prefixLink x a * minimalKernel D.freeRates t a b) =
      D.topKernel t (rowEquiv rfl x) (rowEquiv rfl (canonicalTop b)) * D.prefixLink (canonicalTop b) b := by
  have hr : D.freeRates = fun _ => D.bottom.rates := by
    funext l
    have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
    rw [hl]
    rfl
  let e : CanonicalRow L 1 ≃ Chamber L 1 := rowEquiv rfl
  have hb (a : LegalState L .increasing 1) :
      e (canonicalTop a) = bottomChamberEquiv L .increasing a := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi]
    apply Subtype.ext
    rfl
  have hmass (x : CanonicalRow L 1) (a : LegalState L .increasing 1) :
      D.prefixLink x a = delta x (canonicalTop a) := by
    rw [D.prefixLink_apply x a, Fin.prod_univ_zero, mul_one]
  let a := (bottomChamberEquiv L .increasing).symm (e x)
  have ha : canonicalTop a = x := e.injective
      ((hb a).trans ((bottomChamberEquiv L .increasing).apply_symm_apply _))
  rw [tsum_eq_single a]
  · rw [hmass x a, hmass (canonicalTop b) b, ha, delta, ite_eq_left rfl, one_mul,
      delta, ite_eq_left rfl, mul_one, hr, minimalKernel_bottom]
    apply congrArg₂ (bottomKernel D.bottom t)
    · exact (bottomChamberEquiv L .increasing).apply_symm_apply _
    · exact (hb b).symm
  · intro a' hne
    have hx : x ≠ canonicalTop a' := by
      intro h
      apply hne
      apply (bottomChamberEquiv L .increasing).injective
      exact (hb a').symm.trans ((congrArg e h.symm).trans
        ((bottomChamberEquiv L .increasing).apply_symm_apply _).symm)
    rw [hmass x a', delta, ite_eq_right hx, zero_mul]

open AppendTransfer AdjacentSource

/-- Decomposing the source product at the last link is exactly the array append operation. -/
theorem Increasing.prefixLink_eq_append (D : Increasing L (n+1))
    (x : CanonicalRow L (n+2)) (a : LegalState L .increasing (n+2)) :
    D.prefixLink x a =
      appendPrefixLink (A := .increasing) (d := n) D.dropTop.prefixLink
        (upAdjacentLink (A := .increasing) (d := n) (D.up (Fin.last n)) rfl rfl rfl) x a := by
  classical
  rw [appendPrefixLink, arrayLink_lastPair, upAdjacentLink_apply]
  change D.prefixLink x a =
    (if canonicalTop a = x then
      (D.up (Fin.last n)).rowLink (rowEquiv rfl x) (rowEquiv rfl (canonicalTop (lowerPrefix a)))
      else 0) * D.dropTop.prefixLink (canonicalTop (lowerPrefix a)) (lowerPrefix a)
  by_cases hx : canonicalTop a = x
  · subst x
    simp only [ite_true, Increasing.prefixLink_apply, delta, one_mul]
    rw [Fin.prod_univ_castSucc, mul_comm]
    apply congrArg₂ (· * ·)
    · apply congrArg₂ (D.up (Fin.last n)).rowLink
      · exact (increasing_row_canonicalTop a).symm
      · exact (increasing_row_lowerPrefix a (Fin.last n)).symm.trans
          (increasing_row_canonicalTop (lowerPrefix a)).symm
    · apply Finset.prod_congr rfl
      intro i _
      apply congrArg₂ (D.up i.castSucc).rowLink
      · simpa only [Fin.succ_castSucc] using (increasing_row_lowerPrefix a i.succ).symm
      · exact (increasing_row_lowerPrefix a i.castSucc).symm
  · rw [D.prefixLink_support x a hx, ite_eq_right hx, zero_mul]

/-- The actual array, when initialized under the given-top Gibbs link,
evolves by the literal top-row source semigroup followed by the same link. -/
theorem Increasing.prefixLink_intertwining (D : Increasing L n) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (n+1)) (b : LegalState L .increasing (n+1)) :
    (∑' a, D.prefixLink x a * minimalKernel D.freeRates t a b) =
      D.topKernel t (rowEquiv rfl x) (rowEquiv rfl (canonicalTop b)) * D.prefixLink (canonicalTop b) b := by
  induction n generalizing t with
  | zero => exact D.prefixLink_intertwining_zero t x b
  | succ n ih =>
    have hprefix (s : ℝ) (hs : 0 ≤ s) (y : CanonicalRow L (n+1))
        (b' : LegalState L .increasing (n+1)) :
        (∑' a, D.dropTop.prefixLink y a *
          minimalKernel (fun l => D.freeRates (Fin.castLE (Nat.le_succ (n+1)) l)) s a b') =
          (D.up (Fin.last n)).lowerKernel s (rowEquiv rfl y) (rowEquiv rfl (canonicalTop b')) *
            D.dropTop.prefixLink (canonicalTop b') b' := by
      rw [← D.dropTop_freeRates, ← D.dropTop_topKernel hD s hs]
      exact ih D.dropTop (D.dropTop_compatible hD) s hs y b'
    have h := up_append_intertwining (A := .increasing) (d := n) (D.up (Fin.last n)) rfl rfl rfl
      D.freeRates D.freeRates_physical D.sitePotentials D.freeRates_last D.dropTop.prefixLink
      D.dropTop.prefixLink_probability D.dropTop.prefixLink_support hprefix t ht x b
    simp_rw [D.prefixLink_eq_append]
    exact h.tsum_eq

/-- The top chamber of a source array, in the coordinates of Proposition 3.6. -/
def increasingTopRow (a : LegalState L .increasing (n+1)) : Chamber L (n+1) :=
  ((increasingStateEquiv L n).symm a).row (Fin.last n)

/-- The source link with a chamber-valued rather than canonically padded index. -/
def Increasing.topGibbsLink (D : Increasing L n) (x : Chamber L (n+1)) :
    LegalState L .increasing (n+1) → ℝ := D.legalGibbsMass (delta x)

@[simp] theorem Increasing.topGibbsLink_rowEquiv (D : Increasing L n)
    (x : CanonicalRow L (n+1)) : D.topGibbsLink (rowEquiv rfl x) = D.prefixLink x := rfl

theorem Increasing.topGibbsLink_probability (D : Increasing L n) (x : Chamber L (n+1)) :
    CountingProbability (D.topGibbsLink x) :=
  D.legalGibbsMass_probability (DetStructures.delta_countingProbability _)

theorem Increasing.topGibbsLink_support (D : Increasing L n) (x : Chamber L (n+1))
    (a : LegalState L .increasing (n+1)) (h : increasingTopRow a ≠ x) : D.topGibbsLink x a = 0 := by
  unfold Increasing.topGibbsLink Increasing.legalGibbsMass Increasing.gibbsMass
  simp only [Function.comp_apply]
  change delta x (increasingTopRow a) * _ = 0
  rw [delta, ite_eq_right (Ne.symm h), zero_mul]

theorem Increasing.legalGibbsMass_eq_topGibbsLink (D : Increasing L n)
    (w : Chamber L (n+1) → ℝ) :
    D.legalGibbsMass w = fun a => w (increasingTopRow a) * D.topGibbsLink (increasingTopRow a) a := by
  funext a
  unfold Increasing.topGibbsLink Increasing.legalGibbsMass Increasing.gibbsMass increasingTopRow
  simp only [Function.comp_apply, delta, ite_true, one_mul]

/-- Chamber-valued intertwining on the literal source array. -/
theorem Increasing.topGibbsLink_intertwining (D : Increasing L n) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber L (n+1)) (b : LegalState L .increasing (n+1)) :
    HasSum (fun a => D.topGibbsLink x a * minimalKernel D.freeRates t a b)
      (D.topKernel t x (increasingTopRow b) * D.topGibbsLink (increasingTopRow b) b) := by
  let e : CanonicalRow L (n+1) ≃ Chamber L (n+1) := rowEquiv rfl
  have h := D.prefixLink_intertwining hD t ht (e.symm x) b
  have hx : D.prefixLink (e.symm x) = D.topGibbsLink x := by
    change D.topGibbsLink (e (e.symm x)) = _
    rw [e.apply_symm_apply]
  have hb : D.prefixLink (canonicalTop b) = D.topGibbsLink (increasingTopRow b) := rfl
  have hEq : (∑' a, D.topGibbsLink x a * minimalKernel D.freeRates t a b) =
      D.topKernel t x (increasingTopRow b) * D.topGibbsLink (increasingTopRow b) b := by
    rw [← hx, ← hb]
    exact h.trans (congrArg (fun y => D.topKernel t y (increasingTopRow b) *
      D.prefixLink (canonicalTop b) b) (e.apply_symm_apply x))
  rw [← hEq]
  apply Summable.hasSum
  have hP := D.minimalKernel_stochasticSemigroup
  have hΛ := D.topGibbsLink_probability x
  exact Summable.of_nonneg_of_le (fun a => mul_nonneg (hΛ.1 a) (hP.1 t ht a b))
    (fun a => mul_le_of_le_one_right (hΛ.1 a)
      (DetStructures.countingProbability_le_one ⟨hP.1 t ht a, hP.2.1 t ht a⟩ b)) hΛ.2.1

/-- The actual Gibbs path law projects onto the source top-row semigroup. -/
theorem Increasing.gibbsPathLaw_top_row (D : Increasing L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w) increasingTopRow D.topKernel := by
  rw [Increasing.gibbsPathLaw, D.legalGibbsMass_eq_topGibbsLink]
  exact globalPathLawFrom_linked_row D.freeRates D.freeRates_physical D.sitePotentials
    increasingTopRow D.topGibbsLink D.topGibbsLink_probability D.topGibbsLink_support
    D.topKernel (D.topGibbsLink_intertwining hD) hw

/-- The distribution of the full array at every nonnegative time is the
literal evolved Gibbs mass (45). -/
theorem Increasing.gibbsPathLaw_endpoint (D : Increasing L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) (t : ℝ) (ht : 0 ≤ t)
    (b : LegalState L .increasing (n+1)) :
    D.gibbsPathLaw w {f | PathSpace.eval t f = b} =
      ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel t) b) := by
  rw [Increasing.gibbsPathLaw, D.legalGibbsMass_eq_topGibbsLink w,
    D.legalGibbsMass_eq_topGibbsLink (evolveTop w D.topKernel t)]
  exact globalPathLawFrom_linked_endpoint D.freeRates D.freeRates_physical D.sitePotentials
    increasingTopRow D.topGibbsLink D.topGibbsLink_probability D.topGibbsLink_support
    D.topKernel (D.topGibbsLink_intertwining hD) hw t ht b

/-- The literal Gibbs initial law restricts to the lower array with its
own Gibbs link, mixed by the actual lower-row marginal. -/
theorem Increasing.restrict_initial (D : Increasing L (n+1))
    {w : Chamber L (n+2) → ℝ} (hw : CountingProbability w) :
    ∃ v : Chamber L (n+1) → ℝ, CountingProbability v ∧
      countingPushforward lowerPrefix (D.legalGibbsMass w) = D.dropTop.legalGibbsMass v := by
  let high : CanonicalRow L (n+2) ≃ Chamber L (n+2) := rowEquiv rfl
  let low : CanonicalRow L (n+1) ≃ Chamber L (n+1) := rowEquiv rfl
  let Λ := D.dropTop.prefixLink
  let M := upAdjacentLink (A := .increasing) (d := n) (D.up (Fin.last n)) rfl rfl rfl
  let w' := w ∘ high
  have hw' : CountingProbability w' :=
    ⟨fun x => hw.1 (high x), high.summable_iff.mpr hw.2.1, (high.tsum_eq w).trans hw.2.2⟩
  let π (p : ProjectedState (L := L) (A := .increasing) (d := n)) := p.val.1
  let x (p : ProjectedState (L := L) (A := .increasing) (d := n)) := p.val.2
  let ν := countingPushforward π (fun p => w' (x p) * M (x p) p)
  have hM := upAdjacentLink_probability (A := .increasing) (d := n) (D.up (Fin.last n)) rfl rfl rfl
  have hsM := upAdjacentLink_support (A := .increasing) (d := n) (D.up (Fin.last n)) rfl rfl rfl
  have hν : CountingProbability ν :=
    DetStructures.countingPushforward_countingProbability π
      (DetStructures.MarkovFunctions.linked_countingProbability x M hM hsM hw')
  let v := ν ∘ low.symm
  refine ⟨v,
    ⟨fun y => hν.1 _, low.symm.summable_iff.mpr hν.2.1, (low.symm.tsum_eq ν).trans hν.2.2⟩, ?_⟩
  have hleft : D.legalGibbsMass w = fun a => w' (canonicalTop a) * appendPrefixLink
      (A := .increasing) (d := n) Λ M (canonicalTop a) a := by
    rw [D.legalGibbsMass_eq_topGibbsLink]
    funext a
    change w' (canonicalTop a) * D.prefixLink (canonicalTop a) a = _
    rw [D.prefixLink_eq_append]
  rw [hleft, appendPrefixLink_prefix_countingPushforward
    (A := .increasing) (d := n) Λ M D.dropTop.prefixLink_probability
    D.dropTop.prefixLink_support hM hsM hw', D.dropTop.legalGibbsMass_eq_topGibbsLink]
  funext b
  change ν (canonicalTop b) * Λ (canonicalTop b) b =
    ν (low.symm (low (canonicalTop b))) * Λ (canonicalTop b) b
  rw [low.symm_apply_apply]

/-- Every upper row of the actual source path array has its own source
Markov finite-dimensional law, with the initial Gibbs row marginal. -/
theorem Increasing.gibbsPathLaw_rows (D : Increasing L n) (hD : D.Compatible)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) (i : Fin n) :
    RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
      (fun a => ((increasingStateEquiv L n).symm a).row i.succ) (D.up i).upperKernel := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact D.gibbsPathLaw_top_row hD hw
    · obtain ⟨v, hv, hinit⟩ := D.restrict_initial hw
      have hprev := ih D.dropTop (D.dropTop_compatible hD) hv j
      let π (a : LegalState L .increasing (n+1)) := ((increasingStateEquiv L n).symm a).row j.succ
      have hproj : RowPathFDD (D.gibbsPathLaw w) (D.legalGibbsMass w)
          (π ∘ lowerPrefix) (D.dropTop.up j).upperKernel := by
        apply globalPathLawFrom_row_of_restrict (Nat.le_succ (n+1)) D.freeRates D.dropTop.freeRates
          (congrFun D.dropTop_freeRates) D.freeRates_physical D.dropTop.freeRates_physical
          D.sitePotentials D.dropTop.sitePotentials π _ (D.legalGibbsMass_probability hw)
        change RowPathFDD
          (globalPathLawFrom D.dropTop.freeRates D.dropTop.freeRates_physical D.dropTop.sitePotentials
            (countingPushforward lowerPrefix (D.legalGibbsMass w)))
          (countingPushforward lowerPrefix (D.legalGibbsMass w)) π (D.dropTop.up j).upperKernel
        rwa [hinit]
      have hπ : π ∘ lowerPrefix = fun a =>
          ((increasingStateEquiv L (n+1)).symm a).row j.succ.castSucc :=
        funext fun a => increasing_row_lowerPrefix a j.succ
      rw [hπ] at hproj
      exact hproj

                                                      
theorem proposition36 : Proposition36 := by
  intro L n D hD w hw
  exact ⟨D.gibbsPathLaw w, D.gibbsPathLaw_probability hw, D.gibbsPathLaw_arrayPathFDD hw,
    D.gibbsPathLaw_bottom_row hw, D.gibbsPathLaw_rows hD hw,
    fun t ht => D.gibbsPathLaw_endpoint hD hw t ht.le⟩

end KM.GeneralGibbs
