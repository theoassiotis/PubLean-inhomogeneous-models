module

public import KM.GeneralGibbsAdjacentSource
public import KM.GeneralGibbsBottomProjection

/-! The alternating induction adds the equal-size row and then the upward
row. The intermediate even depth uses the actual restriction of the full
array's independent clock rates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open DetStructures (CountingProbability delta)

namespace KM.GeneralGibbs

open AdjacentGeometry AdjacentSource AppendCarrier AppendTransfer
open Graphical.BlockFlowProbability (rowInt)

variable {L : Lattice} {n : ℕ}

theorem alternatingOddSize (n : ℕ) : Layout.alternating.size (2*n) = n+1 := by
  simp [Layout.size, rowSize]

theorem alternatingEvenSize (n : ℕ) : Layout.alternating.size (2*n+1) = n+1 := by
  simp [Layout.size, rowSize]
  omega

theorem alternatingEvenSame (n : ℕ) : Layout.alternating.sameAbove (2*n+1) = true := by
  simp [Layout.sameAbove]

theorem alternatingOddUp (n : ℕ) : Layout.alternating.sameAbove (2*n+2) = false := by
  simp [Layout.sameAbove]

/-- Delete the last even and odd rows, preserving every earlier source step. -/
def Alternating.dropPair (D : Alternating L (n+1)) : Alternating L n :=
  ⟨D.bottom, fun i => D.same i.castSucc, fun i => D.up i.castSucc⟩

/-- The rates on the prefix ending at the new even row. -/
def Alternating.evenRates (D : Alternating L (n+1)) : Fin (2*n+2) → Rates :=
  fun l => D.freeRates (Fin.castLE (Nat.le_succ (2*n+2)) l)

theorem Alternating.dropPair_compatible (D : Alternating L (n+1)) (hD : D.Compatible) :
    D.dropPair.Compatible := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hn t ht
    exact hD.1.1 (by omega) t ht
  · intro i hi t ht
    exact hD.1.2 i.castSucc (by simp [Nat.lt_succ_of_lt hi]) t ht
  · intro i t ht
    exact hD.2 i.castSucc t ht

theorem Alternating.dropPair_freeRates (D : Alternating L (n+1)) :
    D.dropPair.freeRates = fun l => D.evenRates (Fin.castLE (Nat.le_succ (2*n+1)) l) := by
  funext l
  by_cases h : l.val = 0
  · simp [Alternating.freeRates, Alternating.evenRates, Alternating.dropPair, h]
  by_cases hp : l.val % 2 = 1 <;>
    simp [Alternating.freeRates, Alternating.evenRates, Alternating.dropPair, Fin.castSucc, h, hp]

theorem Alternating.evenRates_last (D : Alternating L (n+1)) :
    D.evenRates (Fin.last (2*n+1)) = (D.same (Fin.last n)).freeUpperRates := by
  simp [Alternating.evenRates, Alternating.freeRates, Fin.last]
  apply congrArg (fun i : Fin (n+1) => (D.same i).freeUpperRates)
  apply Fin.ext
  change (2*n+1)/2 = n
  omega

theorem Alternating.freeRates_last (D : Alternating L (n+1)) :
    D.freeRates (Fin.last (2*n+2)) = (D.up (Fin.last n)).base.rates := by
  simp [Alternating.freeRates, Fin.last]
  apply congrArg (fun i : Fin (n+1) => (D.up i).base.rates)
  apply Fin.ext
  change (2*n+2)/2-1 = n
  omega

theorem Alternating.evenRates_physical (D : Alternating L (n+1)) (l : Fin (2*n+2)) :
    PhysicalRates L (D.evenRates l) :=
  D.freeRates_physical _

def Alternating.evenRates_sitePotentials (D : Alternating L (n+1)) (l : Fin (2*n+2)) :
    SitePotential L (D.evenRates l) :=
  D.sitePotentials _

theorem Alternating.dropPair_topKernel (D : Alternating L (n+1)) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) :
    D.dropPair.topKernel t = (D.same (Fin.last n)).lowerKernel t := by
  cases n with
  | zero => exact hD.1.1 (by decide) t ht
  | succ n => exact hD.1.2 (Fin.last n).castSucc (by simp) t ht

private theorem reindexChamber_coord {k m : ℕ} (h : k = m) (r : Chamber L k) (i : Fin m) :
    rowInt (reindexChamber h r) i = rowInt r (Fin.cast h.symm i) := by
  subst m
  rfl

theorem alternating_odd_coordinate (a : LegalState L .alternating (2*n+1))
    (i : Fin (n+1)) (j : Fin (i.val+1)) :
    rowInt (((alternatingStateEquiv L n).symm a).odd i) j =
      atCoord a.val (2*i.val) j.val := by
  change rowInt (reindexChamber (originalHeight_size i) (rowsOfGrid a (originalHeight i))) j = _
  rw [reindexChamber_coord]
  rfl

theorem alternating_even_coordinate (a : LegalState L .alternating (2*n+1))
    (i : Fin n) (j : Fin (i.val+1)) :
    rowInt (((alternatingStateEquiv L n).symm a).even i) j =
      atCoord a.val (2*i.val+1) j.val := by
  change rowInt (reindexChamber (dualHeight_size i) (rowsOfGrid a (dualHeight i))) j = _
  rw [reindexChamber_coord]
  rfl

theorem alternating_odd_canonicalTop (a : LegalState L .alternating (2*n+1)) :
    rowEquiv (alternatingOddSize n) (canonicalTop a) = ((alternatingStateEquiv L n).symm a).odd (Fin.last n) := by
  apply Graphical.BlockFlowProbability.rowInt_injective
  funext j
  rw [rowEquiv_apply_int, alternating_odd_coordinate]
  rfl

/-- Removing the last two rows leaves each earlier odd row unchanged. -/
theorem alternating_odd_dropPair (a : LegalState L .alternating (2*n+3)) (i : Fin (n+1)) :
    ((alternatingStateEquiv L n).symm (lowerPrefix (lowerPrefix a))).odd i =
      ((alternatingStateEquiv L (n+1)).symm a).odd i.castSucc := by
  apply Graphical.BlockFlowProbability.rowInt_injective
  funext j
  simp only [alternating_odd_coordinate, Fin.val_castSucc]
  have hi := i.isLt
  rw [atCoord_lowerPrefix _ (by omega), atCoord_lowerPrefix _ (by omega)]

/-- Removing the last two rows leaves each earlier even row unchanged. -/
theorem alternating_even_dropPair (a : LegalState L .alternating (2*n+3)) (i : Fin n) :
    ((alternatingStateEquiv L n).symm (lowerPrefix (lowerPrefix a))).even i =
      ((alternatingStateEquiv L (n+1)).symm a).even i.castSucc := by
  apply Graphical.BlockFlowProbability.rowInt_injective
  funext j
  simp only [alternating_even_coordinate, Fin.val_castSucc]
  have hi := i.isLt
  rw [atCoord_lowerPrefix _ (by omega), atCoord_lowerPrefix _ (by omega)]

/-- The Gibbs probability of the alternating source array conditional on its odd top row. -/
def Alternating.oddPrefixLink (D : Alternating L n) (x : CanonicalRow L (Layout.alternating.size (2*n)))
    (a : LegalState L .alternating (2*n+1)) : ℝ :=
  D.legalGibbsMass (delta (rowEquiv (alternatingOddSize n) x)) a

theorem Alternating.oddPrefixLink_apply (D : Alternating L n)
    (x : CanonicalRow L (Layout.alternating.size (2*n)))
    (a : LegalState L .alternating (2*n+1)) :
    D.oddPrefixLink x a = delta x (canonicalTop a) *
      ∏ i : Fin n,
        (D.up i).rowLink (((alternatingStateEquiv L n).symm a).odd i.succ)
          (((alternatingStateEquiv L n).symm a).even i) *
        (D.same i).rowLink (((alternatingStateEquiv L n).symm a).even i)
          (((alternatingStateEquiv L n).symm a).odd i.castSucc) := by
  classical
  unfold Alternating.oddPrefixLink Alternating.legalGibbsMass Alternating.gibbsMass
  simp only [Function.comp_apply]
  rw [← alternating_odd_canonicalTop]
  by_cases h : x = canonicalTop a <;> simp [delta, h]

theorem Alternating.oddPrefixLink_probability (D : Alternating L n)
    (x : CanonicalRow L (Layout.alternating.size (2*n))) :
    CountingProbability (D.oddPrefixLink x) :=
  D.legalGibbsMass_probability (DetStructures.delta_countingProbability _)

theorem Alternating.oddPrefixLink_support (D : Alternating L n)
    (x : CanonicalRow L (Layout.alternating.size (2*n))) (a : LegalState L .alternating (2*n+1))
    (h : canonicalTop a ≠ x) : D.oddPrefixLink x a = 0 := by
  rw [Alternating.oddPrefixLink_apply]
  simp [delta, Ne.symm h]

/-- Append the last equal-size row, keeping the previous odd Gibbs link below it. -/
def Alternating.evenPrefixLink (D : Alternating L (n+1))
    (x : CanonicalRow L (Layout.alternating.size (2*n+1)))
    (a : LegalState L .alternating (2*n+2)) : ℝ :=
  appendPrefixLink D.dropPair.oddPrefixLink
    (sameAdjacentLink (D.same (Fin.last n)) (alternatingEvenSame n) (alternatingOddSize n) (alternatingEvenSize n)) x a

theorem Alternating.evenPrefixLink_probability (D : Alternating L (n+1))
    (x : CanonicalRow L (Layout.alternating.size (2*n+1))) :
    CountingProbability (D.evenPrefixLink x) :=
  appendPrefixLink_countingProbability _ _ D.dropPair.oddPrefixLink_probability
    D.dropPair.oddPrefixLink_support
    (sameAdjacentLink_probability (D.same (Fin.last n)) (alternatingEvenSame n) (alternatingOddSize n) (alternatingEvenSize n)) x

theorem Alternating.evenPrefixLink_support (D : Alternating L (n+1))
    (x : CanonicalRow L (Layout.alternating.size (2*n+1))) (a : LegalState L .alternating (2*n+2))
    (h : canonicalTop a ≠ x) : D.evenPrefixLink x a = 0 :=
  appendPrefixLink_support _ _
    (sameAdjacentLink_support (D.same (Fin.last n)) (alternatingEvenSame n) (alternatingOddSize n) (alternatingEvenSize n)) x a h

theorem Alternating.evenPrefixLink_apply (D : Alternating L (n+1))
    (x : CanonicalRow L (Layout.alternating.size (2*n+1))) (a : LegalState L .alternating (2*n+2)) :
    D.evenPrefixLink x a =
      (if canonicalTop a = x then
        (D.same (Fin.last n)).rowLink (rowEquiv (alternatingEvenSize n) x)
          (rowEquiv (alternatingOddSize n) (canonicalTop (lowerPrefix a))) else 0) *
      D.dropPair.oddPrefixLink (canonicalTop (lowerPrefix a)) (lowerPrefix a) := by
  classical
  unfold Alternating.evenPrefixLink appendPrefixLink
  rw [sameAdjacentLink_apply, arrayLink_lastPair]
  rfl

theorem alternating_even_canonicalTop (a : LegalState L .alternating (2*n+3)) :
    rowEquiv (alternatingEvenSize n) (canonicalTop (lowerPrefix a)) =
      ((alternatingStateEquiv L (n+1)).symm a).even (Fin.last n) := by
  apply Graphical.BlockFlowProbability.rowInt_injective
  funext j
  rw [rowEquiv_apply_int, alternating_even_coordinate]
  change atCoord (lowerPrefix a).val (2*n+1) j.val = atCoord a.val (2*n+1) j.val
  rw [atCoord_lowerPrefix _ (Nat.lt_succ_self (2*n+1))]

/-- The two appended links give exactly the last two factors of (51). -/
theorem Alternating.oddPrefixLink_append (D : Alternating L (n+1))
    (x : CanonicalRow L (Layout.alternating.size (2*(n+1))))
    (a : LegalState L .alternating (2*n+3)) :
    D.oddPrefixLink x a =
      appendPrefixLink D.evenPrefixLink
        (upAdjacentLink (D.up (Fin.last n)) (alternatingOddUp n) (alternatingEvenSize n)
          (alternatingOddSize (n+1))) x a := by
  classical
  rw [Alternating.oddPrefixLink_apply]
  unfold appendPrefixLink
  rw [upAdjacentLink_apply, arrayLink_lastPair, Alternating.evenPrefixLink_apply,
    Alternating.oddPrefixLink_apply, Fin.prod_univ_castSucc]
  simp only [lastPair]
  by_cases hx : canonicalTop a = x
  · subst x
    simp only [ite_true, delta, one_mul, Alternating.dropPair]
    erw [alternating_odd_canonicalTop (n := n+1) a]
    erw [alternating_even_canonicalTop (n := n) a]
    erw [alternating_odd_canonicalTop (n := n) (lowerPrefix (lowerPrefix a))]
    simp only [alternating_odd_dropPair, alternating_even_dropPair, Fin.castSucc_succ]
    have hlast : ((alternatingStateEquiv L (n+1)).symm a).odd (Fin.last n).succ =
        ((alternatingStateEquiv L (n+1)).symm a).odd (Fin.last (n+1)) := by
      apply Graphical.BlockFlowProbability.rowInt_injective
      funext j
      rw [alternating_odd_coordinate, alternating_odd_coordinate]
      rfl
    erw [hlast]
    ring
  · have hn : x ≠ canonicalTop a := Ne.symm hx
    simp only [delta, ite_eq_right hn, ite_eq_right hx, zero_mul]

/-- The starting Gibbs link at depth one is a point mass on the chosen original row. -/
theorem Alternating.oddPrefixLink_intertwining_zero (D : Alternating L 0)
    (t : ℝ) (x : CanonicalRow L (Layout.alternating.size 0)) (b : LegalState L .alternating 1) :
    (∑' a, D.oddPrefixLink x a * minimalKernel D.freeRates t a b) =
      D.topKernel t (rowEquiv (alternatingOddSize 0) x)
        (rowEquiv (alternatingOddSize 0) (canonicalTop b)) * D.oddPrefixLink (canonicalTop b) b := by
  classical
  have hr : D.freeRates = fun _ => D.bottom.rates := by
    funext l
    have hl : l = 0 := by
      apply Fin.ext
      change l.val = 0
      have h := l.isLt
      omega
    rw [hl]
    rfl
  have hb (a : LegalState L .alternating 1) :
      rowEquiv (alternatingOddSize 0) (canonicalTop a) = bottomChamberEquiv L .alternating a := by
    apply Graphical.BlockFlowProbability.rowInt_injective
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      change i.val = 0
      have h := i.isLt
      omega
    rw [rowEquiv_apply_int, hi]
    change atCoord a.val 0 0 = a.val 0 0
    exact atCoord_fin a.val (0 : Fin 1) (0 : Fin 1)
  rw [hr]
  simp_rw [Alternating.oddPrefixLink_apply, Fin.prod_univ_zero, mul_one]
  let a := (bottomChamberEquiv L .alternating).symm (rowEquiv (alternatingOddSize 0) x)
  rw [tsum_eq_single a]
  · have ha : canonicalTop a = x := (rowEquiv (alternatingOddSize 0)).injective
      ((hb a).trans ((bottomChamberEquiv L .alternating).apply_symm_apply _))
    simp only [ha, delta, ite_true, one_mul, mul_one, minimalKernel_bottom,
      Alternating.topKernel, hb]
    change bottomKernel D.bottom t (bottomChamberEquiv L .alternating a)
      (bottomChamberEquiv L .alternating b) = bottomKernel D.bottom t
      (rowEquiv (alternatingOddSize 0) x) _
    rw [Equiv.apply_symm_apply]
  · intro a' hne
    have hx : x ≠ canonicalTop a' := by
      intro e
      apply hne
      apply (bottomChamberEquiv L .alternating).injective
      rw [← hb a', ← e, Equiv.apply_symm_apply]
    simp [delta, hx]

private theorem alternating_even_intertwining_step (D : Alternating L (n+1)) (hD : D.Compatible)
    (hind : ∀ t, 0 ≤ t → ∀ (x : CanonicalRow L (Layout.alternating.size (2*n)))
      (b : LegalState L .alternating (2*n+1)),
      (∑' a, D.dropPair.oddPrefixLink x a * minimalKernel D.dropPair.freeRates t a b) =
        D.dropPair.topKernel t (rowEquiv (alternatingOddSize n) x)
          (rowEquiv (alternatingOddSize n) (canonicalTop b)) * D.dropPair.oddPrefixLink (canonicalTop b) b)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (Layout.alternating.size (2*n+1)))
    (b : LegalState L .alternating (2*n+2)) :
    (∑' a, D.evenPrefixLink x a * minimalKernel D.evenRates t a b) =
      (D.same (Fin.last n)).upperKernel t (rowEquiv (alternatingEvenSize n) x)
        (rowEquiv (alternatingEvenSize n) (canonicalTop b)) * D.evenPrefixLink (canonicalTop b) b := by
  refine (same_append_intertwining (D.same (Fin.last n)) (alternatingEvenSame n)
    (alternatingOddSize n) (alternatingEvenSize n) D.evenRates D.evenRates_physical
    D.evenRates_sitePotentials D.evenRates_last D.dropPair.oddPrefixLink
    D.dropPair.oddPrefixLink_probability D.dropPair.oddPrefixLink_support ?_ t ht x b).tsum_eq
  intro s hs u z
  rw [← D.dropPair_freeRates, ← D.dropPair_topKernel hD s hs]
  exact hind s hs u z

/-- The odd-depth Gibbs links intertwine the source top kernels and the
minimal kernels of the full alternating arrays. -/
theorem Alternating.oddPrefixLink_intertwining (D : Alternating L n) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (Layout.alternating.size (2*n)))
    (b : LegalState L .alternating (2*n+1)) :
    (∑' a, D.oddPrefixLink x a * minimalKernel D.freeRates t a b) =
      D.topKernel t (rowEquiv (alternatingOddSize n) x)
        (rowEquiv (alternatingOddSize n) (canonicalTop b)) * D.oddPrefixLink (canonicalTop b) b := by
  induction n generalizing t with
  | zero => exact D.oddPrefixLink_intertwining_zero t x b
  | succ n ih =>
      simp_rw [D.oddPrefixLink_append]
      refine (up_append_intertwining (D.up (Fin.last n)) (alternatingOddUp n)
        (alternatingEvenSize n) (alternatingOddSize (n+1)) D.freeRates
        D.freeRates_physical D.sitePotentials D.freeRates_last D.evenPrefixLink
        D.evenPrefixLink_probability D.evenPrefixLink_support ?_ t ht x b).tsum_eq
      intro s hs u z
      rw [← hD.2 (Fin.last n) s hs]
      exact alternating_even_intertwining_step D hD (ih D.dropPair (D.dropPair_compatible hD)) s hs u z

/-- At the intermediate even depth the source upper kernel is the one from
the last equal-size step, with the exact even prefix of the full array clocks. -/
theorem Alternating.evenPrefixLink_intertwining (D : Alternating L (n+1)) (hD : D.Compatible)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (Layout.alternating.size (2*n+1)))
    (b : LegalState L .alternating (2*n+2)) :
    (∑' a, D.evenPrefixLink x a * minimalKernel D.evenRates t a b) =
      (D.same (Fin.last n)).upperKernel t (rowEquiv (alternatingEvenSize n) x)
        (rowEquiv (alternatingEvenSize n) (canonicalTop b)) * D.evenPrefixLink (canonicalTop b) b :=
  alternating_even_intertwining_step D hD
    (D.dropPair.oddPrefixLink_intertwining (D.dropPair_compatible hD)) t ht x b

end KM.GeneralGibbs
