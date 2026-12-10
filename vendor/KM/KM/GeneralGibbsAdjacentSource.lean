module

public import KM.GeneralGibbsAdjacentGenerator
public import KM.GeneralGibbsPrefixDerivative
public import KM.GeneralGibbsInputs

/-! The one-append Gibbs induction with the literal adjacent source kernels
and links. The prior prefix uses the matching lower-row evolution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Set
open scoped BigOperators

namespace KM.GeneralGibbs.AdjacentSource

open DetStructures (CountingProbability StochasticSemigroup)
open Graphical.BlockDoobProjection Graphical.BlockDoobProjectionAlgebra
  Graphical.BlockFirstJump Graphical.ChamberFirstJump
open AdjacentGeometry AdjacentGenerator AppendCarrier AppendLift AppendTransfer

variable {L : Lattice} {A : Layout} {d n : ℕ}

private theorem probability_pullback {α β : Type*} (e : α ≃ β)
    {f : β → ℝ} (h : CountingProbability f) : CountingProbability (f ∘ e) :=
  ⟨fun u => h.1 (e u), e.summable_iff.mpr h.2.1, (e.tsum_eq f).trans h.2.2⟩

theorem stochasticSemigroup_pullback {α β : Type*} (e : α ≃ β)
    {P : ℝ → β → β → ℝ} (hP : StochasticSemigroup P) :
    StochasticSemigroup (fun t a b => P t (e a) (e b)) := by
  refine ⟨fun t ht a b => hP.1 t ht (e a) (e b), ?_, ?_, ?_⟩
  · intro t ht a
    exact (probability_pullback e ⟨hP.1 t ht (e a), hP.2.1 t ht (e a)⟩).2
  · intro a b
    change P 0 (e a) (e b) = _
    rw [hP.2.2.1]
    simp [DetStructures.delta]
  · intro s t hs ht a b
    obtain ⟨hS, hE⟩ := hP.2.2.2 s t hs ht (e a) (e b)
    exact ⟨e.summable_iff.mpr hS,
      hE.trans (e.tsum_eq (fun c => P s (e a) c * P t c (e b))).symm⟩

/-- The paper's normalized pair link pulled back to the two array rows. -/
def upAdjacentLink (S : UpStep L n)
    (hup : A.sameAbove (d+1) = false) (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d)) : ℝ :=
  upLink S.base.rates S.h (rowEquiv hx x) (upEquiv S.base.rates hup hy hx p)

def sameAdjacentLink (S : SameStep L n)
    (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n) (hx : A.size (d+1) = n)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d)) : ℝ :=
  sameLink S.base.rates S.h (rowEquiv hx x) (sameEquiv S.base.rates hsame hy hx p)

theorem upAdjacentLink_apply (S : UpStep L n)
    (hup : A.sameAbove (d+1) = false) (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d)) :
    upAdjacentLink S hup hy hx x p =
      if p.val.2 = x then S.rowLink (rowEquiv hx x) (rowEquiv hy p.val.1) else 0 := by
  by_cases h : p.val.2 = x
  · simp [upAdjacentLink, upLink, normalizedPairLink, pairLink, UpStep.rowLink, upRowLink, link,
      DoobTransform.scale, h]
    rfl
  · simp [upAdjacentLink, upLink, normalizedPairLink, pairLink, DoobTransform.scale, h]

theorem sameAdjacentLink_apply (S : SameStep L n)
    (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n) (hx : A.size (d+1) = n)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d)) :
    sameAdjacentLink S hsame hy hx x p =
      if p.val.2 = x then S.rowLink (rowEquiv hx x) (rowEquiv hy p.val.1) else 0 := by
  by_cases h : p.val.2 = x
  · simp [sameAdjacentLink, sameLink, normalizedPairLink, pairLink, SameStep.rowLink, sameRowLink,
      link, DoobTransform.scale, h]
    rfl
  · simp [sameAdjacentLink, sameLink, normalizedPairLink, pairLink, DoobTransform.scale, h]

theorem upAdjacentLink_probability (S : UpStep L n)
    (hup : A.sameAbove (d+1) = false) (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (x : CanonicalRow L (A.size (d+1))) :
    CountingProbability (upAdjacentLink S hup hy hx x) :=
  probability_pullback (upEquiv S.base.rates hup hy hx)
    (upLink_probability S.base.rates S.base.admissible.1 S.h S.eigen.1 (rowEquiv hx x))

theorem sameAdjacentLink_probability (S : SameStep L n)
    (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n) (hx : A.size (d+1) = n)
    (x : CanonicalRow L (A.size (d+1))) :
    CountingProbability (sameAdjacentLink S hsame hy hx x) :=
  probability_pullback (sameEquiv S.base.rates hsame hy hx)
    (sameLink_probability S.base.rates S.base.admissible.1 S.h S.eigen.1 S.finiteLift (rowEquiv hx x))

theorem upAdjacentLink_support (S : UpStep L n)
    (hup : A.sameAbove (d+1) = false) (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d))
    (h : p.val.2 ≠ x) : upAdjacentLink S hup hy hx x p = 0 := by
  rw [upAdjacentLink_apply, ite_eq_right h]

theorem sameAdjacentLink_support (S : SameStep L n)
    (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n) (hx : A.size (d+1) = n)
    (x : CanonicalRow L (A.size (d+1))) (p : ProjectedState (L := L) (A := A) (d := d))
    (h : p.val.2 ≠ x) : sameAdjacentLink S hsame hy hx x p = 0 := by
  rw [sameAdjacentLink_apply, ite_eq_right h]

theorem up_append_intertwining (S : UpStep L n)
    (hup : A.sameAbove (d+1) = false) (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (R : Fin (d+2) → Rates) (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (hLast : R (Fin.last (d+1)) = S.base.rates)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hΛ : ∀ y, CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hprefix : ∀ t, 0 ≤ t → ∀ y (b : LegalState L A (d+1)),
      (∑' a, Λ y a * minimalKernel (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) t a b) =
        S.lowerKernel t (rowEquiv hy y) (rowEquiv hy (canonicalTop b)) * Λ (canonicalTop b) b)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (A.size (d+1))) (b : LegalState L A (d+2)) :
    HasSum (fun a => appendPrefixLink Λ (upAdjacentLink S hup hy hx) x a * minimalKernel R t a b)
      (S.upperKernel t (rowEquiv hx x) (rowEquiv hx (canonicalTop b)) *
        appendPrefixLink Λ (upAdjacentLink S hup hy hx) (canonicalTop b) b) := by
  let e := upEquiv S.base.rates hup hy hx
  let K := upKernelH S.base.rates S.h S.c
  apply appendPrefixLink_intertwining Λ _ R hR V hΛ hsupport (upAdjacentLink_probability S hup hy hx)
    (fun t y z => S.lowerKernel t (rowEquiv hy y) (rowEquiv hy z))
    (fun y z => tiltGenerator (chamberRawGenerator S.base.rates true) S.h S.c
      (rowEquiv hy y) (rowEquiv hy z))
    (fun y z => (chamberDoob_hasDerivWithinAt_zero S.base.rates S.base.admissible true S.h
      S.eigen.1 S.c (rowEquiv hy y) (rowEquiv hy z)).mono Ioi_subset_Ici_self)
    hprefix (fun t a b => K t (e a) (e b))
    (stochasticSemigroup_pullback e (upKernelH_stochasticSemigroup _ S.base.admissible S.eigen))
    (fun a b => (upKernelH_projected_derivative S.base.rates S.base.admissible hup hy hx R hLast
      S.h S.eigen.1 S.c a b).mono Ioi_subset_Ici_self)
    (fun t x y => S.upperKernel t (rowEquiv hx x) (rowEquiv hx y))
    _ t ht x b
  intro s hs u p
  exact e.hasSum_iff.mpr
    (theorem214_joint S.base.rates S.base.admissible S.eigen s hs (rowEquiv hx u) (e p))

theorem same_append_intertwining (S : SameStep L n)
    (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n) (hx : A.size (d+1) = n)
    (R : Fin (d+2) → Rates) (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (hLast : R (Fin.last (d+1)) = dualRates S.base.rates)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hΛ : ∀ y, CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hprefix : ∀ t, 0 ≤ t → ∀ y (b : LegalState L A (d+1)),
      (∑' a, Λ y a * minimalKernel (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) t a b) =
        S.lowerKernel t (rowEquiv hy y) (rowEquiv hy (canonicalTop b)) * Λ (canonicalTop b) b)
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (A.size (d+1))) (b : LegalState L A (d+2)) :
    HasSum (fun a => appendPrefixLink Λ (sameAdjacentLink S hsame hy hx) x a * minimalKernel R t a b)
      (S.upperKernel t (rowEquiv hx x) (rowEquiv hx (canonicalTop b)) *
        appendPrefixLink Λ (sameAdjacentLink S hsame hy hx) (canonicalTop b) b) := by
  let e := sameEquiv S.base.rates hsame hy hx
  let K := sameKernelH S.base.rates S.h S.c
  apply appendPrefixLink_intertwining Λ _ R hR V hΛ hsupport (sameAdjacentLink_probability S hsame hy hx)
    (fun t y z => S.lowerKernel t (rowEquiv hy y) (rowEquiv hy z))
    (fun y z => tiltGenerator (chamberRawGenerator S.base.rates false) S.h S.c
      (rowEquiv hy y) (rowEquiv hy z))
    (fun y z => (chamberDoob_hasDerivWithinAt_zero S.base.rates S.base.admissible false S.h
      S.eigen.1 S.c (rowEquiv hy y) (rowEquiv hy z)).mono Ioi_subset_Ici_self)
    hprefix (fun t a b => K t (e a) (e b))
    (stochasticSemigroup_pullback e (sameKernelH_stochasticSemigroup _ S.base.admissible S.eigen))
    (fun a b => (sameKernelH_projected_derivative S.base.rates S.base.admissible hsame hy hx R hLast
      S.h S.eigen.1 S.c a b).mono Ioi_subset_Ici_self)
    (fun t x y => S.upperKernel t (rowEquiv hx x) (rowEquiv hx y))
    _ t ht x b
  intro s hs u p
  exact e.hasSum_iff.mpr
    (theorem216_joint S.base.rates S.base.admissible S.eigen S.finiteLift s hs (rowEquiv hx u) (e p))

end KM.GeneralGibbs.AdjacentSource
