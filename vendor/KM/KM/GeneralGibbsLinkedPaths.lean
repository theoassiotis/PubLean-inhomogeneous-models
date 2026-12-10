module

public import KM.GeneralGibbsGlobalProjection
public import KM.GeneralGibbsPrefixDerivative
public import KM.GibbsMarkovProjection
public import DetStructures.MarkovFunctions.Lumping

/-! Genuine kernel intertwinings give observations of the constructed
array path law, including its conditional endpoint density for arbitrary
top-row mixtures. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open KM.NaturalAlternatingHorizon (mapStates mapStates_measurable)
open DetStructures (CountingProbability countingPushforward fdd)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ} {X : Type*}

/-- For a supported link, the actual time-zero projected counting mass is
the prescribed mixing law. -/
theorem linked_density_countingPushforward (π : LegalState L A d → X)
    (Λ : X → LegalState L A d → ℝ)
    (hΛ : ∀ x, CountingProbability (Λ x))
    (hsupport : ∀ x a, π a ≠ x → Λ x a = 0) (w : X → ℝ) :
    countingPushforward π (fun a => w (π a) * Λ (π a) a) = w := by
  funext x
  unfold countingPushforward
  have he (a : LegalState L A d) :
      (if π a = x then w (π a) * Λ (π a) a else 0) = w x * Λ x a := by
    by_cases h : π a = x
    · simp [h]
    · simp [h, hsupport x a h]
  simp_rw [he]
  rw [tsum_mul_left, (hΛ x).2.2, mul_one]

/-- The observable of the actual linked array paths has the full
finite-dimensional distribution of the observed semigroup. -/
theorem globalPathLawFrom_linked_observed_fdd (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (π : LegalState L A d → X) (Λ : X → LegalState L A d → ℝ)
    (hΛ : ∀ x, CountingProbability (Λ x))
    (hsupport : ∀ x a, π a ≠ x → Λ x a = 0)
    (P : ℝ → X → X → ℝ)
    (hinter : ∀ t, 0 ≤ t → ∀ x b, HasSum (fun a => Λ x a * minimalKernel R t a b)
      (P t x (π b) * Λ (π b) b))
    {w : X → ℝ} (hw : CountingProbability w)
    (m : ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (x : Fin (m+1) → X) :
    globalPathLawFrom R hR V (fun a => w (π a) * Λ (π a) a)
        {f | (fun j => π (PathSpace.eval (times j) f)) = x} =
      ENNReal.ofReal (fdd P w (fun j => (times j : ℝ)) x) := by
  let ν (a : LegalState L A d) := w (π a) * Λ (π a) a
  let ts (j : Fin (m+1)) : ℝ := times j
  let obs (f : ArrayPath L A d) (j : Fin (m+1)) := PathSpace.eval (times j) f
  let project (a : Fin (m+1) → LegalState L A d) (j : Fin (m+1)) := π (a j)
  have hν : CountingProbability ν :=
    DetStructures.MarkovFunctions.linked_countingProbability π Λ hΛ hsupport hw
  have hK := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hK' (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
      CountingProbability (minimalKernel R t a) := ⟨hK.1 t ht a, hK.2.1 t ht a⟩
  have hts (j : Fin (m+1)) : 0 ≤ ts j := (times j).prop
  have htsmono : Monotone ts := fun i j hij => NNReal.coe_le_coe.mpr (hmono hij)
  have hfull := globalPathLawFrom_arrayPathFDD R hR V hν m times hmono
  have hprob := DetStructures.MarkovFunctions.fdd_countingProbability
    (minimalKernel R) hK' hν m ts hts htsmono
  have hproj := DetStructures.MarkovFunctions.fdd_projection_hasSum π Λ hΛ hsupport
    (minimalKernel R) P hK' hinter hw m ts hts htsmono x
  apply GibbsMarkovProjection.projected_fdd_mass (globalPathLawFrom R hR V ν)
    obs (Measurable.of_eval fun _ => PathSpace.measurable_eval _) project x
    (fdd (minimalKernel R) ν ts) (fdd P w ts x) hprob.1 hfull
  apply hproj.congr_fun
  intro a
  by_cases ha : project a = x <;> simp only [project, ν, ha, ite_true, ite_false]

                                                                        
                                                                         
theorem globalPathLawFrom_linked_row {k : ℕ} (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (π : LegalState L A d → Chamber L k) (Λ : Chamber L k → LegalState L A d → ℝ)
    (hΛ : ∀ x, CountingProbability (Λ x))
    (hsupport : ∀ x a, π a ≠ x → Λ x a = 0)
    (P : ℝ → Chamber L k → Chamber L k → ℝ)
    (hinter : ∀ t, 0 ≤ t → ∀ x b, HasSum (fun a => Λ x a * minimalKernel R t a b)
      (P t x (π b) * Λ (π b) b))
    {w : Chamber L k → ℝ} (hw : CountingProbability w) :
    RowPathFDD (globalPathLawFrom R hR V (fun a => w (π a) * Λ (π a) a))
      (fun a => w (π a) * Λ (π a) a) π P := by
  intro m times hmono x
  rw [linked_density_countingPushforward π Λ hΛ hsupport w]
  exact globalPathLawFrom_linked_observed_fdd R hR V π Λ hΛ hsupport P hinter hw m times hmono x

/-- At every nonnegative time the full actual endpoint has the same
conditional link, with the observed semigroup evolving its mixing law. -/
theorem globalPathLawFrom_linked_endpoint (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (π : LegalState L A d → X) (Λ : X → LegalState L A d → ℝ)
    (hΛ : ∀ x, CountingProbability (Λ x))
    (hsupport : ∀ x a, π a ≠ x → Λ x a = 0)
    (P : ℝ → X → X → ℝ)
    (hinter : ∀ t, 0 ≤ t → ∀ x b, HasSum (fun a => Λ x a * minimalKernel R t a b)
      (P t x (π b) * Λ (π b) b))
    {w : X → ℝ} (hw : CountingProbability w) (t : ℝ) (ht : 0 ≤ t)
    (b : LegalState L A d) :
    globalPathLawFrom R hR V (fun a => w (π a) * Λ (π a) a) {f | PathSpace.eval t f = b} =
      ENNReal.ofReal (evolveTop w P t (π b) * Λ (π b) b) := by
  let ν (a : LegalState L A d) := w (π a) * Λ (π a) a
  have hν : CountingProbability ν :=
    DetStructures.MarkovFunctions.linked_countingProbability π Λ hΛ hsupport hw
  have hK := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hfull := globalPathLawFrom_arrayPathFDD R hR V hν 0
    (fun _ => (⟨t,ht⟩ : ℝ≥0)) monotone_const (fun _ => b)
  have hevent :
      {f : ArrayPath L A d | (fun _ : Fin 1 => PathSpace.eval t f) = (fun _ => b)} =
      {f | PathSpace.eval t f = b} := by
    ext f
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  change globalPathLawFrom R hR V ν
    {f : ArrayPath L A d | (fun _ : Fin 1 => PathSpace.eval t f) = (fun _ => b)} =
      ENNReal.ofReal (fdd (minimalKernel R) ν (fun _ => t) (fun _ => b)) at hfull
  rw [hevent] at hfull
  rw [hfull, fdd, Fin.prod_univ_zero, mul_one]
  exact congrArg ENNReal.ofReal
    (DetStructures.MarkovFunctions.linked_evolution π Λ hΛ hsupport (minimalKernel R t) (P t)
      (fun a => ⟨hK.1 t ht a, hK.2.1 t ht a⟩) (hinter t ht) hw b)

#print axioms linked_density_countingPushforward
#print axioms globalPathLawFrom_linked_observed_fdd
#print axioms globalPathLawFrom_linked_row
#print axioms globalPathLawFrom_linked_endpoint


/-- The projection is a measurable map to actual càdlàg paths and its
pushforward has the same finite-dimensional law as the row observations. -/
theorem globalPathLawFrom_linked_map_fdd [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (π : LegalState L A d → X) (Λ : X → LegalState L A d → ℝ)
    (hΛ : ∀ x, CountingProbability (Λ x))
    (hsupport : ∀ x a, π a ≠ x → Λ x a = 0)
    (P : ℝ → X → X → ℝ)
    (hinter : ∀ t, 0 ≤ t → ∀ x b, HasSum (fun a => Λ x a * minimalKernel R t a b)
      (P t x (π b) * Λ (π b) b))
    {w : X → ℝ} (hw : CountingProbability w)
    (m : ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (x : Fin (m+1) → X) :
    (globalPathLawFrom R hR V (fun a => w (π a) * Λ (π a) a)).map (mapStates π)
        {f | (fun j => PathSpace.eval (times j) f) = x} =
      ENNReal.ofReal (fdd P w (fun j => (times j : ℝ)) x) := by
  have hm : Measurable (mapStates π) := mapStates_measurable (measurable_of_countable _)
  have hE : MeasurableSet {f : PathSpace.Space X |
      (fun j => PathSpace.eval (times j) f) = x} :=
    (Measurable.of_eval fun _ => PathSpace.measurable_eval _) (measurableSet_singleton x)
  rw [Measure.map_apply hm hE]
  exact globalPathLawFrom_linked_observed_fdd R hR V π Λ hΛ hsupport P hinter hw m times hmono x

/-- An observed row of a lower prefix has the same finite-dimensional law
in the full actual array. Its initial mass is composed by pushforward. -/
theorem globalPathLawFrom_row_of_restrict {e k : ℕ} (h : d ≤ e)
    (R : Fin e → Rates) (S : Fin d → Rates) (hRS : ∀ l, S l = R (Fin.castLE h l))
    (hR : ∀ l, PhysicalRates L (R l)) (hS : ∀ l, PhysicalRates L (S l))
    (V : ∀ l, SitePotential L (R l)) (W : ∀ l, SitePotential L (S l))
    (π : LegalState L A d → Chamber L k) (P : ℝ → Chamber L k → Chamber L k → ℝ)
    {w : LegalState L A e → ℝ} (hw : CountingProbability w)
    (hrow : RowPathFDD
      (globalPathLawFrom S hS W (countingPushforward (restrictLegal h) w))
      (countingPushforward (restrictLegal h) w) π P) :
    RowPathFDD (globalPathLawFrom R hR V w) w (π ∘ restrictLegal h) P := by
  let p : LegalState L A e → LegalState L A d := restrictLegal h
  have hm : Measurable (mapStates p) := mapStates_measurable (measurable_of_countable _)
  intro m times hmono x
  let E : Set (ArrayPath L A d) := {f | (fun j => π (PathSpace.eval (times j) f)) = x}
  let obs (f : ArrayPath L A d) (j : Fin (m+1)) := PathSpace.eval (times j) f
  have hObs : Measurable obs := Measurable.of_eval fun _ => PathSpace.measurable_eval _
  have hE : MeasurableSet E := by
    change MeasurableSet (obs ⁻¹' {a : Fin (m+1) → LegalState L A d |
      (fun j => π (a j)) = x})
    exact hObs (Set.to_countable _).measurableSet
  have hevent : (mapStates p) ⁻¹' E =
      {f : ArrayPath L A e | (fun j => (π ∘ restrictLegal h) (PathSpace.eval (times j) f)) = x} :=
    rfl
  rw [← hevent, ← Measure.map_apply hm hE,
    globalPathLawFrom_map_restrict_of_rates_eq h R S hRS hR hS V W hw]
  change globalPathLawFrom S hS W (countingPushforward (restrictLegal h) w) E = _
  rw [show globalPathLawFrom S hS W (countingPushforward (restrictLegal h) w) E =
    ENNReal.ofReal (fdd P (countingPushforward π (countingPushforward (restrictLegal h) w))
      (fun j => (times j : ℝ)) x) from hrow m times hmono x]
  congr 2
  exact funext (DetStructures.MarkovFunctions.countingPushforward_comp (restrictLegal h) π hw)

#print axioms globalPathLawFrom_linked_map_fdd
#print axioms globalPathLawFrom_row_of_restrict


namespace AppendTransfer

open AppendCarrier AppendLift

/-- Restrict a lifted array link to its lower prefix. The upper coordinate
has exactly one legal extension at each supported lower prefix. -/
theorem arrayLink_prefix_countingPushforward
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (p : ProjectedState (L := L) (A := A) (d := d)) :
    countingPushforward lowerPrefix (arrayLink Λ p) = Λ p.val.1 := by
  classical
  funext b
  unfold countingPushforward
  by_cases hy : canonicalTop b = p.val.1
  · let q : Extended (L := L) (A := A) (d := d) := ⟨(b,p.val.2), hy.symm ▸ p.prop⟩
    let a := fromExtended q
    have hb : lowerPrefix a = b := lowerPrefix_fromExtended q
    have hx : canonicalTop a = p.val.2 := canonicalTop_fromExtended q
    rw [tsum_eq_single a]
    · simp only [hb, ite_true, arrayLink_eq, hx]
    · intro c hc
      by_cases hp : lowerPrefix c = b
      · have hcx : canonicalTop c ≠ p.val.2 := by
          intro h
          have he : toExtended c = q := Subtype.ext (Prod.ext hp h)
          exact hc (equiv.injective (show toExtended c = toExtended a from
            he.trans (toExtended_fromExtended q).symm))
        simp only [hp, ite_true, arrayLink_eq, hcx, ite_false]
      · simp only [hp, ite_false]
  · have hz := hsupport p.val.1 b hy
    rw [hz]
    calc
      _ = ∑' _ : LegalState L A (d+2), (0 : ℝ) := by
        apply tsum_congr
        intro a
        by_cases h : lowerPrefix a = b
        · simp only [h, arrayLink_eq, hz, ite_self]
        · simp only [h, ite_false]
      _ = 0 := tsum_zero

/-- The actual initial lower-prefix law of an appended Gibbs mixture is a
lower-prefix link mixture with the adjacent pair's lower marginal. -/
theorem appendPrefixLink_prefix_countingPushforward
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (M : CanonicalRow L (A.size (d+1)) → ProjectedState (L := L) (A := A) (d := d) → ℝ)
    (hΛ : ∀ y, CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hM : ∀ x, CountingProbability (M x))
    (hMsupport : ∀ x p, p.val.2 ≠ x → M x p = 0)
    {w : CanonicalRow L (A.size (d+1)) → ℝ} (hw : CountingProbability w) :
    countingPushforward lowerPrefix
      (fun a => w (canonicalTop a) * appendPrefixLink Λ M (canonicalTop a) a) =
        fun b => countingPushforward (fun p : ProjectedState (L := L) (A := A) (d := d) => p.val.1)
          (fun p => w p.val.2 * M p.val.2 p) (canonicalTop b) * Λ (canonicalTop b) b := by
  let ν (p : ProjectedState (L := L) (A := A) (d := d)) := w p.val.2 * M p.val.2 p
  have hν : CountingProbability ν :=
    DetStructures.MarkovFunctions.linked_countingProbability
      (fun p : ProjectedState (L := L) (A := A) (d := d) => p.val.2) M hM hMsupport hw
  have he (a : LegalState L A (d+2)) :
      w (canonicalTop a) * appendPrefixLink Λ M (canonicalTop a) a =
        ∑' p, ν p * arrayLink Λ p a := by
    rw [(arrayLink_hasSum_single Λ hsupport ν a).tsum_eq]
    change w (canonicalTop a) * (M (canonicalTop a) (lastPair a) * arrayLink Λ (lastPair a) a) =
      (w (canonicalTop a) * M (canonicalTop a) (lastPair a)) * arrayLink Λ (lastPair a) a
    exact (mul_assoc _ _ _).symm
  rw [show (fun a => w (canonicalTop a) * appendPrefixLink Λ M (canonicalTop a) a) =
    (fun a => ∑' p, ν p * arrayLink Λ p a) from funext he]
  funext b
  have hAssoc := DetStructures.counting_matrix_assoc (p := fun _ : Unit => ν)
    (q := arrayLink Λ) (r := fun a => DetStructures.delta (lowerPrefix a))
    (fun _ => hν) (arrayLink_countingProbability Λ hΛ hsupport)
    (fun a => DetStructures.delta_countingProbability (lowerPrefix a)) () b
  simp only [← DetStructures.countingPushforward_eq_delta,
    arrayLink_prefix_countingPushforward Λ hsupport] at hAssoc
  rw [hAssoc, countingPushforward, ← tsum_mul_right]
  apply tsum_congr
  intro p
  by_cases hp : p.val.1 = canonicalTop b
  · simp [ν, hp]
  · rw [hsupport _ _ (Ne.symm hp), mul_zero, ite_eq_right hp, zero_mul]

#print axioms arrayLink_prefix_countingPushforward
#print axioms appendPrefixLink_prefix_countingPushforward

end AppendTransfer

end KM.GeneralGibbs
