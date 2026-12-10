module

public import KM.GeneralGibbsAppendTransfer
public import Mathlib.Analysis.Normed.Group.Tannery
public import DetStructures.MarkovFunctions.Evolution

/-! An established lower-prefix intertwining supplies the signed
lower-prefix generator relation needed to append another row. The finite
incoming column bounds the small-time slopes independently of the initial
array, allowing differentiation of arbitrary summable link mixtures. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped BigOperators Interval Topology

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

private theorem minimalKernel_slope_norm_bound (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (a b : LegalState L A d) (t : ℝ) (ht : 0 < t) :
    ‖slope (fun s => minimalKernel R s a b) 0 t‖ ≤
      ∑ z : Incoming R b, ‖clockGenerator L A R z.val.val b.val‖ := by
  let q (z : Incoming R b) := clockGenerator L A R z.val.val b.val
  let C := ∑ z : Incoming R b, ‖q z‖
  let F (s : ℝ) := ∑ z : Incoming R b, minimalKernel R s a z.val * q z
  have hK := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hF (s : ℝ) (hs : s ∈ Ι (0:ℝ) t) : ‖F s‖ ≤ C := by
    have hs₀ : 0 ≤ s := (uIoc_of_le ht.le ▸ hs).1.le
    calc
      ‖F s‖ ≤ ∑ z : Incoming R b, ‖minimalKernel R s a z.val * q z‖ := norm_sum_le _ _
      _ ≤ C := by
        apply Finset.sum_le_sum
        intro z _
        rw [norm_mul, Real.norm_eq_abs (minimalKernel R s a z.val),
          abs_of_nonneg (hK.1 s hs₀ a z.val)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (DetStructures.countingProbability_le_one
            ⟨hK.1 s hs₀ a, hK.2.1 s hs₀ a⟩ z.val)
  have hintegral : ‖(∫ s in (0 : ℝ)..t, F s)‖ ≤ C * t := by
    simpa only [sub_zero, abs_of_pos ht] using intervalIntegral.norm_integral_le_of_norm_le_const hF
  rw [slope_def_field, sub_zero, hK.2.2.1 a b,
    minimalKernel_forward_integral R hR a b t ht.le, add_sub_cancel_left,
    norm_div, Real.norm_eq_abs t, abs_of_pos ht, div_le_iff₀ ht]
  exact hintegral

/-- Each weighted array kernel column differentiates to its genuine signed
generator sum at zero, for arbitrary summable nonnegative starting mass. -/
theorem minimalKernel_mixture_hasDerivWithinAt_zero (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (w : LegalState L A d → ℝ) (hw₀ : ∀ a, 0 ≤ w a) (hw : Summable w)
    (b : LegalState L A d) :
    HasDerivWithinAt (fun t => ∑' a, w a * minimalKernel R t a b)
      (∑' a, w a * clockGenerator L A R a.val b.val) (Ioi 0) 0 := by
  let P (t : ℝ) (a : LegalState L A d) := minimalKernel R t a b
  let q (a : LegalState L A d) := clockGenerator L A R a.val b.val
  let C := ∑ z : Incoming R b, ‖q z.val‖
  let f (t : ℝ) (a : LegalState L A d) := w a * slope (fun s => P s a) 0 t
  have hK := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hsum (t : ℝ) (ht : 0 ≤ t) : Summable (fun a => w a * P t a) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hw₀ a) (hK.1 t ht a b))
      (fun a => mul_le_of_le_one_right (hw₀ a)
        (DetStructures.countingProbability_le_one
          ⟨hK.1 t ht a, hK.2.1 t ht a⟩ b)) hw
  have hD (a : LegalState L A d) :
      Tendsto (fun t => f t a) (𝓝[>] (0 : ℝ)) (𝓝 (w a * q a)) := by
    have hd := (minimalKernel_hasDerivWithinAt_zero R hR V a b).mono Ioi_subset_Ici_self
    apply Tendsto.const_mul
    exact (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hd
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, ‖f t a‖ ≤ w a * C := by
    filter_upwards [self_mem_nhdsWithin] with t ht a
    rw [show f t a = w a * slope (fun s => P s a) 0 t from rfl,
      norm_mul, Real.norm_eq_abs (w a), abs_of_nonneg (hw₀ a)]
    exact mul_le_mul_of_nonneg_left (minimalKernel_slope_norm_bound R hR V a b t ht) (hw₀ a)
  have hT := tendsto_tsum_of_dominated_convergence (hw.mul_right C) hD hbound
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mpr
  refine (tendsto_congr' ?_).mp hT
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hdiff := (hsum t ht.le).sub (hsum 0 le_rfl)
  change (∑' a, f t a) = slope (fun s => ∑' a, w a * P s a) 0 t
  simp only [slope_def_field, sub_zero, ← (hsum t ht.le).tsum_sub (hsum 0 le_rfl), div_eq_mul_inv]
  rw [← hdiff.tsum_mul_right t⁻¹]
  apply tsum_congr
  intro a
  simp only [f, slope_def_field, sub_zero, div_eq_mul_inv]
  ring

/-- A lower semigroup identity with its observed endpoint marginal
differentiates to the signed generator identity needed by the append step. -/
theorem prefix_generator_intertwining_of_semigroup {Y : Type*}
    (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (V : ∀ l, SitePotential L (R l)) (π : LegalState L A d → Y)
    (Λ : Matrix Y (LegalState L A d) ℝ)
    (hΛ : ∀ y, DetStructures.CountingProbability (Λ y))
    (P : ℝ → Y → Y → ℝ) (Q : Matrix Y Y ℝ)
    (hd : ∀ x y, HasDerivWithinAt (fun h => P h x y) (Q x y) (Ioi 0) 0)
    (hsemigroup : ∀ t, 0 ≤ t → ∀ y b, (∑' a, Λ y a * minimalKernel R t a b) =
      P t y (π b) * Λ (π b) b)
    (y : Y) (b : LegalState L A d) :
    HasSum (fun a => Λ y a * clockGenerator L A R a.val b.val) (Q y (π b) * Λ (π b) b) := by
  let F (t : ℝ) := ∑' a, Λ y a * minimalKernel R t a b
  let f (a : LegalState L A d) := Λ y a * clockGenerator L A R a.val b.val
  have hD : HasDerivWithinAt F (∑' a, f a) (Ioi 0) 0 :=
    minimalKernel_mixture_hasDerivWithinAt_zero R hR V (Λ y) (hΛ y).1 (hΛ y).2.1 b
  have hD' : HasDerivWithinAt F (Q y (π b) * Λ (π b) b) (Ioi 0) 0 :=
    ((hd y (π b)).mul_const (Λ (π b) b)).congr
      (fun t ht => hsemigroup t ht.le y b) (hsemigroup 0 le_rfl y b)
  have heq : (∑' a, f a) = Q y (π b) * Λ (π b) b := by
    have hzero : (0 : ℝ) ∉ Ioi 0 := by simp
    exact tendsto_nhds_unique
      ((hasDerivWithinAt_iff_tendsto_slope' hzero).mp hD)
      ((hasDerivWithinAt_iff_tendsto_slope' hzero).mp hD')
  have hsupport : (Function.support f).Finite :=
    (clockGenerator_finite_predecessors R b).subset (fun a ha =>
      right_ne_zero_of_mul ha)
  exact heq ▸ (summable_of_hasFiniteSupport hsupport).hasSum

#print axioms minimalKernel_mixture_hasDerivWithinAt_zero
#print axioms prefix_generator_intertwining_of_semigroup


namespace AppendTransfer

open AppendCarrier AppendLift

variable (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
variable (M : CanonicalRow L (A.size (d+1)) →
  ProjectedState (L := L) (A := A) (d := d) → ℝ)

/-- The extended upper-row link first uses the adjacent-pair link, then
uses the lower-prefix link while keeping the already chosen upper row. -/
def appendPrefixLink (x : CanonicalRow L (A.size (d+1))) (a : LegalState L A (d+2)) : ℝ :=
  M x (lastPair a) * arrayLink Λ (lastPair a) a

theorem appendPrefixLink_support
    (hM : ∀ x p, p.val.2 ≠ x → M x p = 0)
    (x : CanonicalRow L (A.size (d+1))) (a : LegalState L A (d+2))
    (h : canonicalTop a ≠ x) : appendPrefixLink Λ M x a = 0 := by
  rw [appendPrefixLink, hM x (lastPair a) h, zero_mul]

theorem appendPrefixLink_countingProbability
    (hΛ : ∀ y, DetStructures.CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hM : ∀ x, DetStructures.CountingProbability (M x))
    (x : CanonicalRow L (A.size (d+1))) :
    DetStructures.CountingProbability (appendPrefixLink Λ M x) := by
  apply DetStructures.MarkovFunctions.linked_countingProbability lastPair (arrayLink Λ)
    (arrayLink_countingProbability Λ hΛ hsupport) _ (hM x)
  exact fun p a hp => arrayLink_eq_zero_of_ne_lastPair Λ hsupport p a hp.symm

/-- One append step propagates the prefix semigroup intertwining to the
larger array. The two-row inputs are its stochastic law, its small-time
generator formula and its own upper-row intertwining. -/
theorem appendPrefixLink_intertwining (R : Fin (d+2) → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (hΛ : ∀ y, DetStructures.CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hM : ∀ x, DetStructures.CountingProbability (M x))
    (P₀ : ℝ → CanonicalRow L (A.size d) → CanonicalRow L (A.size d) → ℝ)
    (Q : Matrix (CanonicalRow L (A.size d)) (CanonicalRow L (A.size d)) ℝ)
    (hd₀ : ∀ y z, HasDerivWithinAt (fun h => P₀ h y z) (Q y z) (Ioi 0) 0)
    (hprefix : ∀ s, 0 ≤ s → ∀ y (b : LegalState L A (d+1)),
      (∑' a, Λ y a * minimalKernel (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) s a b) =
        P₀ s y (canonicalTop b) * Λ (canonicalTop b) b)
    (P : ℝ → ProjectedState (L := L) (A := A) (d := d) →
      ProjectedState (L := L) (A := A) (d := d) → ℝ)
    (hP : DetStructures.StochasticSemigroup P)
    (hd : ∀ p q, HasDerivWithinAt (fun h => P h p q) (projectedGenerator R Q p q) (Ioi 0) 0)
    (P₁ : ℝ → CanonicalRow L (A.size (d+1)) → CanonicalRow L (A.size (d+1)) → ℝ)
    (hupper : ∀ s, 0 ≤ s → ∀ x b,
      HasSum (fun a => M x a * P s a b) (P₁ s x b.val.2 * M b.val.2 b))
    (t : ℝ) (ht : 0 ≤ t) (x : CanonicalRow L (A.size (d+1))) (b : LegalState L A (d+2)) :
    HasSum (fun a => appendPrefixLink Λ M x a * minimalKernel R t a b)
      (P₁ t x (canonicalTop b) * appendPrefixLink Λ M (canonicalTop b) b) := by
  have hgen := prefix_generator_intertwining_of_semigroup
    (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l))
    (fun l => hR _) (fun l => V _) canonicalTop Λ hΛ P₀ Q hd₀ hprefix
  have hfull := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hpair (p : ProjectedState (L := L) (A := A) (d := d)) (a : LegalState L A (d+2)) :=
    (semigroup_intertwining R hR V Q Λ hΛ hsupport hgen P hP hd p t ht a).1
  have hstep := DetStructures.MarkovFunctions.linked_evolution lastPair (arrayLink Λ)
    (arrayLink_countingProbability Λ hΛ hsupport)
    (fun p a hp => arrayLink_eq_zero_of_ne_lastPair Λ hsupport p a hp.symm)
    (minimalKernel R t) (P t) (fun a => ⟨hfull.1 t ht a, hfull.2.1 t ht a⟩)
    hpair (hM x) b
  change (∑' a, appendPrefixLink Λ M x a * minimalKernel R t a b) =
    (∑' p, M x p * P t p (lastPair b)) * arrayLink Λ (lastPair b) b at hstep
  rw [(hupper t ht x (lastPair b)).tsum_eq, mul_assoc] at hstep
  change (∑' a, appendPrefixLink Λ M x a * minimalKernel R t a b) =
    P₁ t x (canonicalTop b) * appendPrefixLink Λ M (canonicalTop b) b at hstep
  rw [← hstep]
  have hmass := appendPrefixLink_countingProbability Λ M hΛ hsupport hM x
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le
    (fun a => mul_nonneg (hmass.1 a) (hfull.1 t ht a b))
    (fun a => mul_le_of_le_one_right (hmass.1 a)
      (DetStructures.countingProbability_le_one ⟨hfull.1 t ht a, hfull.2.1 t ht a⟩ b))
    hmass.2.1

#print axioms appendPrefixLink_intertwining

end AppendTransfer

end KM.GeneralGibbs
