module

public import InhomogeneousModels.ScalarBirth
public import InhomogeneousModels.ScalarDiscrete
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
namespace InhomogeneousModels

theorem continuous_birthSymbol (t : ℝ) : Continuous (birthSymbol t) := by
  exact (continuous_const (y := -(t : ℂ))).mul continuous_id |>.cexp

theorem differentiable_birthSymbol (t : ℝ) : Differentiable ℂ (birthSymbol t) :=
  (differentiable_const (c := -(t : ℂ))).mul differentiable_id |>.cexp

theorem birthSymbol_hasDerivAt (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => birthSymbol s w) (-w * birthSymbol t w) t := by
  have h := (((hasDerivAt_id t).ofReal_comp.neg).mul_const w).cexp
  convert h using 1
  · rfl
  · simp only [birthSymbol, id_eq, Pi.neg_apply, Complex.ofReal_one, neg_one_mul]
    ring

namespace Contour

/-- Differentiation under the paper's contour integral for the exponential symbol.
Compactness gives a uniform bound in time; piecewise regularity supplies the
integrable density of the original contour. -/
theorem integral_birthSymbol_hasDerivAt (C : Contour) (q : ℂ → ℂ)
    (hq : ContinuousOn q C.trace) (t : ℝ) :
    HasDerivAt (fun s : ℝ => C.integral (fun w => q w * birthSymbol s w))
      (C.integral (fun w => q w * (-w * birthSymbol t w))) t := by
  let F (s u : ℝ) : ℂ := q (C.curve u) * birthSymbol s (C.curve u) * deriv C.curve u
  let F' (s u : ℝ) : ℂ :=
    q (C.curve u) * (-C.curve u * birthSymbol s (C.curve u)) * deriv C.curve u
  have htrace : IsCompact C.trace := isCompact_Icc.image_of_continuousOn C.continuousOn
  have hcont : Continuous (fun p : ℝ × ℂ => -p.2 * birthSymbol p.1 p.2) := by
    unfold birthSymbol
    exact continuous_snd.neg.mul ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
      continuous_snd).cexp
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod htrace).exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ C.trace))
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  have hqexp (s : ℝ) : ContinuousOn (fun w => q w * birthSymbol s w) C.trace :=
    hq.mul (continuous_birthSymbol s).continuousOn
  have hqexp' (s : ℝ) : ContinuousOn (fun w => q w * (-w * birthSymbol s w)) C.trace :=
    hq.mul (continuous_id.neg.mul (continuous_birthSymbol s)).continuousOn
  have hF (s : ℝ) : IntervalIntegrable (F s) volume 0 1 :=
    C.lineIntegrable (hqexp s)
  have hF' (s : ℝ) : IntervalIntegrable (F' s) volume 0 1 :=
    C.lineIntegrable (hqexp' s)
  have hdiff (s u : ℝ) : HasDerivAt (fun s => F s u) (F' s u) s := by
    exact ((birthSymbol_hasDerivAt (C.curve u) s).const_mul (q (C.curve u))).mul_const
      (deriv C.curve u)
  have hbound (u : ℝ) (hu : u ∈ Ι (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Ioo (t - 1) (t + 1)) :
      ‖F' s u‖ ≤ B * ‖q (C.curve u) * deriv C.curve u‖ := by
    have hu' : C.curve u ∈ C.trace := ⟨u, by
      rw [uIoc_of_le zero_le_one] at hu
      exact ⟨hu.1.le, hu.2⟩, rfl⟩
    have hfactor : ‖-C.curve u * birthSymbol s (C.curve u)‖ ≤ B :=
      (hK (s, C.curve u) ⟨⟨hs.1.le, hs.2.le⟩, hu'⟩).trans (le_max_left _ _)
    calc
      ‖F' s u‖ = ‖-C.curve u * birthSymbol s (C.curve u)‖ *
          ‖q (C.curve u) * deriv C.curve u‖ := by
        dsimp [F']
        simp only [norm_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Ioo (t - 1) (t + 1))
    (bound := fun u => B * ‖q (C.curve u) * deriv C.curve u‖)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable_restrict_uIoc)
    (hF t) (hF' t).aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall hbound)
    ((C.lineIntegrable hq).norm.const_mul B)
    (Eventually.of_forall fun u _ s _ => hdiff s u)
  exact h.2.div_const twoPiI

end Contour

/-- The exponential contour kernel solves the backward Kolmogorov equation.
The factor identity `p (x+1) = p x (1-w/a_x)` gives the spatial generator. -/
theorem toeplitz_birthSymbol_hasDerivAt {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s : ℝ => toeplitz a C (birthSymbol s) x y)
      ((a.atSite x : ℂ) * (toeplitz a C (birthSymbol t) (x + 1) y -
        toeplitz a C (birthSymbol t) x y)) t := by
  let q (k : ℕ) (w : ℂ) := p a k w / p a (y + 1) w
  have hq (k : ℕ) : ContinuousOn (q k) C.trace :=
    (differentiable_p a k).continuous.continuousOn.div
      (differentiable_p a (y + 1)).continuous.continuousOn
      (fun w hw => p_ne_zero_on_trace hC (y + 1) hw)
  have h := (C.integral_birthSymbol_hasDerivAt (q x) (hq x) t).const_mul
    (-(a.atSite y : ℂ)⁻¹)
  have hf₁ : ContinuousOn (fun w => q (x + 1) w * birthSymbol t w) C.trace :=
    (hq (x + 1)).mul (continuous_birthSymbol t).continuousOn
  have hf₀ : ContinuousOn (fun w => q x w * birthSymbol t w) C.trace :=
    (hq x).mul (continuous_birthSymbol t).continuousOn
  have hsub : C.integral (fun w => q (x + 1) w * birthSymbol t w -
      q x w * birthSymbol t w) =
      C.integral (fun w => q (x + 1) w * birthSymbol t w) -
        C.integral (fun w => q x w * birthSymbol t w) := by
    have heq : (fun w => q (x + 1) w * birthSymbol t w - q x w * birthSymbol t w) =
        (fun w => q (x + 1) w * birthSymbol t w + (-1 : ℂ) *
          (q x w * birthSymbol t w)) := by funext w; ring
    have hneg : ContinuousOn (fun w => (-1 : ℂ) * (q x w * birthSymbol t w)) C.trace :=
      continuousOn_const.mul hf₀
    rw [heq]
    rw [C.integral_add hf₁ hneg, C.integral_const_mul]
    ring
  have heq : C.integral (fun w => q x w * (-w * birthSymbol t w)) =
      (a.atSite x : ℂ) *
        (C.integral (fun w => q (x + 1) w * birthSymbol t w) -
          C.integral (fun w => q x w * birthSymbol t w)) := by
    rw [← hsub, ← C.integral_const_mul]
    apply C.integral_congr
    intro w hw
    dsimp only [q]
    rw [p_succ a x]
    field_simp [a.atSite_ne_zero x, p_ne_zero_on_trace hC (y + 1) hw]
    ring
  rw [heq] at h
  convert h using 1
  · rfl
  · dsimp only [toeplitz, q]
    ring

/-- Lemma 3.14 follows from the time-zero Bernoulli residue evaluation,
the contour backward equation, and uniqueness of the uniformized solution. -/
theorem lemma314_of_lemma312 (h312 : Lemma312) : Lemma314 := by
  apply lemma314_of_contour_backward
  · intro a R C hR hC x y
    have hs : birthSymbol 0 = bernoulliSymbol 0 := by
      funext w
      simp [birthSymbol, bernoulliSymbol]
    rw [hs, h312 a R C hR hC 0 x y]
    by_cases hxy : x = y
    · subst y
      simp [bernoulliMass, delta]
    · simp only [bernoulliMass, zero_mul, sub_zero, delta, ite_eq_right hxy]
      split_ifs with hsucc heq
      · norm_num
      · exact False.elim (hxy heq.symm)
      · norm_num
  · intro a R C hR hC t ht x y hyx
    exact toeplitz_eq_zero_of_lt hC (differentiable_birthSymbol t).differentiableOn hyx
  · intro a R C hR hC t ht x y
    exact toeplitz_birthSymbol_hasDerivAt hC t x y

/-- Lemma 3.14: the contour exponential is the independent pure-birth clock law. -/
theorem lemma314 : Lemma314 := lemma314_of_lemma312 lemma312

end InhomogeneousModels
