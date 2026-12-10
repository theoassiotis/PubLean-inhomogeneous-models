module

public import InhomogeneousModels.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace InhomogeneousModels

theorem twoPiI_ne_zero : twoPiI ≠ 0 := by
  unfold twoPiI
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

namespace Contour

private def cutAt (C : Contour) (k : ℕ) : ℝ :=
  C.cuts ⟨min k C.segments, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem cutAt_zero (C : Contour) : C.cutAt 0 = 0 := by
  simpa [cutAt] using C.firstCut

private theorem cutAt_last (C : Contour) : C.cutAt C.segments = 1 := by
  simpa [cutAt, Fin.last] using C.lastCut

private theorem cutAt_eq (C : Contour) {k : ℕ} (hk : k ≤ C.segments) :
    C.cutAt k = C.cuts ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [cutAt, min_eq_left hk]

private theorem cutAt_interval (C : Contour) (i : Fin (C.segments + 1)) :
    C.cuts i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← C.firstCut]
    exact C.cutsStrict.monotone (Fin.zero_le _)
  · rw [← C.lastCut]
    exact C.cutsStrict.monotone (Fin.le_last _)

private theorem segment_subset (C : Contour) (i : Fin C.segments) :
    Icc (C.cuts i.castSucc) (C.cuts i.succ) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (C.cutAt_interval i.castSucc).1 (C.cutAt_interval i.succ).2

private theorem segment_lt (C : Contour) (i : Fin C.segments) :
    C.cuts i.castSucc < C.cuts i.succ :=
  C.cutsStrict (Fin.castSucc_lt_succ (i := i))

private theorem segment_integrable (C : Contour) {f : ℂ → ℂ}
    (hf : ContinuousOn f C.trace) (i : Fin C.segments) :
    IntervalIntegrable (fun t => f (C.curve t) * deriv C.curve t) volume
      (C.cuts i.castSucc) (C.cuts i.succ) := by
  let a := C.cuts i.castSucc
  let b := C.cuts i.succ
  have hab : a < b := C.segment_lt i
  have hs : ContDiffOn ℝ 1 C.curve (Icc a b) := C.smooth i
  have hc : ContinuousOn (fun t => f (C.curve t) * derivWithin C.curve (Icc a b) t)
      (Icc a b) := by
    apply ContinuousOn.mul
    · exact hf.comp hs.continuousOn (fun t ht => ⟨t, C.segment_subset i ht, rfl⟩)
    · exact hs.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  apply (hc.intervalIntegrable_of_Icc hab.le).congr_uIoo
  rw [uIoo_of_le hab.le]
  intro t ht
  change f (C.curve t) * derivWithin C.curve (Icc a b) t = f (C.curve t) * deriv C.curve t
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private theorem intervalIntegrable_cuts (C : Contour) {f : ℂ → ℂ}
    (hf : ContinuousOn f C.trace) {k : ℕ} (hk : k < C.segments) :
    IntervalIntegrable (fun t => f (C.curve t) * deriv C.curve t) volume
      (C.cutAt k) (C.cutAt (k + 1)) := by
  let i : Fin C.segments := ⟨k,hk⟩
  simpa [C.cutAt_eq hk.le, C.cutAt_eq (Nat.succ_le_of_lt hk), i] using C.segment_integrable hf i

/-- The contour density is integrable whenever the integrand is continuous along the path. -/
theorem lineIntegrable (C : Contour) {f : ℂ → ℂ} (hf : ContinuousOn f C.trace) :
    IntervalIntegrable (fun t => f (C.curve t) * deriv C.curve t) volume 0 1 := by
  rw [← C.cutAt_zero, ← C.cutAt_last]
  exact IntervalIntegrable.trans_iterate (fun _ hk => C.intervalIntegrable_cuts hf hk)

theorem isCompact_trace (C : Contour) : IsCompact C.trace :=
  isCompact_Icc.image_of_continuousOn C.continuousOn

/-- A contour integral is bounded by a uniform bound on its integrand times
the length of the path, with the same normalisation as the integral. -/
theorem norm_integral_le (C : Contour) {f : ℂ → ℂ} {M : ℝ}
    (h : ∀ z ∈ C.trace, ‖f z‖ ≤ M) :
    ‖C.integral f‖ ≤ ((∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖) * M := by
  have hderiv : IntervalIntegrable (fun t => ‖deriv C.curve t‖) volume 0 1 := by
    simpa only [one_mul] using (C.lineIntegrable (f := fun _ => 1) continuousOn_const).norm
  unfold Contour.integral lineIntegral
  rw [norm_div, ← mul_div_right_comm, mul_comm (∫ t in 0..1, ‖deriv C.curve t‖) M,
    ← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hderiv.const_mul M))
    (norm_nonneg _)
  refine Filter.Eventually.of_forall fun t ht => ?_
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
    (h (C.curve t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩) (norm_nonneg _))

theorem integral_congr (C : Contour) {f g : ℂ → ℂ} (h : EqOn f g C.trace) :
    C.integral f = C.integral g := by
  unfold Contour.integral lineIntegral
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  change f (C.curve t) * deriv C.curve t = g (C.curve t) * deriv C.curve t
  rw [h ⟨t, Ioo_subset_Icc_self ht, rfl⟩]

theorem integral_add (C : Contour) {f g : ℂ → ℂ}
    (hf : ContinuousOn f C.trace) (hg : ContinuousOn g C.trace) :
    C.integral (fun z => f z + g z) = C.integral f + C.integral g := by
  simp only [Contour.integral, lineIntegral, add_mul, ← add_div]
  rw [intervalIntegral.integral_add (C.lineIntegrable hf) (C.lineIntegrable hg)]

theorem integral_sub (C : Contour) {f g : ℂ → ℂ}
    (hf : ContinuousOn f C.trace) (hg : ContinuousOn g C.trace) :
    C.integral (fun z => f z - g z) = C.integral f - C.integral g := by
  simp only [Contour.integral, lineIntegral, sub_mul, ← sub_div]
  rw [intervalIntegral.integral_sub (C.lineIntegrable hf) (C.lineIntegrable hg)]

theorem integral_const_mul (C : Contour) (c : ℂ) (f : ℂ → ℂ) :
    C.integral (fun z => c * f z) = c * C.integral f := by
  simp only [Contour.integral, lineIntegral, mul_assoc, intervalIntegral.integral_const_mul,
    mul_div_assoc]

@[simp] theorem integral_zero (C : Contour) : C.integral (fun _ => 0) = 0 := by
  simp [Contour.integral, lineIntegral]

private theorem segment_integral_eq_sub (C : Contour) {F f : ℂ → ℂ}
    (h : ∀ z ∈ C.trace, HasDerivAt F (f z) z) (hf : ContinuousOn f C.trace)
    (i : Fin C.segments) :
    (∫ t in C.cuts i.castSucc..C.cuts i.succ, f (C.curve t) * deriv C.curve t) =
      F (C.curve (C.cuts i.succ)) - F (C.curve (C.cuts i.castSucc)) := by
  have hF : ContinuousOn F C.trace := fun z hz => (h z hz).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := F ∘ C.curve) (f' := fun t => f (C.curve t) * deriv C.curve t) (C.segment_lt i).le
  · exact hF.comp (C.smooth i).continuousOn
      (fun t ht => ⟨t, C.segment_subset i ht, rfl⟩)
  · intro t ht
    have ht' := C.segment_subset i (Ioo_subset_Icc_self ht)
    have hcurve := (C.smooth i).contDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hd := (hcurve.differentiableAt one_ne_zero).hasDerivAt
    exact ((h (C.curve t) ⟨t, ht', rfl⟩).comp t hd).hasDerivWithinAt
  · exact C.segment_integrable hf i

/-- Fundamental theorem for the closed piecewise (C^1) loops used in the paper. -/
theorem integral_eq_zero_of_hasDerivAt (C : Contour) {F f : ℂ → ℂ}
    (h : ∀ z ∈ C.trace, HasDerivAt F (f z) z) (hf : ContinuousOn f C.trace) :
    C.integral f = 0 := by
  unfold Contour.integral lineIntegral
  suffices heq : ∀ k ≤ C.segments,
      (∫ t in C.cutAt 0..C.cutAt k, f (C.curve t) * deriv C.curve t) =
        F (C.curve (C.cutAt k)) - F (C.curve (C.cutAt 0)) by
    have hclosed : (∫ t in 0..1, f (C.curve t) * deriv C.curve t) = 0 := by
      simpa [C.cutAt_zero, C.cutAt_last, C.closed] using heq C.segments le_rfl
    rw [hclosed, zero_div]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' : k < C.segments := Nat.lt_of_succ_le hk
    let i : Fin C.segments := ⟨k,hk'⟩
    have hstep :
        (∫ t in C.cutAt k..C.cutAt (k + 1), f (C.curve t) * deriv C.curve t) =
          F (C.curve (C.cutAt (k + 1))) - F (C.curve (C.cutAt k)) := by
      simpa [C.cutAt_eq hk'.le, C.cutAt_eq hk, i] using C.segment_integral_eq_sub h hf i
    have hint : IntervalIntegrable (fun t => f (C.curve t) * deriv C.curve t) volume
        (C.cutAt 0) (C.cutAt k) :=
      IntervalIntegrable.trans_iterate (fun j hj => C.intervalIntegrable_cuts hf (hj.trans hk'))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint (C.intervalIntegrable_cuts hf hk'),
      ih hk'.le, hstep]
    abel

theorem integral_eq_zero_of_differentiableOn (C : Contour) {s : Set ℂ} {f : ℂ → ℂ}
    (hs : Convex ℝ s) (ho : IsOpen s) (hC : C.trace ⊆ s) (hf : DifferentiableOn ℂ f s) :
    C.integral f = 0 := by
  obtain ⟨F, hF⟩ := hs.exists_forall_hasDerivWithinAt hf
  exact C.integral_eq_zero_of_hasDerivAt
    (fun z hz => (hF z (hC hz)).hasDerivAt (ho.mem_nhds (hC hz))) (hf.continuousOn.mono hC)

theorem integral_inv_sub (C : Contour) (z : ℂ) :
    C.integral (fun w => (w - z)⁻¹) = winding C.curve z := rfl

theorem integral_inv_sub_of_inside {C : Contour} {z : ℂ} (hz : z ∈ C.inside) :
    C.integral (fun w => (w - z)⁻¹) = 1 := hz.2

end Contour

theorem isOpen_halfPlane (R : ℝ) : IsOpen (halfPlane R) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem convex_halfPlane (R : ℝ) : Convex ℝ (halfPlane R) :=
  convex_halfSpace_gt Complex.reLm.isLinear (-R)

end InhomogeneousModels
