module

public import KM.Graphical.BlockFlowProbabilitySemigroup

/-! Time-homogeneous, positive real versions of the two joint probability
kernels in displays (15) and (18). The real Chapman–Kolmogorov sums are
convergent because the nonnegative weighted masses have finite entries. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow NaturalProperFlow BlockKernels

/-- Actual interval law of a joint event defined using a decoder on the
same forward field. Translation of the source clocks preserves its law. -/
theorem event_stationary {p q : ℕ} (A : Rates) (B : BackwardMap) (decode : Decoder)
    (hBm : ∀ s t z, Measurable (B s t z)) (s t : ℝ) (hs : 0 ≤ s)
    (hdecoder : ∀ᵐ ω ∂law A, ∀ y, decode (fun x => flow A s t x ω) y = B s t y ω)
    (hdecoder0 : ∀ᵐ ω ∂law A, ∀ y, decode (fun x => flow A 0 (t-s) x ω) y = B 0 (t-s) y ω)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) :
    law A (event A B s t x x' y y') = law A (event A B 0 (t-s) x x' y y') := by
  have h0 : ∀ᵐ ω ∂law A, ∀ y,
      decode (fun x => flow A 0 (t-s) x (FlowShift.futureSample s ω)) y =
        B 0 (t-s) y (FlowShift.futureSample s ω) := by
    apply ae_of_ae_map (p := fun ν : Sample => ∀ y,
      decode (fun x => flow A 0 (t-s) x ν) y = B 0 (t-s) y ν)
      (FlowShift.futureSample_measurable s).aemeasurable
    rw [FlowShift.map_futureSample A hs]
    exact hdecoder0
  have he : event A B s t x x' y y' =ᵐ[law A]
      (FlowShift.futureSample s) ⁻¹' event A B 0 (t-s) x x' y y' := by
    filter_upwards [NaturalFlowStationarity.ae_flow_translation A,hdecoder,h0] with ω ht hd hd0
    have hr (z : ℤ) : flow A 0 (t-s) z (FlowShift.futureSample s ω) = flow A s t z ω := by
      simpa only [add_zero,add_sub_cancel] using ht s 0 (t-s) hs le_rfl z
    have hb (z : ℤ) : B 0 (t-s) z (FlowShift.futureSample s ω) = B s t z ω :=
      (hd0 z).symm.trans ((congrArg (fun F => decode F z) (funext hr)).trans (hd z))
    simp only [event,mem_ofPred_eq,mem_preimage,hr,hb]
  rw [measure_congr he, ← Measure.map_apply (FlowShift.futureSample_measurable s)
    (event_measurable _ _ _ _ (hBm _ _) _ _ _ _), FlowShift.map_futureSample A hs]

/-- The actual joint probability in (15) depends only on interval length. -/
theorem upEvent_stationary (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : UpState R n) :
    law R (upEvent R s t a b) = law R (upEvent R 0 (t-s) a b) := by
  apply event_stationary R (DualInfiniteFlow.dualFlow R) NaturalDualBackwardFDD.thresholdCut
    (DualInfiniteFlow.dualFlow_measurable R) s t hs
  · filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t hs hst
  · filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg 0 (t-s) le_rfl (sub_nonneg.mpr hst)

/-- The actual joint probability in (18) depends only on interval length. -/
theorem sameEvent_stationary (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : SameState R n) :
    law (dualRates R) (sameEvent R s t a b) = law (dualRates R) (sameEvent R 0 (t-s) a b) := by
  let decode : Decoder := fun F y => NaturalDualBackwardFDD.thresholdCut F (y-1)+1
  apply event_stationary (dualRates R) (DualInfimumInverse.backward R) decode
    (DualInfimumInverse.backward_measurable R) s t hs
  · filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    intro y
    exact congrArg (·+1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t hs hst (y-1))
  · filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    intro y
    exact congrArg (·+1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg 0 (t-s) le_rfl
      (sub_nonneg.mpr hst) (y-1))

theorem upJointMass_stationary (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : UpState R n) :
    upJointMass R s t a b = upJointMass R 0 (t-s) a b := by
  rw [upJointMass, upJointMass, upEvent_stationary R hA s t hs hst]

theorem sameJointMass_stationary (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : SameState R n) :
    sameJointMass R s t a b = sameJointMass R 0 (t-s) a b := by
  rw [sameJointMass, sameJointMass, sameEvent_stationary R hA s t hs hst]

theorem upJointMass_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : UpState R n) : upJointMass R 0 (s+t : ℝ≥0) a b =
      ∑' c, upJointMass R 0 s a c * upJointMass R 0 t c b := by
  rw [← NNReal.coe_zero, upJointMass_comp R hA 0 s (s+t) bot_le (le_self_add)]
  apply tsum_congr
  intro c
  rw [upJointMass_stationary R hA s (s+t : ℝ≥0) s.2 (by exact_mod_cast le_self_add (a := s) (b := t)),
    NNReal.coe_add, add_sub_cancel_left, NNReal.coe_zero]

theorem sameJointMass_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : SameState R n) : sameJointMass R 0 (s+t : ℝ≥0) a b =
      ∑' c, sameJointMass R 0 s a c * sameJointMass R 0 t c b := by
  rw [← NNReal.coe_zero, sameJointMass_comp R hA 0 s (s+t) bot_le (le_self_add)]
  apply tsum_congr
  intro c
  rw [sameJointMass_stationary R hA s (s+t : ℝ≥0) s.2 (by exact_mod_cast le_self_add (a := s) (b := t)),
    NNReal.coe_add, add_sub_cancel_left, NNReal.coe_zero]

private theorem real_mass_hasSum {ι : Type*} (K₁ K₂ K₃ : ι → ι → ℝ)
    (h₁ : ∀ a b, 0 ≤ K₁ a b) (h₂ : ∀ a b, 0 ≤ K₂ a b) (h₃ : ∀ a b, 0 ≤ K₃ a b)
    (a b : ι) (h : ENNReal.ofReal (K₃ a b) =
      ∑' c, ENNReal.ofReal (K₁ a c) * ENNReal.ofReal (K₂ c b)) :
    HasSum (fun c => K₁ a c * K₂ c b) (K₃ a b) := by
  have hfin : (∑' c, ENNReal.ofReal (K₁ a c) * ENNReal.ofReal (K₂ c b)) ≠ ∞ := by
    rw [← h]
    exact ENNReal.ofReal_ne_top
  have hs := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← h, ENNReal.toReal_ofReal (h₃ a b)] at hs
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h₁ _ _), ENNReal.toReal_ofReal (h₂ _ _)] using hs

/-- The actual real-valued upward kernel has convergent pointwise
Chapman–Kolmogorov sums at all nonnegative durations. -/
theorem upJointKernel_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : UpState R n) : HasSum
      (fun c => upJointKernel R 0 s a c * upJointKernel R 0 t c b)
      (upJointKernel R 0 (s+t : ℝ≥0) a b) := by
  apply real_mass_hasSum _ _ _ (upJointKernel_nonnegative R hA.1 0 s)
    (upJointKernel_nonnegative R hA.1 0 t) (upJointKernel_nonnegative R hA.1 0 (s+t : ℝ≥0)) a b
  simpa only [upJointMass_ofReal R hA.1] using upJointMass_add R hA s t a b

/-- The actual real-valued same-level kernel has convergent pointwise
Chapman–Kolmogorov sums at all nonnegative durations. -/
theorem sameJointKernel_add (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a b : SameState R n) : HasSum
      (fun c => sameJointKernel R 0 s a c * sameJointKernel R 0 t c b)
      (sameJointKernel R 0 (s+t : ℝ≥0) a b) := by
  apply real_mass_hasSum _ _ _ (sameJointKernel_nonnegative R hA.1 0 s)
    (sameJointKernel_nonnegative R hA.1 0 t) (sameJointKernel_nonnegative R hA.1 0 (s+t : ℝ≥0)) a b
  simpa only [sameJointMass_ofReal R hA.1] using sameJointMass_add R hA s t a b

theorem upEvent_same_time (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s : ℝ) (hs : 0 ≤ s) (a b : UpState R n) :
    law R (upEvent R s s a b) = if a = b then 1 else 0 := by
  have he : upEvent R s s a b =ᵐ[law R] {ω : Sample | a = b} := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    apply propext
    rw [upEvent_iff hg s s hs le_rfl a b]
    simp only [flow_same_time]
    constructor
    · rintro ⟨hx,hy⟩
      exact upState_ext_int hx (fun i => by have h := hy i; omega)
    · rintro rfl
      exact ⟨fun _ => rfl, fun i => ⟨le_rfl,by omega⟩⟩
  rw [measure_congr he]
  by_cases h : a = b <;> simp [h]

theorem sameEvent_same_time (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s : ℝ) (hs : 0 ≤ s) (a b : SameState R n) :
    law (dualRates R) (sameEvent R s s a b) = if a = b then 1 else 0 := by
  have he : sameEvent R s s a b =ᵐ[law (dualRates R)] {ω : Sample | a = b} := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    apply propext
    rw [sameEvent_iff hg s s hs le_rfl a b]
    simp only [flow_same_time]
    constructor
    · rintro ⟨hx,hy⟩
      exact sameState_ext_int hx (fun i => by have h := hy i; omega)
    · rintro rfl
      exact ⟨fun _ => rfl, fun i => ⟨le_rfl,by omega⟩⟩
  rw [measure_congr he]
  by_cases h : a = b <;> simp [h]

theorem upJointKernel_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a b : UpState R n) :
    upJointKernel R 0 0 a b = if a = b then 1 else 0 := by
  rw [upJointKernel, upEvent_same_time R hA 0 le_rfl]
  by_cases h : a = b
  · subst b
    simp [(upWeight_pos R hA.1 a).ne']
  · simp [h]

theorem sameJointKernel_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a b : SameState R n) :
    sameJointKernel R 0 0 a b = if a = b then 1 else 0 := by
  rw [sameJointKernel, sameEvent_same_time R hA 0 le_rfl]
  by_cases h : a = b
  · subst b
    simp [(sameWeight_pos R hA.1 a).ne']
  · simp [h]

#print axioms upJointKernel_add
#print axioms sameJointKernel_add
#print axioms upJointKernel_zero
#print axioms sameJointKernel_zero
end KM.Graphical.BlockFlowProbability
