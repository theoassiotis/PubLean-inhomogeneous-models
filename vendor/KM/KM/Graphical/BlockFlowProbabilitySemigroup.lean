module

public import KM.Graphical.BlockFlowProbability

/-! Composition of both joint flow probabilities and of their literal
rate-weighted kernels. The intermediate state is determined by the two
independent interval fields on the actual shared clock sample. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow NaturalProperFlow BlockKernels FullPastFlowFactorization

abbrev Decoder := (ℤ → ℤ) → ℤ → ℤ

private def mapTest {p q : ℕ} (decode : Decoder)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) : Set (ℤ → ℤ) :=
  {F | (∀ i, F (x i) = x' i) ∧ ∀ j, decode F (y' j) = y j}

private theorem mapTest_measurable {p q : ℕ} (decode : Decoder)
    (hd : ∀ z, Measurable (fun F => decode F z))
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) : MeasurableSet (mapTest decode x x' y y') := by
  unfold mapTest
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_eq_fun (hd _) measurable_const)

/-- Genuine disjoint-interval clock independence, with the backward map
read by a measurable decoder of the entire forward interval map. -/
theorem event_independent {p q : ℕ} (A : Rates) (B : BackwardMap) (decode : Decoder)
    (hd : ∀ z, Measurable (fun F => decode F z)) (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t)
    (hdecode : ∀ᵐ ω ∂law A,
      (∀ z, decode (fun x => flow A s u x ω) z = B s u z ω) ∧
      (∀ z, decode (fun x => flow A u t x ω) z = B u t z ω))
    (x z x' : Fin p → ℤ) (y w y' : Fin q → ℤ) :
    law A (event A B s u x z y w ∩ event A B u t z x' w y') =
      law A (event A B s u x z y w) * law A (event A B u t z x' w y') := by
  let f : FullPastSpace u → (ℤ → ℤ) := fun F => F ⟨s,hsu⟩ ⟨u,le_rfl⟩
  have hf : Measurable f := (measurable_pi_apply _).comp (measurable_pi_apply _)
  let g : (ℝ≥0 → ℝ≥0 → ℤ → ℤ) → (ℤ → ℤ) := fun F => F 0 (t-u)
  have hg : Measurable g := (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hi := (NaturalClockFactorization.fullPastFlow_indep_futureFlow A u).comp hf hg
  let P := mapTest decode x z y w
  let Q := mapTest decode z x' w y'
  have hP : event A B s u x z y w =ᵐ[law A] (f ∘ fullPastFlowMap A u) ⁻¹' P := by
    filter_upwards [hdecode] with ω hω
    have hread : f (fullPastFlowMap A u ω) = fun x => flow A s u x ω := rfl
    change (ω ∈ event A B s u x z y w) = (f (fullPastFlowMap A u ω) ∈ P)
    rw [hread]
    simp only [event, P, mapTest, mem_ofPred_eq, hω.1]
  have hQ : event A B u t z x' w y' =ᵐ[law A] (g ∘ FlowShift.shiftedPositiveFlowMap A u) ⁻¹' Q := by
    have he : (u : ℝ) + ((t-u : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_sub hut]; ring
    filter_upwards [hdecode] with ω hω
    have hread : g (FlowShift.shiftedPositiveFlowMap A u ω) = fun x => flow A u t x ω := by
      funext x
      change flow A ((u : ℝ)+0) ((u : ℝ)+((t-u : ℝ≥0) : ℝ)) x ω = _
      rw [add_zero, he]
    change (ω ∈ event A B u t z x' w y') = (g (FlowShift.shiftedPositiveFlowMap A u ω) ∈ Q)
    rw [hread]
    simp only [event, Q, mapTest, mem_ofPred_eq, hω.2]
  have h := hi.measure_inter_preimage_eq_mul P Q
    (mapTest_measurable decode hd x z y w) (mapTest_measurable decode hd z x' w y')
  rw [measure_congr (hP.inter hQ), measure_congr hP, measure_congr hQ, h]

/-- Abstract countable decomposition of the actual joint event. The typed
support of the intermediate row and the two composition identities are
provided separately by the pathwise lemmas. -/
theorem event_comp {p q : ℕ} {ι : Type*} [Countable ι]
    (A : Rates) (B : BackwardMap) (decode : Decoder) (hd : ∀ z, Measurable (fun F => decode F z))
    (hBm : ∀ s t y, Measurable (B s t y)) (X : ι → Fin p → ℤ) (Y : ι → Fin q → ℤ)
    (hinj : Function.Injective (fun a => (X a, Y a)))
    (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) (a b : ι)
    (hdecode : ∀ᵐ ω ∂law A,
      (∀ z, decode (fun x => flow A s u x ω) z = B s u z ω) ∧
      (∀ z, decode (fun x => flow A u t x ω) z = B u t z ω))
    (hcomp : ∀ᵐ ω ∂law A, (∀ x, flow A s t x ω = flow A u t (flow A s u x ω) ω) ∧
      (∀ y, B s t y ω = B s u (B u t y ω) ω))
    (hsupport : ∀ᵐ ω ∂law A, ω ∈ event A B s t (X a) (X b) (Y a) (Y b) →
      ∃ c, ω ∈ event A B s u (X a) (X c) (Y a) (Y c) ∧
        ω ∈ event A B u t (X c) (X b) (Y c) (Y b)) :
    law A (event A B s t (X a) (X b) (Y a) (Y b)) =
      ∑' c, law A (event A B s u (X a) (X c) (Y a) (Y c)) *
        law A (event A B u t (X c) (X b) (Y c) (Y b)) := by
  let C := fun c => event A B s u (X a) (X c) (Y a) (Y c) ∩
    event A B u t (X c) (X b) (Y c) (Y b)
  have hm (c : ι) : MeasurableSet (C c) :=
    (event_measurable A B s u (hBm s u) _ _ _ _).inter
      (event_measurable A B u t (hBm u t) _ _ _ _)
  have hdj : Pairwise (fun c d => Disjoint (C c) (C d)) := by
    intro c d hcd
    apply Set.disjoint_left.mpr
    intro ω hc h'd
    apply hcd (hinj (Prod.ext ?_ ?_))
    · funext i
      exact (hc.1.1 i).symm.trans (h'd.1.1 i)
    · funext j
      exact (hc.2.2 j).symm.trans (h'd.2.2 j)
  have he : event A B s t (X a) (X b) (Y a) (Y b) =ᵐ[law A] ⋃ c, C c := by
    filter_upwards [hcomp,hsupport] with ω hω hsup
    apply propext
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hsup h
      exact mem_iUnion.mpr ⟨c,hc⟩
    · intro h
      obtain ⟨c,hc⟩ := mem_iUnion.mp h
      refine ⟨fun i => ?_,fun j => ?_⟩
      · rw [hω.1, hc.1.1 i]
        exact hc.2.1 i
      · rw [hω.2, hc.2.2 j]
        exact hc.1.2 j
  rw [measure_congr he, measure_iUnion hdj hm]
  exact tsum_congr (fun c => event_independent A B decode hd s u t hsu hut hdecode
    (X a) (X c) (X b) (Y a) (Y c) (Y b))

/-- Unweighted Chapman–Kolmogorov with every intermediate state in the
exact upward interlacing chamber, for (15). -/
theorem upEvent_comp (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) (a b : UpState R n) :
    law R (upEvent R s t a b) =
      ∑' c, law R (upEvent R s u a c) * law R (upEvent R u t c b) := by
  let hgood := ae_admissible_properGood R hA
  have hinj : Function.Injective (fun c : UpState R n => (rowInt c.x, rowInt c.y)) := by
    intro c d hcd
    exact upState_ext_int (congrFun (congrArg Prod.fst hcd)) (congrFun (congrArg Prod.snd hcd))
  apply event_comp R (DualInfiniteFlow.dualFlow R) NaturalDualBackwardFDD.thresholdCut
    NaturalDualBackwardFDD.thresholdCut_measurable (DualInfiniteFlow.dualFlow_measurable R)
    (fun c : UpState R n => rowInt c.x) (fun c => rowInt c.y) hinj s u t hsu hut a b
  · filter_upwards [hgood] with ω hg
    exact ⟨NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s u s.2 hsu,
      NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg u t u.2 hut⟩
  · filter_upwards [hgood] with ω hg
    exact ⟨NaturalNonnegativeFlow.flow_comp hg.1 s.2 hsu hut, NaturalInverseCut.dualFlow_comp hg s.2 hsu hut⟩
  · filter_upwards [hgood] with ω hg
    exact up_intermediate hA.1 hg s.2 hsu hut

/-- Unweighted Chapman–Kolmogorov with every intermediate state in the
exact same-level interlacing chamber, for (18). -/
theorem sameEvent_comp (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) (a b : SameState R n) :
    law (dualRates R) (sameEvent R s t a b) =
      ∑' c, law (dualRates R) (sameEvent R s u a c) * law (dualRates R) (sameEvent R u t c b) := by
  let hgood := DualInfimumProper.ae_dual_properGood R hA
  let decode : Decoder := fun F y => NaturalDualBackwardFDD.thresholdCut F (y-1)+1
  have hm (y : ℤ) : Measurable (fun F => decode F y) :=
    (NaturalDualBackwardFDD.thresholdCut_measurable (y-1)).add_const 1
  have hinj : Function.Injective (fun c : SameState R n => (rowInt c.x, rowInt c.y)) := by
    intro c d hcd
    exact sameState_ext_int (congrFun (congrArg Prod.fst hcd)) (congrFun (congrArg Prod.snd hcd))
  apply event_comp (dualRates R) (DualInfimumInverse.backward R) decode hm
    (DualInfimumInverse.backward_measurable R)
    (fun c : SameState R n => rowInt c.x) (fun c => rowInt c.y) hinj s u t hsu hut a b
  · filter_upwards [hgood] with ω hg
    constructor <;> intro y
    · exact congrArg (·+1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s u s.2 hsu (y-1))
    · exact congrArg (·+1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg u t u.2 hut (y-1))
  · filter_upwards [hgood] with ω hg
    exact ⟨NaturalNonnegativeFlow.flow_comp hg.1 s.2 hsu hut, DualInfimumInverse.backward_comp hg s.2 hsu hut⟩
  · filter_upwards [hgood] with ω hg
    exact same_intermediate hg s.2 hsu hut

/-- The original paper's symmetrizing weight on the upward kernel's y row. -/
def upWeight (R : Rates) {n : ℕ} (a : UpState R n) : ℝ := ∏ j, dualWeight R (rowInt a.y j)

/-- The original paper's symmetrizing weight on the same-level kernel's y row. -/
def sameWeight (R : Rates) {n : ℕ} (a : SameState R n) : ℝ := ∏ j, weight R (rowInt a.y j)

theorem upWeight_pos (R : Rates) (hR : PositiveRates R) {n : ℕ} (a : UpState R n) : 0 < upWeight R a :=
  Finset.prod_pos fun j _ => hR.dualWeight_pos (a.y.val j).property

theorem sameWeight_pos (R : Rates) (hR : PositiveRates R) {n : ℕ} (a : SameState R n) : 0 < sameWeight R a :=
  Finset.prod_pos fun j _ => hR.weight_pos (a.y.val j).property

/-- Display (15) as a nonnegative kernel on arbitrary nonnegative physical
intervals. The initial y-weight is the denominator. -/
def upJointMass (R : Rates) {n : ℕ} (s t : ℝ) (a b : UpState R n) : ℝ≥0∞ :=
  ENNReal.ofReal (upWeight R b / upWeight R a) * law R (upEvent R s t a b)

/-- Display (18) as a nonnegative kernel with the original y-weights. -/
def sameJointMass (R : Rates) {n : ℕ} (s t : ℝ) (a b : SameState R n) : ℝ≥0∞ :=
  ENNReal.ofReal (sameWeight R b / sameWeight R a) * law (dualRates R) (sameEvent R s t a b)

/-- The real-valued kernel on the right-hand side of display (15). -/
def upJointKernel (R : Rates) {n : ℕ} (s t : ℝ) (a b : UpState R n) : ℝ :=
  upWeight R b / upWeight R a * (law R (upEvent R s t a b)).toReal

/-- The real-valued kernel on the right-hand side of display (18). -/
def sameJointKernel (R : Rates) {n : ℕ} (s t : ℝ) (a b : SameState R n) : ℝ :=
  sameWeight R b / sameWeight R a * (law (dualRates R) (sameEvent R s t a b)).toReal

theorem upJointKernel_nonnegative (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (s t : ℝ) (a b : UpState R n) : 0 ≤ upJointKernel R s t a b :=
  mul_nonneg (div_nonneg (upWeight_pos R hR b).le (upWeight_pos R hR a).le) ENNReal.toReal_nonneg

theorem sameJointKernel_nonnegative (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (s t : ℝ) (a b : SameState R n) : 0 ≤ sameJointKernel R s t a b :=
  mul_nonneg (div_nonneg (sameWeight_pos R hR b).le (sameWeight_pos R hR a).le) ENNReal.toReal_nonneg

theorem upJointMass_ofReal (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (s t : ℝ) (a b : UpState R n) : ENNReal.ofReal (upJointKernel R s t a b) = upJointMass R s t a b := by
  rw [upJointKernel, upJointMass, ENNReal.ofReal_mul
    (div_nonneg (upWeight_pos R hR b).le (upWeight_pos R hR a).le),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem sameJointMass_ofReal (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (s t : ℝ) (a b : SameState R n) : ENNReal.ofReal (sameJointKernel R s t a b) = sameJointMass R s t a b := by
  rw [sameJointKernel, sameJointMass, ENNReal.ofReal_mul
    (div_nonneg (sameWeight_pos R hR b).le (sameWeight_pos R hR a).le),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem weighted_comp {ι : Type*} (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (m₁ m₂ m₃ : ι → ι → ℝ≥0∞) (a b : ι)
    (h : m₃ a b = ∑' c, m₁ a c * m₂ c b) :
    ENNReal.ofReal (w b / w a) * m₃ a b =
      ∑' c, (ENNReal.ofReal (w c / w a) * m₁ a c) *
        (ENNReal.ofReal (w b / w c) * m₂ c b) := by
  rw [h, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  have he : ENNReal.ofReal (w c / w a) * ENNReal.ofReal (w b / w c) = ENNReal.ofReal (w b / w a) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hw c).le (hw a).le)]
    congr 1
    field_simp [(hw c).ne', (hw a).ne']
  rw [← he]
  ac_rfl

/-- The exact (15) weight ratios telescope through every intermediate y-row. -/
theorem upJointMass_comp (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) (a b : UpState R n) :
    upJointMass R s t a b = ∑' c, upJointMass R s u a c * upJointMass R u t c b :=
  weighted_comp (upWeight R) (upWeight_pos R hA.1)
    (fun a b => law R (upEvent R s u a b)) (fun a b => law R (upEvent R u t a b))
    (fun a b => law R (upEvent R s t a b)) a b (upEvent_comp R hA s u t hsu hut a b)

/-- The exact (18) weight ratios telescope through every intermediate y-row. -/
theorem sameJointMass_comp (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s u t : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) (a b : SameState R n) :
    sameJointMass R s t a b = ∑' c, sameJointMass R s u a c * sameJointMass R u t c b :=
  weighted_comp (sameWeight R) (sameWeight_pos R hA.1)
    (fun a b => law (dualRates R) (sameEvent R s u a b)) (fun a b => law (dualRates R) (sameEvent R u t a b))
    (fun a b => law (dualRates R) (sameEvent R s t a b)) a b (sameEvent_comp R hA s u t hsu hut a b)

#print axioms event_independent
#print axioms upEvent_comp
#print axioms sameEvent_comp
#print axioms upJointMass_comp
#print axioms sameJointMass_comp
end KM.Graphical.BlockFlowProbability
