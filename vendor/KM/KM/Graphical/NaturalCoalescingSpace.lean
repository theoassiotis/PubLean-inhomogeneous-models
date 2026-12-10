module
public import KM.Graphical.NaturalNonnegativeFlow
public import KM.Graphical.NaturalDualNonnegativeFlow
public import KM.Graphical.NaturalDualFiniteLaw
public import KM.PathSpace

                                                                            
                                                                         
                                                                       
                                                                            
                                                                               

                                                                         
                                                                        
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.NaturalCoalescingSpace
open InfiniteFlow NaturalNonnegativeFlow

abbrev Field := ℝ≥0 → ℝ → ℤ → ℤ

/-- Actual identity-before-start, time composition, spatial order and
càdlàg coordinate paths, with quantifiers inside one flow-space point. -/
def Properties (F : Field) : Prop :=
  (∀ s : ℝ≥0, ∀ t : ℝ, t ≤ s → ∀ x : ℤ, F s t x=x) ∧
  (∀ s u : ℝ≥0, s ≤ u → ∀ t : ℝ, (u : ℝ) ≤ t → ∀ x : ℤ,
    F s t x=F u t (F s u x)) ∧
  (∀ s : ℝ≥0, ∀ t : ℝ, Monotone (F s t)) ∧
  (∀ s : ℝ≥0, ∀ x : ℤ, IsCadlag (fun t : ℝ => F s t x))

abbrev Space := {F : Field // Properties F}

def regularSet (R : Rates) : Set Sample :=
  (toMeasurable (Graphical.law R) {ω | ¬ NonnegativeGood R ω})ᶜ

theorem measurableSet_regularSet (R : Rates) : MeasurableSet (regularSet R) :=
  (measurableSet_toMeasurable _ _).compl

theorem good_of_mem {R : Rates} {ω : Sample} (hω : ω ∈ regularSet R) :
    NonnegativeGood R ω := by
  by_contra hn
  exact hω (subset_toMeasurable _ _ hn)

theorem ae_regularSet (R : Rates) (hae : ∀ᵐ ω ∂Graphical.law R, NonnegativeGood R ω) :
    ∀ᵐ ω ∂Graphical.law R, ω ∈ regularSet R := by
  rw [ae_iff] at hae ⊢
  have he : {ω | ω ∉ regularSet R}=
      toMeasurable (Graphical.law R) {ω | ¬ NonnegativeGood R ω} := by
    ext ω
    simp only [regularSet,mem_compl_iff,not_not,mem_ofPred_eq]
  rw [he,measure_toMeasurable]
  exact hae

/-- Explicit shared source flow, with identity flow on a measurable null
exceptional set under the natural hypotheses. -/
def field (R : Rates) (ω : Sample) : Field :=
  fun s t x => if ω ∈ regularSet R then flow R s t x ω else x

theorem field_measurable (R : Rates) : Measurable (field R) := by
  apply Measurable.of_eval
  intro s
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro x
  exact Measurable.ite (measurableSet_regularSet R) (flow_measurable R s t x) measurable_const

theorem field_properties (R : Rates) (ω : Sample) : Properties (field R ω) := by
  by_cases hω : ω ∈ regularSet R
  · have hg := good_of_mem hω
    have he : field R ω=(fun (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow R s t x ω) := by
      funext s t x
      exact ite_eq_left hω
    rw [he]
    refine ⟨?_,?_,?_,?_⟩
    · intro s t ht x
      exact NaturalGraphicalStabilization.flow_before R s t ht x ω
    · intro s u hsu t hut x
      exact NaturalNonnegativeFlow.flow_comp hg s.2 hsu hut x
    · intro s t
      exact NaturalNonnegativeFlow.flow_monotone hg s s.2 t
    · intro s x
      exact NaturalNonnegativeFlow.flow_isCadlag hg s s.2 x
  · have he : field R ω=(fun (_s : ℝ≥0) (_t : ℝ) (x : ℤ) => x) := by
      funext s t x
      exact ite_eq_right hω
    rw [he]
    exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ => monotone_id,
      fun _ _ => IsCadlag.const⟩

def flowMap (R : Rates) (ω : Sample) : Space := ⟨field R ω,field_properties R ω⟩

theorem flowMap_measurable (R : Rates) : Measurable (flowMap R) :=
  (field_measurable R).subtype_mk

def flowLaw (R : Rates) : Measure Space := (Graphical.law R).map (flowMap R)

instance flowLaw_probability (R : Rates) : IsProbabilityMeasure (flowLaw R) := by
  unfold flowLaw
  infer_instance

/-- This equality is simultaneous in the uncountable field coordinates;
no uncountable intersection of separate probability-one events is used. -/
theorem ae_field_eq (R : Rates) (hae : ∀ᵐ ω ∂Graphical.law R, NonnegativeGood R ω) :
    field R =ᵐ[Graphical.law R] (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow R s t x ω) := by
  filter_upwards [ae_regularSet R hae] with ω hω
  funext s t x
  exact ite_eq_left hω

theorem flowLaw_forget (R : Rates) (hae : ∀ᵐ ω ∂Graphical.law R, NonnegativeGood R ω) :
    (flowLaw R).map Subtype.val=
      (Graphical.law R).map (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow R s t x ω) := by
  rw [flowLaw,Measure.map_map measurable_subtype_coe (flowMap_measurable R)]
  exact Measure.map_congr (ae_field_eq R hae)

/-- All actual original flow coordinates are retained by one probability
law on the genuine coalescing càdlàg flow space. -/
theorem original_flowLaw_forget (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) :
    (flowLaw R).map Subtype.val=
      (Graphical.law R).map (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow R s t x ω) :=
  flowLaw_forget R (ae_nonnegativeGood R hR hL hN)

/-- The same genuine flow-space construction retains every coordinate of
the actual source killed dual, with no reflecting replacement. -/
theorem dual_flowLaw_forget (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) :
    (flowLaw (dualRates R)).map Subtype.val=
      (Graphical.law (dualRates R)).map
        (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow (dualRates R) s t x ω) :=
  flowLaw_forget (dualRates R) (NaturalDualNonnegativeFlow.ae_nonnegativeGood R hR hL hN)

theorem field_original_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (ω : Sample) (s : ℝ≥0) (t : ℝ) (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ field R ω s t x := by
  by_cases hω : ω ∈ regularSet R
  · change 0 ≤ if ω ∈ regularSet R then flow R s t x ω else x
    rw [ite_eq_left hω]
    exact NaturalNonnegativeFlow.flow_nonneg (good_of_mem hω) hR hL s s.2 t x hx
  · simpa only [field,ite_eq_right hω] using hx

theorem field_dual_cemetery (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (s : ℝ≥0) (t : ℝ) : field (dualRates R) ω s t (-1)=(-1 : ℤ) := by
  by_cases hω : ω ∈ regularSet (dualRates R)
  · change (if ω ∈ regularSet (dualRates R) then flow (dualRates R) s t (-1) ω else -1) = -1
    rw [ite_eq_left hω]
    exact NaturalNonnegativeFlow.flow_negative_fixed (dualRates R) hL ω s t (-1) (by norm_num)
  · exact ite_eq_right hω

/-- Permanent coalescence is a property of every point of the actual
flow space, not a collection of independently chosen path modifications. -/
theorem permanent_coalescence (F : Space) (s u : ℝ≥0) (hsu : s ≤ u)
    (t : ℝ) (hut : (u : ℝ) ≤ t) (x y : ℤ) (hmeet : F.val s u x=F.val s u y) :
    F.val s t x=F.val s t y := by
  rw [F.property.2.1 s u hsu t hut x,F.property.2.1 s u hsu t hut y,hmeet]

def coordinate (s : ℝ≥0) (x : ℤ) (F : Space) : PathSpace.Space ℤ :=
  ⟨fun t => F.val s t x,F.property.2.2.2 s x⟩

theorem coordinate_measurable (s : ℝ≥0) (x : ℤ) : Measurable (coordinate s x) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply x).comp
    ((measurable_pi_apply t).comp ((measurable_pi_apply s).comp measurable_subtype_coe))

def coordinateLaw (R : Rates) (s : ℝ≥0) (x : ℤ) : Measure (PathSpace.Space ℤ) :=
  (flowLaw R).map (coordinate s x)

instance coordinateLaw_probability (R : Rates) (s : ℝ≥0) (x : ℤ) :
    IsProbabilityMeasure (coordinateLaw R s x) := by
  unfold coordinateLaw
  infer_instance

/-- Each actual coordinate is a genuine càdlàg-valued random variable,
whose evaluation-law projection is the original shared graphical path law. -/
theorem coordinateLaw_forget (R : Rates)
    (hae : ∀ᵐ ω ∂Graphical.law R, NonnegativeGood R ω) (s : ℝ≥0) (x : ℤ) :
    (coordinateLaw R s x).map Subtype.val=InfiniteFlow.pathLaw R s x := by
  have hm : Measurable (fun F : Field => fun t : ℝ => F s t x) :=
    Measurable.of_eval fun t => (measurable_pi_apply x).comp
      ((measurable_pi_apply t).comp (measurable_pi_apply s))
  calc
    _ = ((flowLaw R).map Subtype.val).map (fun F : Field => fun t : ℝ => F s t x) := by
      rw [coordinateLaw,Measure.map_map measurable_subtype_coe (coordinate_measurable s x),
        Measure.map_map hm measurable_subtype_coe]
      rfl
    _ = ((Graphical.law R).map (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow R s t x ω)).map
        (fun F : Field => fun t : ℝ => F s t x) := by rw [flowLaw_forget R hae]
    _ = _ := by
      rw [Measure.map_map hm (Measurable.of_eval fun a => Measurable.of_eval fun b =>
        Measurable.of_eval fun z => flow_measurable R a b z)]
      rfl

def relativeProjection (s : ℝ≥0) (n : ℕ) (F : Space) (t : ℝ≥0) : ℤ := F.val s ((s : ℝ)+t) n

theorem relativeProjection_measurable (s : ℝ≥0) (n : ℕ) : Measurable (relativeProjection s n) :=
  Measurable.of_eval fun t => (measurable_pi_apply (n : ℤ)).comp
    ((measurable_pi_apply ((s : ℝ)+t)).comp ((measurable_pi_apply s).comp measurable_subtype_coe))

def relativeLaw (R : Rates) (s : ℝ≥0) (n : ℕ) : Measure (ℝ≥0 → ℤ) :=
  (flowLaw R).map (relativeProjection s n)

instance relativeLaw_probability (R : Rates) (s : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (relativeLaw R s n) := by unfold relativeLaw; infer_instance

theorem relativeLaw_eq (R : Rates)
    (hae : ∀ᵐ ω ∂Graphical.law R, NonnegativeGood R ω) (s : ℝ≥0) (n : ℕ) :
    relativeLaw R s n=NaturalGraphicalFDD.pathLaw R n := by
  rw [relativeLaw,flowLaw,Measure.map_map (relativeProjection_measurable s n) (flowMap_measurable R)]
  have he : (relativeProjection s n ∘ flowMap R) =ᵐ[Graphical.law R]
      NaturalFlowStationarity.relativePathMap R s n := by
    filter_upwards [ae_regularSet R hae] with ω hω
    funext t
    exact ite_eq_left hω
  exact (Measure.map_congr he).trans (NaturalFlowStationarity.relativePathLaw_eq R s n)

/-- Source original finite-dimensional laws are carried by this actual
joint coalescing càdlàg flow law, for every fixed nonnegative start. -/
theorem original_relative_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s : ℝ≥0) {k : ℕ}
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin (k+1) → ℕ) (n : ℕ) :
    relativeLaw R s n {f | ∀ i, f (times i)=(a i : ℤ)}=
      ENNReal.ofReal (NaturalGraphicalFDD.fddWeight R times a n) := by
  rw [relativeLaw_eq R (ae_nonnegativeGood R hR hL hN)]
  exact NaturalGraphicalFDD.pathLaw_fdd R hR hL hN times ht a n

/-- The direct source killed dual has an actual coalescing càdlàg flow
law as well; its live endpoint is the literal minimal dual kernel. -/
theorem dual_relative_live_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s t : ℝ≥0) (n m : ℕ) :
    relativeLaw (dualRates R) s n {f | f t=(m : ℤ)}=
      KM.transitionMass R true t ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨m,Or.inr (Nat.cast_nonneg m)⟩ := by
  calc
    _ = NaturalGraphicalFDD.pathLaw (dualRates R) n {f | f t=(m : ℤ)} :=
      congrArg (fun μ : Measure (ℝ≥0 → ℤ) => μ {f | f t=(m : ℤ)})
        (relativeLaw_eq (dualRates R) (NaturalDualNonnegativeFlow.ae_nonnegativeGood R hR hL hN) s n)
    _ = Graphical.law (dualRates R) {ω | flow (dualRates R) 0 t n ω=(m : ℤ)} :=
      Measure.map_apply (NaturalGraphicalFDD.pathMap_measurable (dualRates R) n)
        (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)
    _ = _ := NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hR hL hN t t.2 n m

end KM.Graphical.NaturalCoalescingSpace
