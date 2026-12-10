module

public import KM.Graphical.AdmissibleCoalescingLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

                                                                             
                                                                            
                                                                        
                                                                         
                                                                           
                                                                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.AdmissibleIndependentPaths
open InfiniteFlow

abbrev Sample (N : ℕ) := Fin N → Graphical.Sample

/-- Separate complete shared-clock fields for each coordinate. -/
def clockLaw (R : Rates) (dual : Bool) (N : ℕ) : Measure (Sample N) :=
  Measure.pi (fun _ : Fin N => Graphical.law (activeRates R dual))

instance clockLaw_probability (R : Rates) (dual : Bool) (N : ℕ) :
    IsProbabilityMeasure (clockLaw R dual N) := by unfold clockLaw; infer_instance

/-- Literal active source flow on signed initial labels. -/
def process (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ)
    (t : ℝ) (ω : Sample N) (i : Fin N) : ℤ :=
  flow (activeRates R dual) 0 t (x i) (ω i)

theorem process_measurable (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) (t : ℝ) :
    Measurable (process R dual x t) :=
  Measurable.of_eval fun i => (flow_measurable (activeRates R dual) 0 t (x i)).comp (measurable_pi_apply i)

@[simp] theorem process_zero (R : Rates) (dual : Bool) {N : ℕ}
    (x : Fin N → ℤ) (ω : Sample N) (i : Fin N) : process R dual x 0 ω i = x i :=
  flow_same_time (activeRates R dual) 0 (x i) (ω i)

/-- Actual entire real-time coordinate path before any modification. -/
def realCoordinate (R : Rates) (dual : Bool) (x : ℤ) (η : Graphical.Sample) (t : ℝ) : ℤ :=
  flow (activeRates R dual) 0 t x η

theorem realCoordinate_measurable (R : Rates) (dual : Bool) (x : ℤ) :
    Measurable (realCoordinate R dual x) :=
  Measurable.of_eval fun t => flow_measurable (activeRates R dual) 0 t x

/-- Independence is of complete coordinate paths, not only endpoints. -/
theorem independent_realCoordinates (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    iIndepFun (fun i : Fin N => fun ω : Sample N => realCoordinate R dual (x i) (ω i))
      (clockLaw R dual N) :=
  iIndepFun_pi (fun i => (realCoordinate_measurable R dual (x i)).aemeasurable)

/-- The existing genuine càdlàg source coordinate map supplies an explicit
null-set totalization on each separate complete clock field. -/
def cadlagCoordinate (R : Rates) (dual : Bool) (x : ℤ) (η : Graphical.Sample) : PathSpace.Space ℤ :=
  NaturalCoalescingSpace.coordinate 0 x (NaturalCoalescingSpace.flowMap (activeRates R dual) η)

theorem cadlagCoordinate_measurable (R : Rates) (dual : Bool) (x : ℤ) :
    Measurable (cadlagCoordinate R dual x) :=
  (NaturalCoalescingSpace.coordinate_measurable 0 x).comp
    (NaturalCoalescingSpace.flowMap_measurable (activeRates R dual))

/-- Under literal source admissibility the totalized path agrees with the
actual source clock path at every real time on one event. -/
theorem ae_cadlagCoordinate_eq (R : Rates) (hA : AdmissibleRates R) (dual : Bool) (x : ℤ) :
    ∀ᵐ η ∂Graphical.law (activeRates R dual),
      (cadlagCoordinate R dual x η).val = realCoordinate R dual x η := by
  filter_upwards [NaturalCoalescingSpace.ae_regularSet (activeRates R dual)
    (AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual)] with η hη
  funext t
  simp only [cadlagCoordinate,NaturalCoalescingSpace.coordinate,NaturalCoalescingSpace.flowMap,
    NaturalCoalescingSpace.field,ite_eq_left hη,realCoordinate,NNReal.coe_zero]

/-- The full genuinely càdlàg coordinate-valued random variables are
independent as well. -/
theorem independent_cadlagCoordinates (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    iIndepFun (fun i : Fin N => fun ω : Sample N => cadlagCoordinate R dual (x i) (ω i))
      (clockLaw R dual N) :=
  iIndepFun_pi (fun i => (cadlagCoordinate_measurable R dual (x i)).aemeasurable)

theorem cadlagCoordinate_map_law (R : Rates) (dual : Bool) (x : ℤ) :
    (Graphical.law (activeRates R dual)).map (cadlagCoordinate R dual x) =
      AdmissibleCoalescingLaw.coordinateLaw R dual 0 x := by
  rw [AdmissibleCoalescingLaw.coordinateLaw,AdmissibleCoalescingLaw.flowLaw,
    NaturalCoalescingSpace.flowLaw,Measure.map_map (NaturalCoalescingSpace.coordinate_measurable 0 x)
      (NaturalCoalescingSpace.flowMap_measurable (activeRates R dual))]
  rfl

/-- Exact whole-path product law of the actual independently sampled
càdlàg coordinates, including the empty coordinate family. -/
theorem coordinate_product_law (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    (clockLaw R dual N).map (fun ω i => cadlagCoordinate R dual (x i) (ω i)) =
      Measure.pi (fun i => AdmissibleCoalescingLaw.coordinateLaw R dual 0 (x i)) := by
  rw [clockLaw,Measure.pi_map_pi (fun i => (cadlagCoordinate_measurable R dual (x i)).aemeasurable)]
  simp_rw [cadlagCoordinate_map_law]

/-- Actual jointly càdlàg row path, with no assumption of noncollision. -/
def cadlagPathMap (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) (ω : Sample N) :
    PathSpace.Space (Fin N → ℤ) :=
  ⟨fun t i => (cadlagCoordinate R dual (x i) (ω i)).val t, by
    constructor
    · intro t
      exact continuousWithinAt_pi.mpr fun i => (cadlagCoordinate R dual (x i) (ω i)).property.isRightContinuous t
    · intro t
      choose z hz using fun i => (cadlagCoordinate R dual (x i) (ω i)).property.tendsto_nhdsLT t
      exact ⟨z,tendsto_pi_nhds.mpr hz⟩⟩

theorem cadlagPathMap_measurable (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    Measurable (cadlagPathMap R dual x) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  exact (PathSpace.measurable_eval t).comp
    ((cadlagCoordinate_measurable R dual (x i)).comp (measurable_pi_apply i))

/-- Explicit probability measure on genuine jointly càdlàg independent row
paths. Its actual body is a measurable map of the separate clock fields. -/
def cadlagPathLaw (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    Measure (PathSpace.Space (Fin N → ℤ)) :=
  (clockLaw R dual N).map (cadlagPathMap R dual x)

instance cadlagPathLaw_probability (R : Rates) (dual : Bool) {N : ℕ} (x : Fin N → ℤ) :
    IsProbabilityMeasure (cadlagPathLaw R dual x) := by unfold cadlagPathLaw; infer_instance

/-- One probability-one event retains every coordinate at every real time. -/
theorem ae_joint_agreement (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {N : ℕ}
    (x : Fin N → ℤ) :
    ∀ᵐ ω ∂clockLaw R dual N, ∀ t : ℝ,
      PathSpace.eval t (cadlagPathMap R dual x ω) = process R dual x t ω := by
  have hall : ∀ᵐ ω ∂clockLaw R dual N, ∀ i : Fin N,
      (cadlagCoordinate R dual (x i) (ω i)).val = realCoordinate R dual (x i) (ω i) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => Graphical.law (activeRates R dual)) i).quasiMeasurePreserving.ae
      (ae_cadlagCoordinate_eq R hA dual (x i))
  filter_upwards [hall] with ω hω t
  funext i
  exact congrFun (hω i) t

/-- The literal raw source trajectories are jointly càdlàg almost surely. -/
theorem ae_process_cadlag (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {N : ℕ}
    (x : Fin N → ℤ) :
    ∀ᵐ ω ∂clockLaw R dual N, IsCadlag (fun t : ℝ => process R dual x t ω) := by
  filter_upwards [ae_joint_agreement R hA dual x] with ω hω
  have he : (fun t : ℝ => process R dual x t ω) = (cadlagPathMap R dual x ω).val := by
    funext t
    exact (hω t).symm
  rw [he]
  exact (cadlagPathMap R dual x ω).property

/-- Actual fixed-time live source endpoint law is a finite product of the
literal transition masses, for either lattice and either parity. -/
theorem endpoint_product (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {N : ℕ}
    (t : ℝ≥0) (x y : Fin N → Site R.lattice) :
    clockLaw R dual N {ω | ∀ i : Fin N, process R dual (fun j => (x j).val) t ω i = (y i).val} =
      ∏ i : Fin N, transitionMass R dual t (x i) (y i) := by
  have he : {ω : Sample N | ∀ i : Fin N, process R dual (fun j => (x j).val) t ω i = (y i).val} =
      Set.pi univ (fun i : Fin N => {η : Graphical.Sample |
        flow (activeRates R dual) 0 t (x i).val η = (y i).val}) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,process]
  rw [he,clockLaw,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact AdmissibleCoalescingLaw.active_endpoint_mass R hA dual t (x i) (y i)

/-- The same source endpoint product holds on the actual càdlàg row law. -/
theorem cadlagPathLaw_endpoint_product (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {N : ℕ}
    (t : ℝ≥0) (x y : Fin N → Site R.lattice) :
    cadlagPathLaw R dual (fun j => (x j).val)
      {f | ∀ i : Fin N, PathSpace.eval t f i = (y i).val} =
      ∏ i : Fin N, transitionMass R dual t (x i) (y i) := by
  have hm : MeasurableSet {f : PathSpace.Space (Fin N → ℤ) |
      ∀ i : Fin N, PathSpace.eval t f i = (y i).val} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp (PathSpace.measurable_eval t)) measurable_const
  rw [cadlagPathLaw,Measure.map_apply (cadlagPathMap_measurable R dual _) hm]
  rw [← endpoint_product R hA dual t x y]
  apply measure_congr
  filter_upwards [ae_joint_agreement R hA dual (fun j => (x j).val)] with ω hω
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,hω t]

/-- Empty independent families retain total probability one. -/
theorem endpoint_product_empty (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (t : ℝ≥0) (x y : Fin 0 → Site R.lattice) :
    clockLaw R dual 0 {ω | ∀ i : Fin 0, process R dual (fun j => (x j).val) t ω i = (y i).val} = 1 := by
  rw [endpoint_product R hA dual t x y,Fin.prod_univ_zero]

/-- The actual killed-dual cemetery -1 remains fixed on every clock sample.
It is retained as a signed state; it is not projected onto a natural site. -/
theorem dual_cemetery_fixed (R : Rates) (hL : R.lattice = .halfLine)
    {N : ℕ} (x : Fin N → ℤ) (ω : Sample N) (i : Fin N) (hx : x i = -1) (t : ℝ) :
    process R true x t ω i = -1 := by
  change flow (dualRates R) 0 t (x i) (ω i) = -1
  rw [hx]
  exact NaturalNonnegativeFlow.flow_negative_fixed (dualRates R) hL (ω i) 0 t (-1) (by norm_num)

/-- The explicit càdlàg totalization also fixes the killed-dual cemetery
pointwise, including exceptional clock samples. -/
theorem cadlag_dual_cemetery_fixed (R : Rates) (hL : R.lattice = .halfLine)
    (η : Graphical.Sample) (t : ℝ) : (cadlagCoordinate R true (-1) η).val t = -1 :=
  NaturalCoalescingSpace.field_dual_cemetery R hL η 0 t

#print axioms clockLaw_probability
#print axioms process_measurable
#print axioms process_zero
#print axioms realCoordinate_measurable
#print axioms independent_realCoordinates
#print axioms cadlagCoordinate_measurable
#print axioms ae_cadlagCoordinate_eq
#print axioms independent_cadlagCoordinates
#print axioms cadlagCoordinate_map_law
#print axioms coordinate_product_law
#print axioms cadlagPathMap_measurable
#print axioms cadlagPathLaw_probability
#print axioms ae_joint_agreement
#print axioms ae_process_cadlag
#print axioms endpoint_product
#print axioms cadlagPathLaw_endpoint_product
#print axioms endpoint_product_empty
#print axioms dual_cemetery_fixed
#print axioms cadlag_dual_cemetery_fixed
end KM.Graphical.AdmissibleIndependentPaths
