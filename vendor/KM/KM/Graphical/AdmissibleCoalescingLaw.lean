module

public import KM.Graphical.NaturalCoalescingSpace
public import KM.BilateralMinimalSemigroup
public import KM.RateRowSubMarkov

/-! Actual coalescing càdlàg flow-space laws on the complete source
admissible domain, for both original and actual dual parities. Relative
paths retain signed starting sites; in particular no natural-number
projection discards the negative bilateral half-line. All law bodies are
actual maps of the already constructed shared source clock probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.AdmissibleCoalescingLaw
open InfiniteFlow FlowShift

/-- The actual source clock flow is proper simultaneously in all field
coordinates. The half-line killed dual uses its direct good-flow theorem,
without asserting reflecting positivity of the dual rate array. -/
theorem ae_active_nonnegativeGood (R : Rates) (hA : AdmissibleRates R) (dual : Bool) :
    ∀ᵐ ω ∂Graphical.law (activeRates R dual),
      NaturalNonnegativeFlow.NonnegativeGood (activeRates R dual) ω := by
  cases hL : R.lattice with
  | halfLine =>
    have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
    cases dual with
    | false => exact NaturalNonnegativeFlow.ae_nonnegativeGood R hA.1 hL hN
    | true => exact NaturalDualNonnegativeFlow.ae_nonnegativeGood R hA.1 hL hN
  | bilateral =>
    have hN : NaturalBilateral R := by simpa only [hL] using hA.2
    exact BilateralMinimalSemigroup.ae_active_good R hA.1 hL hN dual

abbrev Space := NaturalCoalescingSpace.Space

/-- Actual probability on the genuine typed coalescing càdlàg flow space. -/
def flowLaw (R : Rates) (dual : Bool) : Measure Space :=
  NaturalCoalescingSpace.flowLaw (activeRates R dual)

instance flowLaw_probability (R : Rates) (dual : Bool) : IsProbabilityMeasure (flowLaw R dual) :=
  NaturalCoalescingSpace.flowLaw_probability (activeRates R dual)

/-- Forgetting the proof-valued flow properties recovers the complete shared
source clock field law, simultaneously for all nonnegative real starts,
all real observation times and all signed integer starting sites. -/
theorem flowLaw_forget (R : Rates) (hA : AdmissibleRates R) (dual : Bool) :
    (flowLaw R dual).map Subtype.val =
      (Graphical.law (activeRates R dual)).map
        (fun ω (s : ℝ≥0) (t : ℝ) (x : ℤ) => flow (activeRates R dual) s t x ω) :=
  NaturalCoalescingSpace.flowLaw_forget (activeRates R dual)
    (ae_active_nonnegativeGood R hA dual)

/-- Every coordinate remains a genuine càdlàg-valued random variable. -/
def coordinateLaw (R : Rates) (dual : Bool) (s : ℝ≥0) (x : ℤ) :
    Measure (PathSpace.Space ℤ) :=
  (flowLaw R dual).map (NaturalCoalescingSpace.coordinate s x)

instance coordinateLaw_probability (R : Rates) (dual : Bool) (s : ℝ≥0) (x : ℤ) :
    IsProbabilityMeasure (coordinateLaw R dual s x) := by
  unfold coordinateLaw
  infer_instance

theorem coordinateLaw_forget (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (s : ℝ≥0) (x : ℤ) :
    (coordinateLaw R dual s x).map Subtype.val = InfiniteFlow.pathLaw (activeRates R dual) s x :=
  NaturalCoalescingSpace.coordinateLaw_forget (activeRates R dual)
    (ae_active_nonnegativeGood R hA dual) s x

/-- Signed relative-time projection, including negative bilateral sites. -/
def relativeProjection (s : ℝ≥0) (x : ℤ) (F : Space) (t : ℝ≥0) : ℤ :=
  F.val s ((s : ℝ)+t) x

theorem relativeProjection_measurable (s : ℝ≥0) (x : ℤ) : Measurable (relativeProjection s x) :=
  Measurable.of_eval fun t => (measurable_pi_apply x).comp
    ((measurable_pi_apply ((s : ℝ)+t)).comp ((measurable_pi_apply s).comp measurable_subtype_coe))

def relativePathLaw (R : Rates) (dual : Bool) (s : ℝ≥0) (x : ℤ) : Measure (ℝ≥0 → ℤ) :=
  (flowLaw R dual).map (relativeProjection s x)

instance relativePathLaw_probability (R : Rates) (dual : Bool) (s : ℝ≥0) (x : ℤ) :
    IsProbabilityMeasure (relativePathLaw R dual s x) := by
  unfold relativePathLaw
  infer_instance

/-- Actual zero-start source path map on every signed integer coordinate. -/
def zeroPathMap (R : Rates) (x : ℤ) (ω : Graphical.Sample) (t : ℝ≥0) : ℤ :=
  flow R 0 t x ω

theorem zeroPathMap_measurable (R : Rates) (x : ℤ) : Measurable (zeroPathMap R x) :=
  Measurable.of_eval fun t => flow_measurable R 0 t x

/-- Whole relative path equality follows from the common regular-flow event
and the law-preserving future clock shift. This applies to signed sites and
both source lattices, not only to natural-number starts. -/
theorem relativePathLaw_eq (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) (s : ℝ≥0) (x : ℤ) :
    relativePathLaw R dual s x =
      (Graphical.law (activeRates R dual)).map (zeroPathMap (activeRates R dual) x) := by
  rw [relativePathLaw,flowLaw,NaturalCoalescingSpace.flowLaw,
    Measure.map_map (relativeProjection_measurable s x)
      (NaturalCoalescingSpace.flowMap_measurable (activeRates R dual))]
  have he : (relativeProjection s x ∘ NaturalCoalescingSpace.flowMap (activeRates R dual)) =ᵐ[
      Graphical.law (activeRates R dual)]
      (zeroPathMap (activeRates R dual) x ∘ futureSample s) := by
    filter_upwards [NaturalCoalescingSpace.ae_regularSet (activeRates R dual)
      (ae_active_nonnegativeGood R hA dual),NaturalFlowStationarity.ae_flow_translation (activeRates R dual)]
      with ω hreg hshift
    funext t
    have h := hshift s 0 t s.2 le_rfl x
    simpa only [Function.comp_apply,relativeProjection,NaturalCoalescingSpace.flowMap,
      NaturalCoalescingSpace.field,ite_eq_left hreg,zeroPathMap,add_zero] using h.symm
  calc
    _ = (Graphical.law (activeRates R dual)).map
        (zeroPathMap (activeRates R dual) x ∘ futureSample s) := Measure.map_congr he
    _ = ((Graphical.law (activeRates R dual)).map (futureSample s)).map
        (zeroPathMap (activeRates R dual) x) :=
      (Measure.map_map (zeroPathMap_measurable _ x) (futureSample_measurable s)).symm
    _ = _ := congrArg (fun μ : Measure Graphical.Sample => μ.map (zeroPathMap (activeRates R dual) x))
      (map_futureSample (activeRates R dual) s.2)

                                                                      
                                                                    
theorem active_endpoint_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (t : ℝ≥0) (x y : Site R.lattice) :
    Graphical.law (activeRates R dual)
      {ω | flow (activeRates R dual) 0 t x.val ω = y.val} = transitionMass R dual t x y := by
  by_cases hL : R.lattice = .halfLine
  · have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
    obtain ⟨n,rfl⟩ := (RateRowSubMarkov.halfLineSiteEquiv R hL).surjective x
    obtain ⟨m,rfl⟩ := (RateRowSubMarkov.halfLineSiteEquiv R hL).surjective y
    cases dual with
    | false => exact NaturalGraphicalStabilization.flow_endpoint_eq_transitionMass R hA.1 hL hN t t.2 n m
    | true => exact NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hA.1 hL hN t t.2 n m
  · have hB : R.lattice = .bilateral := by cases he : R.lattice <;> simp_all
    have hN : NaturalBilateral R := by simpa only [hB] using hA.2
    exact BilateralMinimalSemigroup.active_endpoint_eq_transitionMass R hA.1 hB hN dual t t.2 x.val y.val

/-- Literal one-particle source endpoint law of the actual typed coalescing
flow probability, at every deterministic nonnegative real start and duration,
for either source lattice and either parity. -/
theorem relative_endpoint_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    (s t : ℝ≥0) (x y : Site R.lattice) :
    relativePathLaw R dual s x.val {f | f t = y.val} = transitionMass R dual t x y := by
  rw [relativePathLaw_eq R hA dual s x.val,
    Measure.map_apply (zeroPathMap_measurable _ x.val)
      (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
  exact active_endpoint_mass R hA dual t x y

#print axioms ae_active_nonnegativeGood
#print axioms flowLaw_forget
#print axioms coordinateLaw_forget
#print axioms relativePathLaw_eq
#print axioms relative_endpoint_mass
end KM.Graphical.AdmissibleCoalescingLaw
