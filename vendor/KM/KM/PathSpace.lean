module

public import KM.BoundedPaths
public import KM.Graphical.FiniteFlow

                                                                          
                                                                             
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace KM.PathSpace

abbrev Space (α : Type*) [TopologicalSpace α] := {f : ℝ → α // IsCadlag f}

def eval {α : Type*} [TopologicalSpace α] (t : ℝ) (f : Space α) : α := f.val t

theorem measurable_eval {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (t : ℝ) : Measurable (eval (α := α) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

def pathMap {α Ω : Type*} [TopologicalSpace α] (X : ℝ → Ω → α)
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) (ω : Ω) : Space α :=
  ⟨fun t => X t ω, hc ω⟩

theorem measurable_pathMap {α Ω : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [MeasurableSpace Ω] (X : ℝ → Ω → α)
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) (hm : ∀ t, Measurable (X t)) :
    Measurable (pathMap X hc) :=
  (Measurable.of_eval hm).subtype_mk

def processLaw {α Ω : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → α)
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) : Measure (Space α) :=
  μ.map (pathMap X hc)

theorem processLaw_probability {α Ω : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → α) (hc : ∀ ω, IsCadlag (fun t => X t ω))
    (hm : ∀ t, Measurable (X t)) : IsProbabilityMeasure (processLaw μ X hc) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pathMap X hc hm).aemeasurable).mpr inferInstance

theorem processLaw_map_eval {α Ω : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → α) (hc : ∀ ω, IsCadlag (fun t => X t ω))
    (hm : ∀ t, Measurable (X t)) (t : ℝ) :
    (processLaw μ X hc).map (eval t) = μ.map (X t) := by
  rw [processLaw, Measure.map_map (measurable_eval t) (measurable_pathMap X hc hm)]
  rfl

/-- Actual bounded original/dual chain as a probability measure on càdlàg
paths themselves, including the dual cemetery as a value of each path. -/
def boundedLaw (E : BoundedPaths.Environment) (dual : Bool) (x : BoundedPaths.State) :
    Measure (Space BoundedPaths.State) :=
  processLaw (BoundedPaths.pathLaw E dual x) BoundedPaths.process BoundedPaths.process_cadlag

instance boundedLaw_probability (E : BoundedPaths.Environment) (dual : Bool)
    (x : BoundedPaths.State) : IsProbabilityMeasure (boundedLaw E dual x) :=
  processLaw_probability _ _ _ BoundedPaths.process_measurable

theorem boundedLaw_fdd (E : BoundedPaths.Environment) (dual : Bool)
    (x : BoundedPaths.State) {n : ℕ} (times : Fin (n + 1) → ℝ≥0)
    (hmono : Monotone times) (a : Fin (n + 1) → BoundedPaths.State) :
    boundedLaw E dual x {f | (fun j => eval (times j) f) = a} =
      ENNReal.ofReal (DetStructures.fdd (BoundedPaths.kernel E dual)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  rw [boundedLaw, processLaw, Measure.map_apply
    (measurable_pathMap _ _ BoundedPaths.process_measurable)
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_eval (times j))
      (measurable_const (a := a)))]
  exact BoundedPaths.pathLaw_fdd E dual x times hmono a

/-- Actual finite-site shared-arrow law on the càdlàg path space. Arrows
outside sites are suppressed; this is not a killed finite-box chain. -/
def graphicalLaw (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) :
    Measure (Space ℤ) :=
  processLaw (Graphical.law R) (Graphical.FiniteFlow.siteProcess R sites s T x)
    (Graphical.FiniteFlow.siteProcess_isCadlag R sites s T x)

instance graphicalLaw_probability (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) :
    IsProbabilityMeasure (graphicalLaw R sites s T x) :=
  processLaw_probability _ _ _ (fun t =>
    Graphical.FiniteFlow.siteProcess_measurable R sites s T t x)

end KM.PathSpace
