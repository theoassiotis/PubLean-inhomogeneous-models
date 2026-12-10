module

public import DetStructures.Path.Hitting
public import DetStructures.Path.Survival
public import DetStructures.Path.Continuous.FDD

/-! Additional checked infrastructure for the author's requested path-space
extension. These are generic clock/skeleton results, not constructions of the
birth--death, alternating-array, or coalescing processes of this paper. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace KM.PathReuse

theorem cadlagPaths {α : Type*} [TopologicalSpace α]
    (ω : DetStructures.Path.Sample α) :
    IsCadlag (fun t : ℝ => DetStructures.Path.timeState t ω) :=
  DetStructures.Path.timeState_isCadlag ω

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem constructedProbability {c : ℝ} (hc : 0 < c) (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (x : α) :
    IsProbabilityMeasure (DetStructures.Path.pathMeasure c p hp x) :=
  DetStructures.Path.pathMeasure_probability hc p hp x

theorem actualExitMeasurable (safe : α → Prop) :
    Measurable (DetStructures.Path.exitTime safe) :=
  DetStructures.Path.measurable_exitTime safe

theorem actualSurvivalProbability {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, DetStructures.CountingProbability (p a))
    (safe : α → Prop) (t : ℝ) (ht : 0 ≤ t) (x y : {a // safe a}) :
    (DetStructures.Path.pathMeasure c p hp x.val).real
        (DetStructures.Path.JointEvent safe t y.val) =
      DetStructures.poissonEvolution c (fun a b : {a // safe a} => p a.val b.val) t x y :=
  DetStructures.Path.jointEvent_real_eq_poisson hc p hp safe t ht x y

theorem actualFiniteDimensionalLaws {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, DetStructures.CountingProbability (p a))
    (x : α) {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n + 1) → α) :
    DetStructures.Path.pathMeasure c p hp x
        {ω | (fun j => DetStructures.Path.timeState (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (DetStructures.poissonEvolution c p)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) :=
  DetStructures.Path.pathMeasure_fdd hc p hp x times hmono a

#print axioms cadlagPaths
#print axioms constructedProbability
#print axioms actualExitMeasurable
#print axioms actualSurvivalProbability
#print axioms actualFiniteDimensionalLaws
end KM.PathReuse
