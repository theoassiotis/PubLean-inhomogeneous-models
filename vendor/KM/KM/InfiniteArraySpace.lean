module

public import KM.BoundedAlternating
public import KM.DiscreteCadlagOscillation

/-! Source-facing path carrier for the packed infinite alternating array.
The topology is the coordinate product topology; the measurable structure is
inherited from evaluations. Existence of the law is a separate construction. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace KM.InfiniteArraySpace

def Regular (f : ℝ → InfiniteState) : Prop :=
  IsCadlag f ∧ (∀ t : ℝ, InfiniteAdmissible (f t)) ∧
    ∀ t : ℝ, t ≤ 0 → f t = f 0

abbrev Space := {f : ℝ → InfiniteState // Regular f}

def eval (t : ℝ) (ω : Space) : InfiniteState := ω.val t

theorem measurable_eval (t : ℝ) : Measurable (eval t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem eval_isCadlag (ω : Space) : IsCadlag (fun t => eval t ω) := ω.property.1

theorem eval_admissible (ω : Space) (t : ℝ) (d : ℕ) :
    Admissible (restrictArray d (eval t ω)) := ω.property.2.1 t d

def packedInfinite : InfiniteState := fun l i => if i < rowSize l then i else 0

@[simp] theorem restrict_packedInfinite (d : ℕ) :
    restrictArray d packedInfinite = packed d := rfl

theorem packedInfinite_admissible : InfiniteAdmissible packedInfinite := by
  intro d
  exact BoundedAlternating.packed_admissible d

def packedPath : Space :=
  ⟨fun _ => packedInfinite, IsCadlag.const, fun _ => packedInfinite_admissible,
    fun _ _ => rfl⟩

                                                                          
                                                                               
def ProcessLaw (E : BoundedPaths.Environment) (μ : Measure Space) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ (d n : ℕ) (times : Fin (n + 1) → ℝ≥0), Monotone times →
    ∀ a : Fin (n + 1) → State d,
      μ {ω | (fun j => restrictArray d (eval (times j) ω)) = a} =
        ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E d)
          (DetStructures.delta (packed d)) (fun j => (times j : ℝ)) a)

def ConstructionTarget (E : BoundedPaths.Environment) : Prop :=
  ∃! μ : Measure Space, ProcessLaw E μ

end KM.InfiniteArraySpace
