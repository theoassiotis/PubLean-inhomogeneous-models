module

public import KM.PathSpace
public import KM.BoundedAlternating
public import KM.BoundedNoncolliding
public import KM.BoundedCoalescing

/-! Actual probability laws on càdlàg paths for the finite constructions.
Their sample laws, holding matrices and invariants are constructed and proved
in the imported modules, rather than supplied as property fields. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.ConstructedPathLaws

def alternatingLaw (E : BoundedPaths.Environment) {d : ℕ} (x : State d) :
    Measure (PathSpace.Space (State d)) :=
  PathSpace.processLaw (BoundedAlternating.pathLaw E x)
    BoundedAlternating.process BoundedAlternating.process_cadlag

instance alternatingLaw_probability (E : BoundedPaths.Environment) {d : ℕ} (x : State d) :
    IsProbabilityMeasure (alternatingLaw E x) :=
  PathSpace.processLaw_probability _ _ _ (fun t => BoundedAlternating.process_measurable t)

def noncollidingLaw (E : BoundedPaths.Environment) (dual : Bool) {N : ℕ}
    (x : BoundedNoncolliding.Row N) :
    Measure (PathSpace.Space (BoundedNoncolliding.Row N)) :=
  PathSpace.processLaw (BoundedNoncolliding.pathLaw E dual x)
    BoundedNoncolliding.process BoundedNoncolliding.process_cadlag

instance noncollidingLaw_probability (E : BoundedPaths.Environment) (dual : Bool) {N : ℕ}
    (x : BoundedNoncolliding.Row N) : IsProbabilityMeasure (noncollidingLaw E dual x) :=
  PathSpace.processLaw_probability _ _ _ (fun t => BoundedNoncolliding.process_measurable N t)

def coalescingLaw (E : BoundedPaths.Environment) (dual : Bool) {N : ℕ}
    (x : BoundedCoalescing.Row N) :
    Measure (PathSpace.Space (BoundedCoalescing.Row N)) :=
  PathSpace.processLaw (BoundedCoalescing.pathLaw E dual x)
    BoundedCoalescing.process BoundedCoalescing.process_cadlag

instance coalescingLaw_probability (E : BoundedPaths.Environment) (dual : Bool) {N : ℕ}
    (x : BoundedCoalescing.Row N) : IsProbabilityMeasure (coalescingLaw E dual x) :=
  PathSpace.processLaw_probability _ _ _ (fun t =>
    DetStructures.Path.measurable_timeState t)

end KM.ConstructedPathLaws
