module

public import InhomogeneousModels.AztecShuffleEncoding

/-! Exact incidence between the occupied sides and occupied corners of
one legal square state. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def leftCorner : Side → Corner
  | .east | .north => .northEast
  | .west | .south => .southWest
def rightCorner : Side → Corner
  | .east | .south => .southEast
  | .west | .north => .northWest

theorem side_exists (P : Side → Prop) :
    (∃ s, P s) ↔ P .east ∨ P .west ∨ P .north ∨ P .south := by
  constructor
  · rintro ⟨s,h⟩
    cases s <;> tauto
  · rintro (h|h|h|h)
    · exact ⟨.east,h⟩
    · exact ⟨.west,h⟩
    · exact ⟨.north,h⟩
    · exact ⟨.south,h⟩

theorem side_forall (P : Side → Prop) :
    (∀ s, P s) ↔ P .east ∧ P .west ∧ P .north ∧ P .south := by
  constructor
  · intro h
    exact ⟨h _,h _,h _,h _⟩
  · rintro ⟨he,hw,hn,hs⟩ s
    cases s <;> assumption

theorem stateOf_hasSide (u : LocalState) : stateOf (HasSide u) = u := by
  cases u with
  | empty => simp [stateOf,HasSide]
  | single s => cases s <;> simp [stateOf,HasSide]
  | pair p => cases p <;> simp [stateOf,HasSide]

/-- A vertex of a legal cell is occupied by precisely one of its selected
sides. This retains both endpoint colors rather than identifying sides. -/
theorem occupiedCorner_uniqueSide (u : LocalState) (c : Corner) :
    Occupies u c ↔ ∃! s, HasSide u s ∧ (leftCorner s = c ∨ rightCorner s = c) := by
  cases u with
  | empty => simp [Occupies,HasSide]
  | single s =>
    cases s <;> cases c <;>
      simp [Occupies,HasSide,leftCorner,rightCorner,ExistsUnique,side_exists,side_forall]
  | pair p =>
    cases p <;> cases c <;>
      simp [Occupies,HasSide,leftCorner,rightCorner,ExistsUnique,side_exists,side_forall]

theorem hasSide_occupies_left (u : LocalState) (s : Side) (hs : HasSide u s) :
    Occupies u (leftCorner s) := by
  apply (occupiedCorner_uniqueSide u _).mpr
  refine ⟨s,⟨hs,Or.inl rfl⟩,?_⟩
  intro t ht
  cases u with
  | empty => exact hs.elim
  | single a => exact ht.1.trans hs.symm
  | pair p =>
    cases p <;> cases s <;> cases t <;> simp_all [HasSide,leftCorner,rightCorner]

theorem hasSide_occupies_right (u : LocalState) (s : Side) (hs : HasSide u s) :
    Occupies u (rightCorner s) := by
  apply (occupiedCorner_uniqueSide u _).mpr
  refine ⟨s,⟨hs,Or.inr rfl⟩,?_⟩
  intro t ht
  cases u with
  | empty => exact hs.elim
  | single a => exact ht.1.trans hs.symm
  | pair p =>
    cases p <;> cases s <;> cases t <;> simp_all [HasSide,leftCorner,rightCorner]

end InhomogeneousModels.AztecShuffle
