module

public import InhomogeneousModels.AztecShuffleEncoding

/-! Reconstruction of the actual bipartite dimer cover from a selected
edge set with one incident selected edge at each vertex. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def CoversLeft {N : ℕ} (P : Edge N → Prop) : Prop := ∀ v : Vertical N, ∃ e, P e ∧ left e = v
def CoversRight {N : ℕ} (P : Edge N → Prop) : Prop := ∀ v : Horizontal N, ∃ e, P e ∧ right e = v

def selectedLeftEdge {N : ℕ} (P : Edge N → Prop) (hL : CoversLeft P) (v : Vertical N) : Edge N :=
  Classical.choose (hL v)
def selectedRightEdge {N : ℕ} (P : Edge N → Prop) (hR : CoversRight P) (v : Horizontal N) : Edge N :=
  Classical.choose (hR v)

theorem selectedLeftEdge_spec {N : ℕ} (P : Edge N → Prop) (hL : CoversLeft P) (v : Vertical N) :
    P (selectedLeftEdge P hL v) ∧ left (selectedLeftEdge P hL v) = v := Classical.choose_spec (hL v)
theorem selectedRightEdge_spec {N : ℕ} (P : Edge N → Prop) (hR : CoversRight P) (v : Horizontal N) :
    P (selectedRightEdge P hR v) ∧ right (selectedRightEdge P hR v) = v := Classical.choose_spec (hR v)

def selectionTo {N : ℕ} (P : Edge N → Prop) (hL : CoversLeft P) (v : Vertical N) : Horizontal N :=
  right (selectedLeftEdge P hL v)
def selectionFrom {N : ℕ} (P : Edge N → Prop) (hR : CoversRight P) (v : Horizontal N) : Vertical N :=
  left (selectedRightEdge P hR v)

theorem selectionFrom_to {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    (hL : CoversLeft P) (hR : CoversRight P) (v : Vertical N) :
    selectionFrom P hR (selectionTo P hL v) = v := by
  have h := hP (selectedRightEdge P hR (selectionTo P hL v)) (selectedLeftEdge P hL v)
    (selectedRightEdge_spec P hR _).1 (selectedLeftEdge_spec P hL _).1
    (Or.inr (selectedRightEdge_spec P hR _).2)
  exact (congrArg left h).trans (selectedLeftEdge_spec P hL v).2

theorem selectionTo_from {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    (hL : CoversLeft P) (hR : CoversRight P) (v : Horizontal N) :
    selectionTo P hL (selectionFrom P hR v) = v := by
  have h := hP (selectedLeftEdge P hL (selectionFrom P hR v)) (selectedRightEdge P hR v)
    (selectedLeftEdge_spec P hL _).1 (selectedRightEdge_spec P hR _).1
    (Or.inl (selectedLeftEdge_spec P hL _).2)
  exact (congrArg right h).trans (selectedRightEdge_spec P hR v).2

def coverOfSelection {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    (hL : CoversLeft P) (hR : CoversRight P) : DimerCover N :=
  ⟨⟨selectionTo P hL,selectionFrom P hR,selectionFrom_to P hP hL hR,
    selectionTo_from P hP hL hR⟩,fun v =>
      ⟨selectedLeftEdge P hL v,(selectedLeftEdge_spec P hL v).2,rfl⟩⟩

theorem coverOfSelection_occupied {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    (hL : CoversLeft P) (hR : CoversRight P) (e : Edge N) :
    Occupied (coverOfSelection P hP hL hR) e ↔ P e := by
  constructor
  · intro h
    have hl := (selectedLeftEdge_spec P hL (left e)).2
    have he : selectedLeftEdge P hL (left e) = e :=
      edge_endpoints_injective N (Prod.ext hl h)
    exact he ▸ (selectedLeftEdge_spec P hL (left e)).1
  · intro he
    have h := hP (selectedLeftEdge P hL (left e)) e
      (selectedLeftEdge_spec P hL (left e)).1 he (Or.inl (selectedLeftEdge_spec P hL (left e)).2)
    exact congrArg right h

end InhomogeneousModels.AztecShuffle
