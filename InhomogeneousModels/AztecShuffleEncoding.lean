module

public import InhomogeneousModels.AztecShuffleTransport
public import InhomogeneousModels.AztecGeometryRenewal

/-! Literal old embedded and new cover encodings into the seven legal
square states, for the geometrically checked Aztec embedding. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def HasSide : LocalState → Side → Prop
  | .empty, _ => False
  | .single s, t => t = s
  | .pair .westEast, t => t = .west ∨ t = .east
  | .pair .northSouth, t => t = .north ∨ t = .south

def LegalSides (P : Side → Prop) : Prop :=
  ¬ (P .east ∧ P .north) ∧ ¬ (P .east ∧ P .south) ∧
    ¬ (P .west ∧ P .north) ∧ ¬ (P .west ∧ P .south)

def stateOf (P : Side → Prop) : LocalState :=
  if P .east then (if P .west then .pair .westEast else .single .east)
  else if P .west then .single .west
  else if P .north then (if P .south then .pair .northSouth else .single .north)
  else if P .south then .single .south else .empty

theorem hasSide_stateOf (P : Side → Prop) (hP : LegalSides P) (s : Side) :
    HasSide (stateOf P) s ↔ P s := by
  cases s <;> unfold stateOf
  all_goals
    by_cases he : P .east <;> by_cases hw : P .west <;>
      by_cases hn : P .north <;> by_cases hs : P .south <;>
      simp_all [LegalSides,HasSide]

theorem localWeight_eq_side_product (w : CellWeight) (u : LocalState) :
    localWeight w u = ∏ s, if HasSide u s then w s else 1 := by
  change _ = ∏ s ∈ ({.east,.west,.north,.south} : Finset Side), _
  cases u with
  | empty => simp [HasSide,localWeight]
  | single s => cases s <;> simp [HasSide,localWeight]
  | pair p => cases p <;> simp [HasSide,localWeight,pairWeight] <;> ring

def Occupied {N : ℕ} (d : DimerCover N) (e : Edge N) : Prop := d.val (left e) = right e

def MatchingSelection (N : ℕ) (P : Edge N → Prop) : Prop :=
  ∀ e f, P e → P f → (left e = left f ∨ right e = right f) → e = f

theorem occupied_matching {N : ℕ} (d : DimerCover N) : MatchingSelection N (Occupied d) := by
  intro e f he hf h
  apply edge_endpoints_injective N
  rcases h with hl | hr
  · exact Prod.ext hl (he.symm.trans ((congrArg d.val hl).trans hf))
  · have hl := d.val.injective (he.trans (hr.trans hf.symm))
    exact Prod.ext hl hr

theorem matching_legalSides {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    (q : Square N) : LegalSides (fun s => P (s,q)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨he,hn⟩
    have h := congrArg Prod.fst (hP (.east,q) (.north,q) he hn (Or.inl rfl))
    cases h
  · rintro ⟨he,hs⟩
    have h := congrArg Prod.fst (hP (.east,q) (.south,q) he hs (Or.inr rfl))
    cases h
  · rintro ⟨hw,hn⟩
    have h := congrArg Prod.fst (hP (.west,q) (.north,q) hw hn (Or.inr rfl))
    cases h
  · rintro ⟨hw,hs⟩
    have h := congrArg Prod.fst (hP (.west,q) (.south,q) hw hs (Or.inl rfl))
    cases h

theorem embedEdge_injective (N : ℕ) : Function.Injective (@embedEdge N) := by
  intro e f h
  apply edge_endpoints_injective N
  have hl : left e = left f := by
    apply Sum.inl_injective
    apply embedVertex_injective N
    rw [embedEdge_left,embedEdge_left,h]
  have hr : right e = right f := by
    apply Sum.inr_injective
    apply embedVertex_injective N
    rw [embedEdge_right,embedEdge_right,h]
  exact Prod.ext hl hr

def EmbeddedOccupied {N : ℕ} (d : DimerCover N) (e : Edge (N+1)) : Prop :=
  ∃ f : Edge N, Occupied d f ∧ embedEdge f = e

theorem embeddedOccupied_matching {N : ℕ} (d : DimerCover N) :
    MatchingSelection (N+1) (EmbeddedOccupied d) := by
  rintro e f ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ h
  apply congrArg embedEdge
  apply occupied_matching d u v hu hv
  rcases h with hl | hr
  · right
    apply Sum.inr_injective
    apply embedVertex_injective N
    rw [embedEdge_right,embedEdge_right,hl]
  · left
    apply Sum.inl_injective
    apply embedVertex_injective N
    rw [embedEdge_left,embedEdge_left,hr]

def newEncoding {N : ℕ} (d : DimerCover N) (q : Square N) : LocalState :=
  stateOf (fun s => Occupied d (s,q))

def oldEncoding {N : ℕ} (d : DimerCover N) (q : Square (N+1)) : LocalState :=
  stateOf (fun s => EmbeddedOccupied d (s,q))

theorem newEncoding_hasSide {N : ℕ} (d : DimerCover N) (q : Square N) (s : Side) :
    HasSide (newEncoding d q) s ↔ Occupied d (s,q) :=
  hasSide_stateOf _ (matching_legalSides _ (occupied_matching d) q) s

theorem oldEncoding_hasSide {N : ℕ} (d : DimerCover N) (q : Square (N+1)) (s : Side) :
    HasSide (oldEncoding d q) s ↔ EmbeddedOccupied d (s,q) :=
  hasSide_stateOf _ (matching_legalSides _ (embeddedOccupied_matching d) q) s

theorem cover_eq_of_occupied_iff {N : ℕ} (d e : DimerCover N)
    (h : ∀ f, Occupied d f ↔ Occupied e f) : d = e := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  let f := coverEdge d v
  have hf : Occupied d f := by rw [Occupied,coverEdge_left,coverEdge_right]
  have he := (h f).mp hf
  rw [Occupied,show left f = v from coverEdge_left d v] at he
  exact (coverEdge_right d v).symm.trans he.symm

theorem newEncoding_injective (N : ℕ) : Function.Injective (@newEncoding N) := by
  intro d e h
  apply cover_eq_of_occupied_iff
  rintro ⟨s,q⟩
  rw [← newEncoding_hasSide,← newEncoding_hasSide,h]

theorem oldEncoding_injective (N : ℕ) : Function.Injective (@oldEncoding N) := by
  intro d e h
  apply cover_eq_of_occupied_iff
  intro f
  have he : ∀ g, EmbeddedOccupied d g ↔ EmbeddedOccupied e g := by
    rintro ⟨s,q⟩
    rw [← oldEncoding_hasSide,← oldEncoding_hasSide,h]
  have hmem (c : DimerCover N) : EmbeddedOccupied c (embedEdge f) ↔ Occupied c f := by
    constructor
    · rintro ⟨g,hg,hgf⟩
      exact (embedEdge_injective N hgf) ▸ hg
    · exact fun hf => ⟨f,hf,rfl⟩
  exact (hmem d).symm.trans ((he _).trans (hmem e))

end InhomogeneousModels.AztecShuffle
