module

public import InhomogeneousModels.AztecShuffleCornersLocal
public import InhomogeneousModels.AztecShuffleMatching
public import InhomogeneousModels.AztecGeometryIncidence

/-! Correspondence of actual selected matching edges with the occupied
cell corners incident to each vertex of the finite Aztec graph. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

theorem cornerVertex_left {N : ℕ} (e : Edge N) :
    cornerVertex e.2 (leftCorner e.1) = .inl (left e) := by
  rcases e with ⟨s,q⟩
  cases s <;> rfl

theorem cornerVertex_right {N : ℕ} (e : Edge N) :
    cornerVertex e.2 (rightCorner e.1) = .inr (right e) := by
  rcases e with ⟨s,q⟩
  cases s <;> rfl

theorem matching_incident_unique {N : ℕ} (P : Edge N → Prop) (hP : MatchingSelection N P)
    {e f : Edge N} (he : P e) (hf : P f) {v : Vertex N}
    (hve : Incident e v) (hvf : Incident f v) : e = f := by
  rcases hve with hl | hr <;> rcases hvf with hl' | hr'
  · exact hP e f he hf (Or.inl (Sum.inl_injective (hl.symm.trans hl')))
  · cases hl.symm.trans hr'
  · cases hr.symm.trans hl'
  · exact hP e f he hf (Or.inr (Sum.inr_injective (hr.symm.trans hr')))

theorem occupiedCorner_edge {N : ℕ} (u : Square N → LocalState) (q : Square N) (c : Corner)
    (hc : Occupies (u q) c) :
    ∃ s, HasSide (u q) s ∧ Incident (s,q) (cornerVertex q c) := by
  obtain ⟨s,⟨hs,hcs⟩,_⟩ := (occupiedCorner_uniqueSide (u q) c).mp hc
  refine ⟨s,hs,?_⟩
  rcases hcs with hl | hr
  · rw [← hl,cornerVertex_left (s,q)]
    exact Or.inl rfl
  · rw [← hr,cornerVertex_right (s,q)]
    exact Or.inr rfl

theorem selectedEdge_corner {N : ℕ} (u : Square N → LocalState) (e : Edge N)
    (he : HasSide (u e.2) e.1) (v : Vertex N) (hv : Incident e v) :
    ∃ c, cornerVertex e.2 c = v ∧ Occupies (u e.2) c := by
  rcases hv with hl | hr
  · exact ⟨leftCorner e.1,(cornerVertex_left e).trans hl.symm,hasSide_occupies_left _ _ he⟩
  · exact ⟨rightCorner e.1,(cornerVertex_right e).trans hr.symm,hasSide_occupies_right _ _ he⟩

/-- A matching has exactly one occupied incident cell corner at a vertex
whenever it covers that vertex. -/
theorem matching_occupiedCorner_unique {N : ℕ} (P : Edge N → Prop)
    (hP : MatchingSelection N P) (u : Square N → LocalState)
    (hu : ∀ e : Edge N, HasSide (u e.2) e.1 ↔ P e)
    (v : Vertex N) (hv : ∃ e, P e ∧ Incident e v) :
    ∃! p : Square N × Corner, cornerVertex p.1 p.2 = v ∧ Occupies (u p.1) p.2 := by
  obtain ⟨e,he,hve⟩ := hv
  obtain ⟨c,hc,hoc⟩ := selectedEdge_corner u e ((hu e).mpr he) v hve
  refine ⟨(e.2,c),⟨hc,hoc⟩,?_⟩
  rintro ⟨q,d⟩ ⟨hd,hod⟩
  obtain ⟨s,hs,hvs⟩ := occupiedCorner_edge u q d hod
  have heq : (s,q) = e := matching_incident_unique P hP ((hu _).mp hs) he
    (by simpa only [hd] using hvs) hve
  have hq : q = e.2 := congrArg Prod.snd heq
  apply Prod.ext hq
  apply cornerVertex_injective e.2
  have hd' : cornerVertex e.2 d = v := by simpa only [hq] using hd
  exact hd'.trans hc.symm

theorem occupiedCorner_implies_selected_incident {N : ℕ} (P : Edge N → Prop)
    (u : Square N → LocalState) (hu : ∀ e : Edge N, HasSide (u e.2) e.1 ↔ P e)
    {q : Square N} {c : Corner} {v : Vertex N}
    (hv : cornerVertex q c = v) (ho : Occupies (u q) c) : ∃ e, P e ∧ Incident e v := by
  obtain ⟨s,hs,hvs⟩ := occupiedCorner_edge u q c ho
  exact ⟨(s,q),(hu _).mp hs,by simpa only [hv] using hvs⟩

end InhomogeneousModels.AztecShuffle
