module

public import InhomogeneousModels.AztecShuffleCornerCounts

/-! Actual matching reconstruction from the exact occupied-corner counts. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def Selected {N : ℕ} (u : Square N → LocalState) (e : Edge N) : Prop := HasSide (u e.2) e.1

theorem sideCorner_of_incident {N : ℕ} (q : Square N) (c : Corner) (s : Side)
    (h : Incident (s,q) (cornerVertex q c)) : leftCorner s = c ∨ rightCorner s = c := by
  rcases h with hl | hr
  · left
    apply cornerVertex_injective q
    exact (cornerVertex_left (s,q)).trans hl.symm
  · right
    apply cornerVertex_injective q
    exact (cornerVertex_right (s,q)).trans hr.symm

theorem selection_matching_of_corner_counts {N : ℕ} (u : Square N → LocalState)
    (hu : ∀ v, (occupiedCorners u v).card ≤ 1) : MatchingSelection N (Selected u) := by
  intro e f he hf hef
  have hv : ∃ v : Vertex N, Incident e v ∧ Incident f v := by
    rcases hef with hl | hr
    · exact ⟨.inl (left e),Or.inl rfl,Or.inl (congrArg Sum.inl hl)⟩
    · exact ⟨.inr (right e),Or.inr rfl,Or.inr (congrArg Sum.inr hr)⟩
  obtain ⟨v,hve,hvf⟩ := hv
  obtain ⟨c,hc,hoc⟩ := selectedEdge_corner u e he v hve
  obtain ⟨d,hd,hod⟩ := selectedEdge_corner u f hf v hvf
  have hp := Finset.card_le_one.mp (hu v) (e.2,c)
    ((mem_occupiedCorners u v _).mpr ⟨hc,hoc⟩) (f.2,d)
    ((mem_occupiedCorners u v _).mpr ⟨hd,hod⟩)
  rcases e with ⟨s,q⟩
  rcases f with ⟨t,r⟩
  obtain ⟨hq,hcd⟩ := Prod.mk.inj hp
  cases hq
  cases hcd
  obtain ⟨a,ha,hunique⟩ := (occupiedCorner_uniqueSide (u q) c).mp hoc
  have hs := sideCorner_of_incident q c s (by simpa only [hc] using hve)
  have ht := sideCorner_of_incident q c t (by simpa only [hc] using hvf)
  exact Prod.ext ((hunique s ⟨he,hs⟩).trans (hunique t ⟨hf,ht⟩).symm) rfl

theorem selected_incident_of_corner_positive {N : ℕ} (u : Square N → LocalState)
    (v : Vertex N) (hv : 0 < (occupiedCorners u v).card) : ∃ e, Selected u e ∧ Incident e v := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hv
  rw [mem_occupiedCorners] at hp
  exact occupiedCorner_implies_selected_incident (Selected u) u (fun _ => Iff.rfl) hp.1 hp.2

theorem selection_coversLeft_of_corner_counts {N : ℕ} (u : Square N → LocalState)
    (hu : ∀ v, (occupiedCorners u v).card = 1) : CoversLeft (Selected u) := by
  intro v
  obtain ⟨e,he,hv⟩ := selected_incident_of_corner_positive u (.inl v) (by rw [hu]; norm_num)
  refine ⟨e,he,?_⟩
  rcases hv with hl | hr
  · exact Sum.inl_injective hl.symm
  · cases hr

theorem selection_coversRight_of_corner_counts {N : ℕ} (u : Square N → LocalState)
    (hu : ∀ v, (occupiedCorners u v).card = 1) : CoversRight (Selected u) := by
  intro v
  obtain ⟨e,he,hv⟩ := selected_incident_of_corner_positive u (.inr v) (by rw [hu]; norm_num)
  refine ⟨e,he,?_⟩
  rcases hv with hl | hr
  · cases hl
  · exact Sum.inr_injective hr.symm

def coverOfCornerCounts {N : ℕ} (u : Square N → LocalState)
    (hu : ∀ v, (occupiedCorners u v).card = 1) : DimerCover N :=
  coverOfSelection (Selected u) (selection_matching_of_corner_counts u (fun v => (hu v).le))
    (selection_coversLeft_of_corner_counts u hu) (selection_coversRight_of_corner_counts u hu)

theorem coverOfCornerCounts_encoding {N : ℕ} (u : Square N → LocalState)
    (hu : ∀ v, (occupiedCorners u v).card = 1) : newEncoding (coverOfCornerCounts u hu) = u := by
  funext q
  unfold newEncoding
  have he : (fun s => Occupied (coverOfCornerCounts u hu) (s,q)) = HasSide (u q) := by
    funext s
    apply propext
    exact coverOfSelection_occupied (Selected u) _ _ _ (s,q)
  rw [he,stateOf_hasSide]

theorem forward_closure (N : ℕ) (d : DimerCover N) (u : Square (N+1) → LocalState)
    (h : ∀ q, Related (oldEncoding d q) (u q)) :
    ∃ e : DimerCover (N+1), newEncoding e = u :=
  ⟨coverOfCornerCounts u (forward_corner_card d u h),coverOfCornerCounts_encoding u _⟩

end InhomogeneousModels.AztecShuffle
