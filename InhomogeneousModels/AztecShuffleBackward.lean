module

public import InhomogeneousModels.AztecShuffleReconstruction

/-! Reverse graph reconstruction. Zero occupied corners on the boundary
force every surviving edge into the embedded preceding Aztec graph. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def OldCornerProfile (N : ℕ) (u : Square (N+1) → LocalState) : Prop :=
  ∀ v : Vertex (N+1), (occupiedCorners u v).card =
    if v ∈ Set.range (@embedVertex N) then 1 else 0

theorem selected_incident_interior {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) (e : Edge (N+1)) (he : Selected u e)
    (v : Vertex (N+1)) (hv : Incident e v) : v ∈ Set.range (@embedVertex N) := by
  obtain ⟨c,hc,hoc⟩ := selectedEdge_corner u e he v hv
  have hp : (e.2,c) ∈ occupiedCorners u v := (mem_occupiedCorners u v _).mpr ⟨hc,hoc⟩
  have hpos := Finset.card_pos.mpr ⟨_,hp⟩
  rw [hu v] at hpos
  split_ifs at hpos with h
  · exact h
  · omega

theorem selected_embedEdge_preimage {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) (e : Edge (N+1)) (he : Selected u e) :
    ∃ f : Edge N, embedEdge f = e := by
  apply (in_range_embedEdge_iff e).mpr
  exact ⟨selected_incident_interior u hu e he _ (Or.inl rfl),
    selected_incident_interior u hu e he _ (Or.inr rfl)⟩

theorem embedEdge_incident_iff {N : ℕ} (e : Edge N) (v : Vertex N) :
    Incident (embedEdge e) (embedVertex v) ↔ Incident e v := by
  constructor
  · rintro (hl|hr)
    · right
      apply embedVertex_injective N
      exact hl.trans (embedEdge_right e).symm
    · left
      apply embedVertex_injective N
      exact hr.trans (embedEdge_left e).symm
  · exact embedEdge_incident

def PulledSelection {N : ℕ} (u : Square (N+1) → LocalState) (e : Edge N) : Prop :=
  Selected u (embedEdge e)

theorem pulledSelection_matching {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) : MatchingSelection N (PulledSelection u) := by
  have hM := selection_matching_of_corner_counts u (fun v => by rw [hu v]; split_ifs <;> omega)
  intro e f he hf h
  apply embedEdge_injective N
  apply hM (embedEdge e) (embedEdge f) he hf
  rcases h with hl | hr
  · right
    apply Sum.inr_injective
    rw [← embedEdge_left,← embedEdge_left,hl]
  · left
    apply Sum.inl_injective
    rw [← embedEdge_right,← embedEdge_right,hr]

theorem pulledSelection_incident_exists {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) (v : Vertex N) :
    ∃ e : Edge N, PulledSelection u e ∧ Incident e v := by
  have hinside : embedVertex v ∈ Set.range (@embedVertex N) := ⟨v,rfl⟩
  obtain ⟨e,he,hve⟩ := selected_incident_of_corner_positive u (embedVertex v)
    (by rw [hu,if_pos hinside]; norm_num)
  obtain ⟨f,hf⟩ := selected_embedEdge_preimage u hu e he
  exact ⟨f,by simpa only [PulledSelection,hf] using he,
    (embedEdge_incident_iff f v).mp (by simpa only [hf] using hve)⟩

theorem pulledSelection_coversLeft {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) : CoversLeft (PulledSelection u) := by
  intro v
  obtain ⟨e,he,hv⟩ := pulledSelection_incident_exists u hu (.inl v)
  refine ⟨e,he,?_⟩
  rcases hv with hl | hr
  · exact Sum.inl_injective hl.symm
  · cases hr

theorem pulledSelection_coversRight {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) : CoversRight (PulledSelection u) := by
  intro v
  obtain ⟨e,he,hv⟩ := pulledSelection_incident_exists u hu (.inr v)
  refine ⟨e,he,?_⟩
  rcases hv with hl | hr
  · cases hl
  · exact Sum.inr_injective hr.symm

def oldCoverOfCornerProfile {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) : DimerCover N :=
  coverOfSelection (PulledSelection u) (pulledSelection_matching u hu)
    (pulledSelection_coversLeft u hu) (pulledSelection_coversRight u hu)

theorem oldCoverOfCornerProfile_encoding {N : ℕ} (u : Square (N+1) → LocalState)
    (hu : OldCornerProfile N u) : oldEncoding (oldCoverOfCornerProfile u hu) = u := by
  have hm (e : Edge (N+1)) : EmbeddedOccupied (oldCoverOfCornerProfile u hu) e ↔ Selected u e := by
    constructor
    · rintro ⟨f,hf,hfe⟩
      have hp := (coverOfSelection_occupied (PulledSelection u) _ _ _ f).mp hf
      simpa only [PulledSelection,hfe] using hp
    · intro he
      obtain ⟨f,hf⟩ := selected_embedEdge_preimage u hu e he
      refine ⟨f,(coverOfSelection_occupied (PulledSelection u) _ _ _ f).mpr ?_,hf⟩
      simpa only [PulledSelection,hf] using he
  funext q
  unfold oldEncoding
  have he : (fun s => EmbeddedOccupied (oldCoverOfCornerProfile u hu) (s,q)) = HasSide (u q) := by
    funext s
    exact propext (hm (s,q))
  rw [he,stateOf_hasSide]

theorem backward_closure (N : ℕ) (e : DimerCover (N+1)) (u : Square (N+1) → LocalState)
    (h : ∀ q, Related (u q) (newEncoding e q)) : ∃ d : DimerCover N, oldEncoding d = u :=
  ⟨oldCoverOfCornerProfile u (backward_corner_card e u h),oldCoverOfCornerProfile_encoding u _⟩

end InhomogeneousModels.AztecShuffle
