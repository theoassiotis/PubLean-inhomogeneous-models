module

public import InhomogeneousModels.AztecShuffleCorners

/-! Exact occupied-corner counts under the local shuffle relation. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def occupiedCorners {N : ℕ} (u : Square N → LocalState) (v : Vertex N) : Finset (Square N × Corner) :=
  (incidentCorners N v).filter (fun p => Occupies (u p.1) p.2)

@[simp] theorem mem_occupiedCorners {N : ℕ} (u : Square N → LocalState) (v : Vertex N)
    (p : Square N × Corner) : p ∈ occupiedCorners u v ↔
      cornerVertex p.1 p.2 = v ∧ Occupies (u p.1) p.2 := by
  simp [occupiedCorners,incidentCorners]

theorem occupiedCorners_card_matching {N : ℕ} (P : Edge N → Prop)
    (hP : MatchingSelection N P) (u : Square N → LocalState)
    (hu : ∀ e : Edge N, HasSide (u e.2) e.1 ↔ P e) (v : Vertex N) :
    (occupiedCorners u v).card = if ∃ e, P e ∧ Incident e v then 1 else 0 := by
  by_cases hv : ∃ e, P e ∧ Incident e v
  · rw [if_pos hv]
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simpa only [mem_occupiedCorners] using matching_occupiedCorner_unique P hP u hu v hv
  · rw [if_neg hv,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rw [mem_occupiedCorners] at hp
    exact hv (occupiedCorner_implies_selected_incident P u hu hp.1 hp.2)

theorem occupied_incident_exists {N : ℕ} (d : DimerCover N) (v : Vertex N) :
    ∃ e, Occupied d e ∧ Incident e v := by
  cases v with
  | inl v =>
    refine ⟨coverEdge d v,?_,Or.inl (congrArg Sum.inl (coverEdge_left d v).symm)⟩
    rw [Occupied,coverEdge_left,coverEdge_right]
  | inr v =>
    refine ⟨coverEdge d (d.val.symm v),?_,Or.inr ?_⟩
    · rw [Occupied,coverEdge_left,coverEdge_right]
    · rw [coverEdge_right,d.val.apply_symm_apply]

theorem embeddedOccupied_incident_iff {N : ℕ} (d : DimerCover N) (v : Vertex (N+1)) :
    (∃ e, EmbeddedOccupied d e ∧ Incident e v) ↔ v ∈ Set.range (@embedVertex N) := by
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hv⟩
    rcases hv with hl | hr
    · exact ⟨.inr (right e),(embedEdge_right e).trans hl.symm⟩
    · exact ⟨.inl (left e),(embedEdge_left e).trans hr.symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨e,he,hv⟩ := occupied_incident_exists d u
    exact ⟨embedEdge e,⟨e,he,rfl⟩,embedEdge_incident hv⟩

theorem newEncoding_corner_card {N : ℕ} (d : DimerCover N) (v : Vertex N) :
    (occupiedCorners (newEncoding d) v).card = 1 := by
  rw [occupiedCorners_card_matching (Occupied d) (occupied_matching d) (newEncoding d)
    (fun e => newEncoding_hasSide d e.2 e.1),if_pos (occupied_incident_exists d v)]

theorem oldEncoding_corner_card {N : ℕ} (d : DimerCover N) (v : Vertex (N+1)) :
    (occupiedCorners (oldEncoding d) v).card =
      if v ∈ Set.range (@embedVertex N) then 1 else 0 := by
  rw [occupiedCorners_card_matching (EmbeddedOccupied d) (embeddedOccupied_matching d)
    (oldEncoding d) (fun e => oldEncoding_hasSide d e.2 e.1)]
  simp only [embeddedOccupied_incident_iff]

theorem related_corner_card_sum {N : ℕ} (u v : Square N → LocalState)
    (h : ∀ q, Related (u q) (v q)) (z : Vertex N) :
    (occupiedCorners u z).card + (occupiedCorners v z).card = (incidentCorners N z).card := by
  have he : occupiedCorners v z = (incidentCorners N z).filter
      (fun p => ¬ Occupies (u p.1) p.2) := by
    ext p
    simp only [occupiedCorners,Finset.mem_filter,related_occupies_complement (h p.1)]
  rw [he]
  exact Finset.card_filter_add_card_filter_not _

theorem forward_corner_card {N : ℕ} (d : DimerCover N) (u : Square (N+1) → LocalState)
    (h : ∀ q, Related (oldEncoding d q) (u q)) (v : Vertex (N+1)) :
    (occupiedCorners u v).card = 1 := by
  have hh := related_corner_card_sum (oldEncoding d) u h v
  rw [oldEncoding_corner_card,incidentCorners_card] at hh
  split_ifs at hh <;> omega

theorem backward_corner_card {N : ℕ} (e : DimerCover (N+1)) (u : Square (N+1) → LocalState)
    (h : ∀ q, Related (u q) (newEncoding e q)) (v : Vertex (N+1)) :
    (occupiedCorners u v).card = if v ∈ Set.range (@embedVertex N) then 1 else 0 := by
  have hh := related_corner_card_sum u (newEncoding e) h v
  rw [newEncoding_corner_card,incidentCorners_card] at hh
  split_ifs at hh ⊢ <;> omega

end InhomogeneousModels.AztecShuffle
