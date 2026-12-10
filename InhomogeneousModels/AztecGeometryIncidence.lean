module

public import InhomogeneousModels.AztecGeometry
public import InhomogeneousModels.AztecShuffleRelation

/-! Exact cell-corner incidence of the finite medial grid. Interior
vertices are precisely the embedded preceding graph, with two incident
cells; every other vertex has one. No weights or transport assumptions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
instance : Fintype Corner := ⟨{.northEast,.southEast,.southWest,.northWest},
  by intro c; cases c <;> simp⟩
end InhomogeneousModels.AztecShuffle

namespace InhomogeneousModels.AztecGeometry
open AztecShuffle

def cornerVertex {N : ℕ} (q : Square N) : Corner → Vertex N
  | .northEast => .inl (q.1.succ,q.2)
  | .southWest => .inl (q.1.castSucc,q.2)
  | .northWest => .inr (q.1,q.2.castSucc)
  | .southEast => .inr (q.1,q.2.succ)

theorem cornerVertex_injective {N : ℕ} (q : Square N) :
    Function.Injective (cornerVertex q) := by
  intro c d h
  cases c <;> cases d <;> simp_all [cornerVertex,Prod.mk.injEq,Fin.ext_iff]

/-- All incident cell/corner pairs, with no quotient or multiplicity. -/
def incidentCorners (N : ℕ) (v : Vertex N) : Finset (Square N × Corner) :=
  Finset.univ.filter (fun p => cornerVertex p.1 p.2 = v)

theorem incidentCorners_vertical {N : ℕ} (i : Fin (N+1)) (j : Fin N) :
    incidentCorners N (.inl (i,j)) =
      (if hi : 0 < i.val then
        {((⟨i.val-1,by omega⟩,j),Corner.northEast)} else ∅) ∪
      (if hi : i.val < N then
        {((⟨i.val,hi⟩,j),Corner.southWest)} else ∅) := by
  ext p
  have : Nonempty (Square N × Corner) := ⟨p⟩
  rcases p with ⟨⟨x,k⟩,c⟩
  cases c <;> by_cases h0 : 0 < i.val <;> by_cases hN : i.val < N <;>
    simp [incidentCorners,cornerVertex,h0,hN,Prod.mk.injEq,Fin.ext_iff] <;> omega

theorem incidentCorners_horizontal {N : ℕ} (x : Fin N) (k : Fin (N+1)) :
    incidentCorners N (.inr (x,k)) =
      (if hk : 0 < k.val then
        {((x,⟨k.val-1,by omega⟩),Corner.southEast)} else ∅) ∪
      (if hk : k.val < N then
        {((x,⟨k.val,hk⟩),Corner.northWest)} else ∅) := by
  ext p
  have : Nonempty (Square N × Corner) := ⟨p⟩
  rcases p with ⟨⟨y,j⟩,c⟩
  cases c <;> by_cases h0 : 0 < k.val <;> by_cases hN : k.val < N <;>
    simp [incidentCorners,cornerVertex,h0,hN,Prod.mk.injEq,Fin.ext_iff] <;> omega

theorem incidentCorners_card_vertical {N : ℕ} (i : Fin (N+1)) (j : Fin N) :
    (incidentCorners N (.inl (i,j))).card =
      (if 0 < i.val then 1 else 0) + (if i.val < N then 1 else 0) := by
  rw [incidentCorners_vertical]
  by_cases h0 : 0 < i.val <;> by_cases hN : i.val < N <;>
    simp [h0,hN]

theorem incidentCorners_card_horizontal {N : ℕ} (x : Fin N) (k : Fin (N+1)) :
    (incidentCorners N (.inr (x,k))).card =
      (if 0 < k.val then 1 else 0) + (if k.val < N then 1 else 0) := by
  rw [incidentCorners_horizontal]
  by_cases h0 : 0 < k.val <;> by_cases hN : k.val < N <;>
    simp [h0,hN]

theorem in_range_embedVertex_vertical {N : ℕ} (i : Fin (N+2)) (j : Fin (N+1)) :
    Sum.inl (i,j) ∈ Set.range (@embedVertex N) ↔ 0 < i.val ∧ i.val < N+1 := by
  constructor
  · rintro ⟨v,hv⟩
    cases v with
    | inl v => cases hv
    | inr v =>
      have hi := congrArg (fun v => match v with | .inl p => p.1.val | .inr _ => 0) hv
      simp only [embedVertex,Fin.val_succ,Fin.val_castSucc] at hi
      have := v.1.isLt
      omega
  · rintro ⟨h0,hN⟩
    refine ⟨.inr (⟨i.val-1,by omega⟩,j),?_⟩
    simp only [embedVertex,Sum.inl.injEq,Prod.mk.injEq]
    constructor
    · apply Fin.ext; simp; omega
    · trivial

theorem in_range_embedVertex_horizontal {N : ℕ} (x : Fin (N+1)) (k : Fin (N+2)) :
    Sum.inr (x,k) ∈ Set.range (@embedVertex N) ↔ 0 < k.val ∧ k.val < N+1 := by
  constructor
  · rintro ⟨v,hv⟩
    cases v with
    | inr v => cases hv
    | inl v =>
      have hk := congrArg (fun v => match v with | .inr p => p.2.val | .inl _ => 0) hv
      simp only [embedVertex,Fin.val_succ,Fin.val_castSucc] at hk
      have := v.2.isLt
      omega
  · rintro ⟨h0,hN⟩
    refine ⟨.inl (x,⟨k.val-1,by omega⟩),?_⟩
    simp only [embedVertex,Sum.inr.injEq,Prod.mk.injEq]
    constructor
    · trivial
    · apply Fin.ext; simp; omega

theorem incidentCorners_card {N : ℕ} (v : Vertex (N+1)) :
    (incidentCorners (N+1) v).card =
      if v ∈ Set.range (@embedVertex N) then 2 else 1 := by
  cases v with
  | inl v =>
    rcases v with ⟨i,j⟩
    simp only [incidentCorners_card_vertical,in_range_embedVertex_vertical]
    have := i.isLt
    split_ifs <;> omega
  | inr v =>
    rcases v with ⟨x,k⟩
    simp only [incidentCorners_card_horizontal,in_range_embedVertex_horizontal]
    have := k.isLt
    split_ifs <;> omega

theorem card_cornerVertex_fiber {N : ℕ} (v : Vertex (N+1)) :
    Fintype.card {p : Square (N+1) × Corner // cornerVertex p.1 p.2 = v} =
      if v ∈ Set.range (@embedVertex N) then 2 else 1 := by
  rw [Fintype.card_subtype]
  exact incidentCorners_card v

/-- An edge belongs to the embedded old graph exactly when both its
endpoints are interior vertices. This has no matching premise. -/
theorem in_range_embedEdge_iff {N : ℕ} (e : Edge (N+1)) :
    (∃ f : Edge N, embedEdge f = e) ↔
      (Sum.inl (left e) ∈ Set.range (@embedVertex N) ∧
       Sum.inr (right e) ∈ Set.range (@embedVertex N)) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨⟨.inr (right f),embedEdge_right f⟩,⟨.inl (left f),embedEdge_left f⟩⟩
  · rcases e with ⟨s,x,j⟩
    intro h
    cases s with
    | east =>
      simp only [left,right,in_range_embedVertex_vertical,
        in_range_embedVertex_horizontal,Fin.val_succ] at h
      refine ⟨(.west,(⟨x.val,by omega⟩,⟨j.val,by omega⟩)),?_⟩
      simp [embedEdge,Prod.mk.injEq,Fin.ext_iff]
    | west =>
      simp only [left,right,in_range_embedVertex_vertical,
        in_range_embedVertex_horizontal,Fin.val_castSucc] at h
      refine ⟨(.east,(⟨x.val-1,by omega⟩,⟨j.val-1,by omega⟩)),?_⟩
      simp [embedEdge,Prod.mk.injEq,Fin.ext_iff]
      omega
    | north =>
      simp only [left,right,in_range_embedVertex_vertical,
        in_range_embedVertex_horizontal,Fin.val_succ,Fin.val_castSucc] at h
      refine ⟨(.south,(⟨x.val,by omega⟩,⟨j.val-1,by omega⟩)),?_⟩
      simp [embedEdge,Prod.mk.injEq,Fin.ext_iff]
      omega
    | south =>
      simp only [left,right,in_range_embedVertex_vertical,
        in_range_embedVertex_horizontal,Fin.val_succ,Fin.val_castSucc] at h
      refine ⟨(.north,(⟨x.val-1,by omega⟩,⟨j.val,by omega⟩)),?_⟩
      simp [embedEdge,Prod.mk.injEq,Fin.ext_iff]
      omega

end InhomogeneousModels.AztecGeometry
