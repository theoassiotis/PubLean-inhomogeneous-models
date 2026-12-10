module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-! Explicit medial-grid realization used to check Figures 18,22,23 of
arXiv:2310.18055v2. The geometric convention is stated, not inferred:
the square with source coordinates `(x,n)` has physical center
`(x+n,x-n)`. Thus increasing x points northeast and increasing n
points southeast. Every theorem below is an exact statement about this concrete carrier. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace InhomogeneousModels.AztecGeometry

inductive Side | east | west | north | south
  deriving DecidableEq, Repr

instance : Fintype Side := ⟨{.east,.west,.north,.south}, by intro s; cases s <;> simp⟩

/-- Internal second index j is printed level n=j+1. -/
abbrev Square (N : ℕ) := Fin N × Fin N
abbrev Edge (N : ℕ) := Side × Square N

abbrev Vertical (N : ℕ) := Fin (N+1) × Fin N
abbrev Horizontal (N : ℕ) := Fin N × Fin (N+1)
abbrev Vertex (N : ℕ) := Vertical N ⊕ Horizontal N

/-- Doubled physical coordinates avoid half-integer corners. -/
def center {N : ℕ} (q : Square N) : ℤ × ℤ :=
  (2*((q.1.val : ℤ)+q.2.val+1), 2*((q.1.val : ℤ)-q.2.val-1))

def position {N : ℕ} : Vertex N → ℤ × ℤ
  | .inl (i,j) => (2*(i.val : ℤ)+2*j.val+1, 2*(i.val : ℤ)-2*j.val-3)
  | .inr (x,k) => (2*(x.val : ℤ)+2*k.val+1, 2*(x.val : ℤ)-2*k.val-1)

def left {N : ℕ} (e : Edge N) : Vertical N :=
  match e.1 with
  | .east | .north => (e.2.1.succ,e.2.2)
  | .west | .south => (e.2.1.castSucc,e.2.2)

def right {N : ℕ} (e : Edge N) : Horizontal N :=
  match e.1 with
  | .east | .south => (e.2.1,e.2.2.succ)
  | .west | .north => (e.2.1,e.2.2.castSucc)

def Incident {N : ℕ} (e : Edge N) (v : Vertex N) : Prop :=
  v = .inl (left e) ∨ v = .inr (right e)

theorem position_injective (N : ℕ) : Function.Injective (@position N) := by
  intro u v h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      apply congrArg Sum.inl
      apply Prod.ext <;> apply Fin.ext <;> simp only [position] at hx hy <;> omega
    | inr v => simp only [position] at hx hy; omega
  | inr u =>
    cases v with
    | inl v => simp only [position] at hx hy; omega
    | inr v =>
      apply congrArg Sum.inr
      apply Prod.ext <;> apply Fin.ext <;> simp only [position] at hx hy <;> omega

/-- The four printed side names agree with physical east/west/north/south
for the stated coordinate convention. The endpoints may be reversed. -/
theorem side_positions {N : ℕ} (q : Square N) :
    (position (.inl (left (.east,q))), position (.inr (right (.east,q)))) =
      (((center q).1+1,(center q).2+1), ((center q).1+1,(center q).2-1)) ∧
    (position (.inl (left (.west,q))), position (.inr (right (.west,q)))) =
      (((center q).1-1,(center q).2-1), ((center q).1-1,(center q).2+1)) ∧
    (position (.inl (left (.north,q))), position (.inr (right (.north,q)))) =
      (((center q).1+1,(center q).2+1), ((center q).1-1,(center q).2+1)) ∧
    (position (.inl (left (.south,q))), position (.inr (right (.south,q)))) =
      (((center q).1-1,(center q).2-1), ((center q).1+1,(center q).2-1)) := by
  simp only [position, left, right, center, Fin.val_succ, Fin.val_castSucc]
  constructor
  · ext <;> simp <;> omega
  constructor
  · ext <;> simp <;> omega
  constructor <;> ext <;> simp <;> omega

/-- The old graph translates one physical lattice step to the right
(two in doubled coordinates) inside the next graph. -/
def embedVertex {N : ℕ} : Vertex N → Vertex (N+1)
  | .inl (i,j) => .inr (i,j.castSucc.succ)
  | .inr (x,k) => .inl (x.castSucc.succ,k)

theorem embedVertex_position {N : ℕ} (v : Vertex N) :
    position (embedVertex v) = ((position v).1+2,(position v).2) := by
  cases v <;> simp only [embedVertex, position, Fin.val_succ, Fin.val_castSucc]
  all_goals ext <;> simp <;> omega

theorem embedVertex_injective (N : ℕ) : Function.Injective (@embedVertex N) := by
  intro u v h
  apply position_injective N
  have hp := congrArg position h
  rw [embedVertex_position,embedVertex_position] at hp
  obtain ⟨hx,hy⟩ := Prod.mk.inj hp
  exact Prod.ext (add_right_cancel hx) hy

/-- Literal placement equations forced by this physical embedding:
old E→new W(x+1,n+1), W→E(x,n), N→S(x+1,n), S→N(x,n+1). -/
def embedEdge {N : ℕ} (e : Edge N) : Edge (N+1) :=
  match e.1 with
  | .east => (.west,(e.2.1.succ,e.2.2.succ))
  | .west => (.east,(e.2.1.castSucc,e.2.2.castSucc))
  | .north => (.south,(e.2.1.succ,e.2.2.castSucc))
  | .south => (.north,(e.2.1.castSucc,e.2.2.succ))

theorem embedEdge_left {N : ℕ} (e : Edge N) :
    embedVertex (.inl (left e)) = .inr (right (embedEdge e)) := by
  rcases e with ⟨s,x,j⟩
  cases s <;> rfl

theorem embedEdge_right {N : ℕ} (e : Edge N) :
    embedVertex (.inr (right e)) = .inl (left (embedEdge e)) := by
  rcases e with ⟨s,x,j⟩
  cases s <;> rfl

theorem embedEdge_incident {N : ℕ} {e : Edge N} {v : Vertex N} (h : Incident e v) :
    Incident (embedEdge e) (embedVertex v) := by
  rcases h with rfl | rfl
  · exact Or.inr (embedEdge_left e)
  · exact Or.inl (embedEdge_right e)

theorem edge_endpoints_injective (N : ℕ) :
    Function.Injective (fun e : Edge N => (left e,right e)) := by
  rintro ⟨s,x,j⟩ ⟨t,y,k⟩ h
  cases s <;> cases t <;> simp only [left,right] at h
  all_goals
    have hx := congrArg (fun p : Vertical N × Horizontal N => p.2.1.val) h
    have hj := congrArg (fun p : Vertical N × Horizontal N => p.1.2.val) h
    have hv := congrArg (fun p : Vertical N × Horizontal N => p.1.1.val) h
    have hh := congrArg (fun p : Vertical N × Horizontal N => p.2.2.val) h
    simp only [Fin.val_succ,Fin.val_castSucc] at hx hj hv hh
    first
    | exact congrArg (fun q : Square N => (_,q)) (Prod.ext (Fin.ext hx) (Fin.ext hj))
    | exfalso; omega

/-- A dimer covering is literally a bijective matching of the two color
classes whose every matched pair is one of the four source-labeled edges. -/
def DimerCover (N : ℕ) :=
  {σ : Vertical N ≃ Horizontal N // ∀ v, ∃ e : Edge N, left e = v ∧ right e = σ v}

instance (N : ℕ) : Fintype (DimerCover N) := by
  classical
  unfold DimerCover
  infer_instance

end InhomogeneousModels.AztecGeometry
