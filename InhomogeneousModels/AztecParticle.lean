module

public import InhomogeneousModels.AztecGeometry
public import InhomogeneousModels.Dynamics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Sort

/-! The source particle coordinates of an actual Aztec dimer cover: one
particle per cell occupied on its south or east side. Printed level `n` is
the internal index `j=n-1`. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

/-- Literal edge occupancy in the perfect matching. -/
def Occupied {N : ℕ} (d : DimerCover N) (e : Edge N) : Prop :=
  d.val (left e) = right e

/-- The particle selection in §12.1: a south or east dimer in the cell. -/
def Selected {N : ℕ} (d : DimerCover N) (q : Square N) : Prop :=
  Occupied d (.south, q) ∨ Occupied d (.east, q)

def rowCells {N : ℕ} (d : DimerCover N) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => Selected d (x, j))

theorem south_east_exclusive {N : ℕ} (d : DimerCover N) (q : Square N) :
    ¬ (Occupied d (.south,q) ∧ Occupied d (.east,q)) := by
  rintro ⟨hs,he⟩
  have h := d.val.injective (hs.trans he.symm)
  have hx := congrArg (fun v : Vertical N => v.1.val) h
  simp only [left, Fin.val_castSucc, Fin.val_succ] at hx
  omega

/-- A matching edge stays in the current layer or crosses to the next one. -/
theorem matched_levels {N : ℕ} (d : DimerCover N) (v : Vertical N) :
    (d.val v).2.val = v.2.val ∨ (d.val v).2.val = v.2.val + 1 := by
  obtain ⟨⟨s,x,j⟩,hv,hh⟩ := d.property v
  rw [← hh, ← hv]
  cases s <;> simp [left,right]

private def lowerVertical {N : ℕ} (j : Fin N) : Finset (Vertical N) :=
  Finset.univ.filter (fun v => v.2 ≤ j)

private def lowerHorizontal {N : ℕ} (j : Fin N) : Finset (Horizontal N) :=
  Finset.univ.filter (fun h => h.2.val ≤ j.val)

private def internal {N : ℕ} (d : DimerCover N) (j : Fin N) : Finset (Vertical N) :=
  Finset.univ.filter (fun v => (d.val v).2.val ≤ j.val)

private def crossing {N : ℕ} (d : DimerCover N) (j : Fin N) : Finset (Vertical N) :=
  lowerVertical j \ internal d j

private theorem lowerVertical_card {N : ℕ} (j : Fin N) :
    (lowerVertical j).card = (N+1)*(j.val+1) := by
  have h : lowerVertical j = Finset.univ ×ˢ Finset.Iic j := by
    ext v
    simp [lowerVertical]
  rw [h,Finset.card_product]
  simp [Fin.card_Iic]

private theorem lowerHorizontal_card {N : ℕ} (j : Fin N) :
    (lowerHorizontal j).card = N*(j.val+1) := by
  have h : lowerHorizontal j = Finset.univ ×ˢ Finset.Iic j.castSucc := by
    ext v
    simp [lowerHorizontal,Fin.le_iff_val_le_val]
  rw [h,Finset.card_product]
  simp [Fin.card_Iic]

private theorem internal_card {N : ℕ} (d : DimerCover N) (j : Fin N) :
    (internal d j).card = N*(j.val+1) := by
  rw [← lowerHorizontal_card j]
  apply Finset.card_bijective d.val d.val.bijective
  intro v
  simp [internal,lowerHorizontal]

private theorem internal_subset {N : ℕ} (d : DimerCover N) (j : Fin N) :
    internal d j ⊆ lowerVertical j := by
  intro v hv
  have hv' : (d.val v).2.val ≤ j.val := (Finset.mem_filter.mp hv).2
  have he := matched_levels d v
  simp only [lowerVertical,Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_iff_val_le_val]
  omega

private theorem crossing_card {N : ℕ} (d : DimerCover N) (j : Fin N) :
    (crossing d j).card = j.val+1 := by
  rw [crossing,Finset.card_sdiff_of_subset (internal_subset d j),
    lowerVertical_card,internal_card]
  simp [Nat.add_mul]

private theorem mem_crossing {N : ℕ} (d : DimerCover N) (j : Fin N) (v : Vertical N) :
    v ∈ crossing d j ↔ v.2 = j ∧ (d.val v).2 = j.succ := by
  have he := matched_levels d v
  simp only [crossing,lowerVertical,internal,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_univ,true_and,Fin.le_iff_val_le_val,Fin.ext_iff,Fin.val_succ]
  omega

theorem selected_iff_inverse_level {N : ℕ} (d : DimerCover N)
    (x j : Fin N) :
    Selected d (x,j) ↔ (d.val.symm (x,j.succ)).2 = j := by
  constructor
  · intro h
    rcases h with hs | he
    · have hh : d.val (x.castSucc,j) = (x,j.succ) := hs
      rw [← hh,Equiv.symm_apply_apply]
    · have hh : d.val (x.succ,j) = (x,j.succ) := he
      rw [← hh,Equiv.symm_apply_apply]
  · intro h
    obtain ⟨⟨s,y,k⟩,hv,hh⟩ := d.property (d.val.symm (x,j.succ))
    have hr : right (s,(y,k)) = (x,j.succ) := hh.trans (d.val.apply_symm_apply _)
    have hl : (left (s,(y,k))).2 = j := (congrArg Prod.snd hv).trans h
    cases s with
    | east =>
      have hx : y = x := congrArg Prod.fst hr
      have hj : k = j := hl
      subst y k
      exact Or.inr (by unfold Occupied; rw [hv,Equiv.apply_symm_apply]; rfl)
    | south =>
      have hx : y = x := congrArg Prod.fst hr
      have hj : k = j := hl
      subst y k
      exact Or.inl (by unfold Occupied; rw [hv,Equiv.apply_symm_apply]; rfl)
    | west =>
      have hh' := congrArg (fun h : Horizontal N => h.2.val) hr
      have hl' := congrArg Fin.val hl
      simp only [right,left,Fin.val_castSucc,Fin.val_succ] at hh' hl'
      omega
    | north =>
      have hh' := congrArg (fun h : Horizontal N => h.2.val) hr
      have hl' := congrArg Fin.val hl
      simp only [right,left,Fin.val_castSucc,Fin.val_succ] at hh' hl'
      omega

/-- The exact combinatorial cardinality asserted in §12.1: printed level
`n=j+1` contains exactly `n` selected south/east cells. -/
theorem rowCells_card {N : ℕ} (d : DimerCover N) (j : Fin N) :
    (rowCells d j).card = j.val+1 := by
  rw [← crossing_card d j]
  apply Finset.card_bij (fun x _ => d.val.symm (x,j.succ))
  · intro x hx
    rw [mem_crossing]
    exact ⟨(selected_iff_inverse_level d x j).mp (Finset.mem_filter.mp hx).2,
      by rw [Equiv.apply_symm_apply]⟩
  · intro x hx y hy hxy
    have h := congrArg (fun v => (d.val v).1) hxy
    simpa using h
  · intro v hv
    have he := (mem_crossing d j v).mp hv
    refine ⟨(d.val v).1, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (selected_iff_inverse_level _ _ _).mpr ?_⟩
      have hp : ((d.val v).1,j.succ) = d.val v := Prod.ext rfl he.2.symm
      rw [hp,Equiv.symm_apply_apply]
      exact he.1
    · have hp : ((d.val v).1,j.succ) = d.val v := Prod.ext rfl he.2.symm
      rw [hp,Equiv.symm_apply_apply]

/-- Increasing enumeration of the selected cells, in the source space
coordinate rather than physical Cartesian coordinates. -/
def rowEmbedding {N : ℕ} (d : DimerCover N) (j : Fin N) :
    Fin (j.val+1) ↪o Fin N :=
  (rowCells d j).orderEmbOfFin (rowCells_card d j)

def particleRow {N : ℕ} (d : DimerCover N) (j : Fin N) : W (j.val+1) :=
  ⟨fun i => (rowEmbedding d j i).val,
    fun _ _ h => (rowEmbedding d j).strictMono h⟩

def particleRaw {N : ℕ} (d : DimerCover N) : RawArray N :=
  fun j => (particleRow d j).val

theorem particleRow_lt {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) :
    (particleRow d j).val i < N :=
  (rowEmbedding d j i).isLt

theorem particleRow_selected {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1)) : Selected d (rowEmbedding d j i,j) := by
  exact (Finset.mem_filter.mp ((rowCells d j).orderEmbOfFin_mem (rowCells_card d j) i)).2

/-- The increasing enumeration retains exactly the source selected cells. -/
theorem selected_iff_particleRow {N : ℕ} (d : DimerCover N) (x j : Fin N) :
    Selected d (x,j) ↔ ∃ i : Fin (j.val+1), (particleRow d j).val i = x.val := by
  have hr := (rowCells d j).range_orderEmbOfFin (rowCells_card d j)
  have he : Selected d (x,j) ↔ x ∈ Set.range (rowEmbedding d j) := by
    rw [show Set.range (rowEmbedding d j) = (rowCells d j : Set (Fin N)) from hr]
    simp [rowCells]
  rw [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Fin.val hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Fin.ext hi⟩

/-- A newly born top level is deterministically packed, independently of
all dimer weights and choices. This is the initial condition in (127). -/
theorem particleRow_top_eq_packed {N : ℕ} (d : DimerCover (N+1)) :
    particleRow d (Fin.last N) = packedRow (N+1) := by
  have hall : rowCells d (Fin.last N) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using rowCells_card d (Fin.last N)
  have he := Finset.orderEmbOfFin_unique (rowCells_card d (Fin.last N))
    (f := fun i : Fin (N+1) => i) (fun i => by rw [hall]; exact Finset.mem_univ i)
    (fun _ _ h => h)
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i).symm

end InhomogeneousModels.AztecParticle
