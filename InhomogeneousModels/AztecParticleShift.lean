module

public import InhomogeneousModels.AztecParticle

/-! The deterministic selected-edge displacement in an Aztec shuffle.
The vertical endpoint of an old selected edge is at space `x+1` for an
east edge and at `x` for a south edge. The next particle row is registered
by these endpoint positions, independently of newly created pair choices. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

def eastBit {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) : ℕ :=
  if Occupied d (.east,(rowEmbedding d j i,j)) then 1 else 0

def shiftedCoordinate {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) : ℕ :=
  (particleRow d j).val i + eastBit d j i

theorem eastBit_le_one {N : ℕ} (d : DimerCover N) (j : Fin N) (i : Fin (j.val+1)) :
    eastBit d j i ≤ 1 := by unfold eastBit; split_ifs <;> omega

theorem shiftedCoordinate_bounds {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1)) :
    (particleRow d j).val i ≤ shiftedCoordinate d j i ∧
      shiftedCoordinate d j i ≤ (particleRow d j).val i + 1 := by
  have h := eastBit_le_one d j i
  dsimp [shiftedCoordinate]
  omega

theorem shiftedCoordinate_lt {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1)) : shiftedCoordinate d j i < N+1 := by
  have hb := (shiftedCoordinate_bounds d j i).2
  have hx := particleRow_lt d j i
  omega

/-- The shifted coordinate is literally the old selected dimer's vertical
endpoint; its matched horizontal endpoint retains the old cell's x. -/
theorem shifted_source_match {N : ℕ} (d : DimerCover N) (j : Fin N)
    (i : Fin (j.val+1)) :
    d.val (⟨shiftedCoordinate d j i, shiftedCoordinate_lt d j i⟩,j) =
      (rowEmbedding d j i,j.succ) := by
  have hs := particleRow_selected d j i
  by_cases he : Occupied d (.east,(rowEmbedding d j i,j))
  · have hp : (⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ : Fin (N+1)) =
        (rowEmbedding d j i).succ := by
      apply Fin.ext
      simp [shiftedCoordinate,particleRow,eastBit,he]
    rw [hp]
    exact he
  · have hs' : Occupied d (.south,(rowEmbedding d j i,j)) := hs.resolve_right he
    have hp : (⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ : Fin (N+1)) =
        (rowEmbedding d j i).castSucc := by
      apply Fin.ext
      simp [shiftedCoordinate,particleRow,eastBit,he]
    rw [hp]
    exact hs'

theorem shiftedCoordinate_strictMono {N : ℕ} (d : DimerCover N) (j : Fin N) :
    StrictMono (shiftedCoordinate d j) := by
  intro i k hik
  have hx := (particleRow d j).property hik
  have hi := shiftedCoordinate_bounds d j i
  have hk := shiftedCoordinate_bounds d j k
  have hne : shiftedCoordinate d j i ≠ shiftedCoordinate d j k := by
    intro he
    have hp : (⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ : Fin (N+1)) =
        ⟨shiftedCoordinate d j k,shiftedCoordinate_lt d j k⟩ := Fin.ext he
    have hh := shifted_source_match d j i
    rw [hp,shifted_source_match d j k] at hh
    have he' := congrArg (fun h : Horizontal N => h.1.val) hh
    change (particleRow d j).val k = (particleRow d j).val i at he'
    omega
  omega

def shiftedRow {N : ℕ} (d : DimerCover N) (j : Fin N) : W (j.val+1) :=
  ⟨shiftedCoordinate d j,shiftedCoordinate_strictMono d j⟩

/-- All upward matched endpoints are exactly the shifted selected row. -/
theorem matched_up_iff_shiftedRow {N : ℕ} (d : DimerCover N) (j : Fin N)
    (x : Fin (N+1)) :
    (d.val (x,j)).2 = j.succ ↔
      ∃ i : Fin (j.val+1), (shiftedRow d j).val i = x.val := by
  constructor
  · intro h
    let q : Fin N := (d.val (x,j)).1
    have hr : d.val (x,j) = (q,j.succ) := Prod.ext rfl h
    have hs : Selected d (q,j) := by
      apply (selected_iff_particleRow d q j).mpr
      have hc : (d.val.symm (q,j.succ)).2 = j := by rw [← hr,Equiv.symm_apply_apply]
      have hsel : Selected d (q,j) := by
        obtain ⟨⟨s,y,k⟩,hv,hh⟩ := d.property (x,j)
        have hh' : right (s,(y,k)) = (q,j.succ) := hh.trans hr
        have hv' : (left (s,(y,k))).2 = j := congrArg Prod.snd hv
        cases s with
        | east =>
          have hx : y = q := congrArg Prod.fst hh'
          have hk : k = j := hv'
          subst y k
          exact Or.inr (by unfold Occupied; rw [hv,hr]; rfl)
        | south =>
          have hx : y = q := congrArg Prod.fst hh'
          have hk : k = j := hv'
          subst y k
          exact Or.inl (by unfold Occupied; rw [hv,hr]; rfl)
        | west =>
          have ht := congrArg (fun p : Horizontal N => p.2.val) hh'
          have hk := congrArg Fin.val hv'
          simp only [left,right,Fin.val_castSucc,Fin.val_succ] at ht hk
          omega
        | north =>
          have ht := congrArg (fun p : Horizontal N => p.2.val) hh'
          have hk := congrArg Fin.val hv'
          simp only [left,right,Fin.val_castSucc,Fin.val_succ] at ht hk
          omega
      exact (selected_iff_particleRow d q j).mp hsel
    obtain ⟨i,hi⟩ := (selected_iff_particleRow d q j).mp hs
    have hx : rowEmbedding d j i = q := Fin.ext hi
    have hh := shifted_source_match d j i
    rw [hx,← hr] at hh
    have he := d.val.injective hh
    exact ⟨i,congrArg (fun v : Vertical N => v.1.val) he⟩
  · rintro ⟨i,hi⟩
    have hx : x = ⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ := Fin.ext hi.symm
    rw [hx,shifted_source_match]

/-- Exact row-level geometric registration expected from delete/slide/fill.
It states a condition on literal dimer occupations, not particle coordinates. -/
def ShuffleRegistration {N : ℕ} (d : DimerCover N) (e : DimerCover (N+1)) : Prop :=
  ∀ (j : Fin N) (x : Fin (N+1)),
    Selected e (x,j.castSucc) ↔ (d.val (x,j)).2 = j.succ

theorem particleRow_of_shuffleRegistration {N : ℕ} (d : DimerCover N)
    (e : DimerCover (N+1)) (h : ShuffleRegistration d e) (j : Fin N) :
    particleRow e j.castSucc = shiftedRow d j := by
  have he := Finset.orderEmbOfFin_unique (rowCells_card e j.castSucc)
    (f := fun i : Fin (j.val+1) =>
      (⟨shiftedCoordinate d j i,shiftedCoordinate_lt d j i⟩ : Fin (N+1)))
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h j _).mpr (by rw [shifted_source_match])⟩)
    (fun _ _ hij => shiftedCoordinate_strictMono d j hij)
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i).symm

end InhomogeneousModels.AztecParticle
