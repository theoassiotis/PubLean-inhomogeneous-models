module

public import KM.Graphical.BlockFlowProbability
public import KM.Graphical.CoalescingCDFWeak

/-! Physical interleaving ranks and their preservation under the two adjacent
integer shifts. These give the weakly ordered rows to which the graphical
CDF determinant applies in each finite difference. -/
@[expose] public section
noncomputable section

namespace KM.Graphical.BlockFlowDifferencesRows

open BlockKernels BlockFlowProbability

/-- The even positions form the first summand. The odd positions form the
second summand. The even summand may have one additional position. -/
def alternatingRank (m n : ℕ) (hn : n ≤ m) (hm : m ≤ n + 1) :
    (Fin m ⊕ Fin n) ≃ Fin (m + n) :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨2 * i.val, by omega⟩)
    (fun j => ⟨2 * j.val + 1, by omega⟩)) (by
      constructor
      · intro a b h
        cases a <;> cases b <;>
          have he := congrArg Fin.val h <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at he <;>
          first | congr 1; apply Fin.ext; omega | omega
      · intro k
        by_cases hk : k.val % 2 = 0
        · exact ⟨Sum.inl ⟨k.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · exact ⟨Sum.inr ⟨k.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)

@[simp] theorem alternatingRank_inl {m n : ℕ} (hn : n ≤ m) (hm : m ≤ n+1) (i : Fin m) :
    (alternatingRank m n hn hm (.inl i)).val = 2 * i.val := rfl

@[simp] theorem alternatingRank_inr {m n : ℕ} (hn : n ≤ m) (hm : m ≤ n+1) (j : Fin n) :
    (alternatingRank m n hn hm (.inr j)).val = 2 * j.val + 1 := rfl

abbrev UpIndex (n : ℕ) := Fin (n + 1) ⊕ Fin n
abbrev SameIndex (n : ℕ) := Fin n ⊕ Fin n

def upRank (n : ℕ) : UpIndex n ≃ Fin (n+1+n) :=
  alternatingRank (n+1) n (Nat.le_succ n) le_rfl

/-- Same-size source states interlace with y first. The block indexing of
the displayed kernel is still x followed by y. -/
def sameRank (n : ℕ) : SameIndex n ≃ Fin (n+n) :=
  (Equiv.sumComm (Fin n) (Fin n)).trans (alternatingRank n n le_rfl (Nat.le_succ n))

@[simp] theorem upRank_inl {n : ℕ} (i : Fin (n+1)) :
    (upRank n (.inl i)).val = 2 * i.val := rfl

@[simp] theorem upRank_inr {n : ℕ} (i : Fin n) :
    (upRank n (.inr i)).val = 2 * i.val + 1 := rfl

@[simp] theorem sameRank_inl {n : ℕ} (i : Fin n) :
    (sameRank n (.inl i)).val = 2 * i.val + 1 := rfl

@[simp] theorem sameRank_inr {n : ℕ} (i : Fin n) :
    (sameRank n (.inr i)).val = 2 * i.val := rfl

theorem monotone_alternating {m n : ℕ} (hn : n ≤ m) (hm : m ≤ n+1)
    {x : Fin m → ℤ} {y : Fin n → ℤ} (hx : Monotone x) (hy : Monotone y)
    (hxy : ∀ i j, i.val ≤ j.val → x i ≤ y j)
    (hyx : ∀ i j, i.val < j.val → y i ≤ x j) :
    Monotone (Sum.elim x y ∘ (alternatingRank m n hn hm).symm) := by
  let e := alternatingRank m n hn hm
  intro a b hab
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  change Sum.elim x y (e.symm (e i)) ≤ Sum.elim x y (e.symm (e j))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h := (show (e i).val ≤ (e j).val from hab)
  change (alternatingRank m n hn hm i).val ≤ (alternatingRank m n hn hm j).val at h
  cases i <;> cases j <;> simp only [alternatingRank_inl, alternatingRank_inr] at h <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
  · exact hx (by omega)
  · exact hxy _ _ (by omega)
  · exact hyx _ _ (by omega)
  · exact hy (by omega)

theorem monotone_upRank {n : ℕ}
    {x : Fin (n+1) → ℤ} {y : Fin n → ℤ} (hx : Monotone x) (hy : Monotone y)
    (hxy : ∀ i j, i.val ≤ j.val → x i ≤ y j)
    (hyx : ∀ i j, i.val < j.val → y i ≤ x j) :
    Monotone (Sum.elim x y ∘ (upRank n).symm) :=
  monotone_alternating _ _ hx hy hxy hyx

theorem monotone_sameRank {n : ℕ}
    {x y : Fin n → ℤ} (hx : Monotone x) (hy : Monotone y)
    (hyx : ∀ i j, i.val ≤ j.val → y i ≤ x j)
    (hxy : ∀ i j, i.val < j.val → x i ≤ y j) :
    Monotone (Sum.elim x y ∘ (sameRank n).symm) := by
  have h := monotone_alternating le_rfl (Nat.le_succ n) hy hx hyx hxy
  convert h using 1
  funext k
  let a := alternatingRank n n le_rfl (Nat.le_succ n)
  change Sum.elim x y ((Equiv.sumComm (Fin n) (Fin n)).symm (a.symm k)) =
    Sum.elim y x (a.symm k)
  cases a.symm k <;> rfl

theorem up_cross_le {R : Rates} {n : ℕ} (a : UpState R n) (i : Fin (n+1)) (j : Fin n)
    (h : i.val ≤ j.val) : rowInt a.x i ≤ rowInt a.y j :=
  (a.x.property.monotone (show i ≤ j.castSucc from h)).trans (a.interlaces j).1

theorem up_cross_lt {R : Rates} {n : ℕ} (a : UpState R n) (i : Fin n) (j : Fin (n+1))
    (h : i.val < j.val) : rowInt a.y i < rowInt a.x j :=
  (a.interlaces i).2.trans_le (a.x.property.monotone (by
    change i.val + 1 ≤ j.val
    omega))

theorem same_cross_le {R : Rates} {n : ℕ} (a : SameState R n) (i j : Fin n)
    (h : i.val ≤ j.val) : rowInt a.y i ≤ rowInt a.x j :=
  (a.interlaces.1 i).trans (a.x.property.monotone (show i ≤ j from h))

theorem same_cross_lt {R : Rates} {n : ℕ} (a : SameState R n) (i j : Fin n)
    (h : i.val < j.val) : rowInt a.x i < rowInt a.y j := by
  let k : Fin n := ⟨i.val+1, by omega⟩
  have hk : rowInt a.x i < rowInt a.y k := a.interlaces.2 i k rfl
  exact hk.trans_le (a.y.property.monotone (show k ≤ j from h))

/-- The shift attached to a Boolean profile is either zero or one. -/
def inc (b : Bool) : ℤ := if b then 1 else 0

theorem inc_bounds (b : Bool) : 0 ≤ inc b ∧ inc b ≤ 1 := by cases b <;> simp [inc]

theorem monotone_add_inc {n : ℕ} {x : Fin n → ℤ} (hx : StrictMono x) (b : Fin n → Bool) :
    Monotone (fun i => x i + inc (b i)) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · have hlt := hx h
    have hi := inc_bounds (b i)
    have hj := inc_bounds (b j)
    dsimp only
    omega
  · exact le_rfl

theorem monotone_sub_inc {n : ℕ} {x : Fin n → ℤ} (hx : StrictMono x) (b : Fin n → Bool) :
    Monotone (fun i => x i - inc (b i)) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · have hlt := hx h
    have hi := inc_bounds (b i)
    have hj := inc_bounds (b j)
    dsimp only
    omega
  · exact le_rfl

/-- Upwards row switches act on the backward y row. -/
def upStart {R : Rates} {n : ℕ} (a : UpState R n) (f : UpIndex n → Bool) :
    UpIndex n → ℤ :=
  Sum.elim (rowInt a.x) (fun i => rowInt a.y i + inc (f (.inr i)))

/-- Upwards cutoff switches act on the forward x row. -/
def upCutoff {R : Rates} {n : ℕ} (b : UpState R n) (g : UpIndex n → Bool) :
    UpIndex n → ℤ :=
  Sum.elim (fun i => rowInt b.x i - inc (g (.inl i))) (rowInt b.y)

theorem monotone_upStart {R : Rates} {n : ℕ} (a : UpState R n) (f : UpIndex n → Bool) :
    Monotone (upStart a f ∘ (upRank n).symm) := by
  apply monotone_upRank a.x.property.monotone (monotone_add_inc a.y.property _)
  · intro i j h
    have hle := up_cross_le a i j h
    have hj := inc_bounds (f (.inr j))
    dsimp only [rowInt] at *
    omega
  · intro i j h
    have hlt := up_cross_lt a i j h
    have hi := inc_bounds (f (.inr i))
    dsimp only [rowInt] at *
    omega

theorem monotone_upCutoff {R : Rates} {n : ℕ} (b : UpState R n) (g : UpIndex n → Bool) :
    Monotone (upCutoff b g ∘ (upRank n).symm) := by
  apply monotone_upRank (monotone_sub_inc b.x.property _) b.y.property.monotone
  · intro i j h
    have hle := up_cross_le b i j h
    have hi := inc_bounds (g (.inl i))
    dsimp only [rowInt] at *
    omega
  · intro i j h
    have hlt := up_cross_lt b i j h
    have hj := inc_bounds (g (.inl j))
    dsimp only [rowInt] at *
    omega

theorem upStart_live {R : Rates} {n : ℕ} (a : UpState R n) (f : UpIndex n → Bool) :
    ∀ i, InLattice R.lattice (upStart a f i) := by
  intro i
  cases i with
  | inl i => exact (a.x.val i).property
  | inr i =>
    obtain h | h := (a.y.val i).property
    · exact Or.inl h
    · exact Or.inr (add_nonneg h (inc_bounds (f (.inr i))).1)

/-- Same-size row switches can reach the actual half-line cemetery. -/
def sameStart {R : Rates} {n : ℕ} (a : SameState R n) (f : SameIndex n → Bool) :
    SameIndex n → ℤ :=
  Sum.elim (rowInt a.x) (fun i => rowInt a.y i - inc (f (.inr i)))

def sameCutoff {R : Rates} {n : ℕ} (b : SameState R n) (g : SameIndex n → Bool) :
    SameIndex n → ℤ :=
  Sum.elim (fun i => rowInt b.x i + inc (g (.inl i))) (rowInt b.y)

theorem monotone_sameStart {R : Rates} {n : ℕ} (a : SameState R n)
    (f : SameIndex n → Bool) : Monotone (sameStart a f ∘ (sameRank n).symm) := by
  apply monotone_sameRank a.x.property.monotone (monotone_sub_inc a.y.property _)
  · intro i j h
    have hle := same_cross_le a i j h
    have hi := inc_bounds (f (.inr i))
    dsimp only [rowInt] at *
    omega
  · intro i j h
    have hlt := same_cross_lt a i j h
    have hj := inc_bounds (f (.inr j))
    dsimp only [rowInt] at *
    omega

theorem monotone_sameCutoff {R : Rates} {n : ℕ} (b : SameState R n)
    (g : SameIndex n → Bool) : Monotone (sameCutoff b g ∘ (sameRank n).symm) := by
  apply monotone_sameRank (monotone_add_inc b.x.property _) b.y.property.monotone
  · intro i j h
    have hle := same_cross_le b i j h
    have hj := inc_bounds (g (.inl j))
    dsimp only [rowInt] at *
    omega
  · intro i j h
    have hlt := same_cross_lt b i j h
    have hi := inc_bounds (g (.inl i))
    dsimp only [rowInt] at *
    omega

theorem sameCutoff_live {R : Rates} {n : ℕ} (b : SameState R n) (g : SameIndex n → Bool) :
    ∀ i, InLattice R.lattice (sameCutoff b g i) := by
  intro i
  cases i with
  | inl i =>
    obtain h | h := (b.x.val i).property
    · exact Or.inl h
    · exact Or.inr (add_nonneg h (inc_bounds (g (.inl i))).1)
  | inr i => exact (b.y.val i).property

end KM.Graphical.BlockFlowDifferencesRows
