module

public import InhomogeneousModels.HeightDualityBirthStabilityFlags
public import InhomogeneousModels.HeightDualityBirthStabilityCoupling

/-! The first k+1 physical clocks on each of m consecutive shifted diagonals. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthStability

def diagonalLabel (N m k r : ℕ) (q : Square N) : Option (Fin m) :=
  if h : q.2.val ≤ k ∧ q.2 ≤ q.1 ∧ r ≤ q.1.val-q.2.val ∧ q.1.val-q.2.val < r+m then
    some ⟨q.1.val-q.2.val-r,by omega⟩ else none

theorem diagonalLabel_eq_some_iff {N m k r : ℕ} (q : Square N) (j : Fin m) :
    diagonalLabel N m k r q = some j ↔ q.2.val ≤ k ∧ q.1.val = q.2.val+r+j.val := by
  unfold diagonalLabel
  split_ifs with h
  · constructor
    · intro he
      have hv := congrArg (fun z : Option (Fin m) => z.map Fin.val) he
      simp only [Option.map_some,Option.some.injEq] at hv
      exact ⟨h.1,by have := h.2.1; change q.2.val ≤ q.1.val at this; omega⟩
    · rintro ⟨hk,hlev⟩
      apply congrArg some
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
  · constructor
    · intro he; contradiction
    · rintro ⟨hk,hlev⟩
      exfalso
      apply h
      have hj := j.isLt
      refine ⟨hk,?_,by omega,by omega⟩
      change q.2.val ≤ q.1.val
      omega

def diagonalTarget (N m k r : ℕ) (hN : k+r+m ≤ N) (j : Fin m) : Square N :=
  (⟨k+r+j.val,by have := j.isLt; omega⟩,⟨k,by have := j.isLt; omega⟩)

theorem diagonalLabel_covers {N m k r : ℕ} (hN : k+r+m ≤ N) (q : Square N) (j : Fin m)
    (h : Influences q (diagonalTarget N m k r hN j)) : diagonalLabel N m k r q = some j := by
  apply (diagonalLabel_eq_some_iff q j).2
  have hq : q.2.val ≤ q.1.val := h.1
  have hn := h.2.1
  have hi := h.2.2
  change q.1.val ≤ k+r+j.val at hn
  change k = q.2.val+(k+r+j.val-q.1.val) at hi
  omega

/-- Every selected diagonal contains exactly the first k+1 column clocks. -/
theorem diagonalLabel_card {N m k r : ℕ} (hN : k+r+m ≤ N) (j : Fin m) :
    (Finset.univ.filter (fun q : Square N => diagonalLabel N m k r q = some j)).card = k+1 := by
  let e : Fin (k+1) ≃ {q : Square N // diagonalLabel N m k r q = some j} := {
    toFun := fun i => ⟨(⟨i.val+r+j.val,by have := i.isLt; have := j.isLt; omega⟩,
      ⟨i.val,by have := i.isLt; have := j.isLt; omega⟩),by
        apply (diagonalLabel_eq_some_iff _ j).2
        simp only [Fin.val_mk]
        exact ⟨Nat.le_of_lt_succ i.isLt,True.intro⟩⟩
    invFun := fun q => ⟨q.val.2.val,by
      have h := (diagonalLabel_eq_some_iff q.val j).1 q.property
      omega⟩
    left_inv := fun i => Fin.ext rfl
    right_inv := by
      intro q
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        have h := (diagonalLabel_eq_some_iff q.val j).1 q.property
        exact h.2.symm
      · rfl }
  have he := Fintype.card_congr e
  simpa only [Fintype.card_fin,Fintype.card_subtype] using he.symm

end InhomogeneousModels.HeightDualityBirthStability
