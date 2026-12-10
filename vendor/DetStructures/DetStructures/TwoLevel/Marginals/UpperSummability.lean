module
public import DetStructures.TwoLevel.Marginals.UpperColumns

/-! Absolute summability on the infinite upper interlacing fibre. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL

theorem twoKernel_upper_fibre_summable (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y v : Row n) (x : Row (n + 1)) :
    Summable (fun z : W (n + 1) =>
      if Interlaces v z.val then twoKernel E n t y v x z.val else 0) := by
  let I := {i : Fin (n + 1) // i ≠ Fin.last n}
  let e := Equiv.funSplitAt (Fin.last n) ℕ
  let f : Row (n + 1) → ℝ := fun z => if Interlaces v z then twoKernel E n t y v x z else 0
  let B := Finset.univ.sup v + 1
  let S : Finset (I → ℕ) := Fintype.piFinset (fun _ => Finset.range B)
  have he (p : I → ℕ) (k : ℕ) : e.symm (k, p) =
      Function.update (e.symm (0, p)) (Fin.last n) k := by
    funext i
    by_cases hi : i = Fin.last n <;> simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]
  have htail (p : I → ℕ) : Summable (fun k => f (e.symm (k, p))) := by
    have hs := twoKernel_summable_update_upper E n t ht y v x (e.symm (0, p)) (Fin.last n)
    apply Summable.of_norm_bounded hs.norm
    intro k
    dsimp only [f]
    split_ifs
    · rw [he]
    · simp
  have hbound (p : I → ℕ) (k : ℕ) (hp : Interlaces v (e.symm (k, p))) : p ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [Finset.mem_range]
    have hi : i.val.val < n := by
      have hne := i.property
      have hlt := i.val.isLt
      by_contra hc
      apply hne
      exact Fin.ext (by simp only [Fin.val_last]; omega)
    let j : Fin n := ⟨i.val.val, hi⟩
    have hij : j.castSucc = i.val := Fin.ext rfl
    have hz : e.symm (k, p) i.val = p i := by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, i.property]
    have hv : v j < B := (Finset.le_sup (Finset.mem_univ j)).trans_lt (Nat.lt_succ_self _)
    have hh := (hp j).1.trans_lt hv
    rw [hij, hz] at hh
    exact hh
  have hzero (p : I → ℕ) (hp : p ∉ S) (k : ℕ) : f (e.symm (k, p)) = 0 := by
    have hn : ¬ Interlaces v (e.symm (k, p)) := fun h => hp (hbound p k h)
    simp [f, hn]
  have houter : Summable (fun p : I → ℕ => ∑' k : ℕ, ‖f (e.symm (k, p))‖) := by
    apply summable_of_ne_finset_zero (s := S)
    intro p hp
    simp only [hzero p hp, norm_zero, tsum_zero]
  have hprod : Summable (fun pk : (I → ℕ) × ℕ => ‖f (e.symm (pk.2, pk.1))‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun p => (htail p).norm, houter⟩
  have hraw : Summable f := e.symm.summable_iff.mp hprod.of_norm.prod_symm
  exact hraw.subtype (fun z => StrictMono z)

end DetStructures.TL
