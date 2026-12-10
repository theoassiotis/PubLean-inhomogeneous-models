module

public import InhomogeneousModels.BlockToeplitzBridge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-! Scalar bridge paths have a deterministic bound between the packed
start and shifted packed end, coordinate by coordinate. -/
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge

/-- A nonzero determinant of an upper-triangular kernel cannot move an
ordered endpoint coordinate to the left. -/
theorem ordered_of_minor_ne_zero {n : ℕ} (K : ℕ → ℕ → ℂ)
    (triangular : ∀ x y, y<x → K x y=0) (x y : W n)
    (h : (Matrix.of (fun i j : Fin n => K (x.val i) (y.val j))).det ≠ 0) :
    ∀ i, x.val i ≤ y.val i := by
  classical
  have hp : ∃ σ : Equiv.Perm (Fin n), ∀ i, x.val i ≤ y.val (σ i) := by
    by_contra hn
    apply h
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have hσ : ¬ ∀ i, x.val (σ i) ≤ y.val i := fun hs =>
      hn ⟨σ.symm,fun i => by simpa only [Equiv.apply_symm_apply] using hs (σ.symm i)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hσ
    have hzero : (∏ j : Fin n, K (x.val (σ j)) (y.val j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (triangular _ _ (Nat.lt_of_not_ge hi))
    simp [Matrix.of_apply,hzero]
  obtain ⟨σ,hσ⟩ := hp
  intro i
  by_contra hi
  have hs : Set.MapsTo σ (↑(Finset.Ici i) : Set (Fin n)) (↑(Finset.Ioi i) : Set (Fin n)) := by
    intro j hj
    rw [Finset.mem_coe,Finset.mem_Ici] at hj
    rw [Finset.mem_coe,Finset.mem_Ioi]
    by_contra hji
    have hle : σ j ≤ i := le_of_not_gt hji
    exact hi ((x.property.monotone hj).trans ((hσ j).trans (y.property.monotone hle)))
  have hc := Finset.card_le_card_of_injOn σ hs σ.injective.injOn
  rw [Fin.card_Ici,Fin.card_Ioi] at hc
  have := i.isLt
  omega

private theorem ordered_of_flat_minor_ne_zero {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : Symbol 1} (hf : Holomorphic R f) {n : ℕ} (x y : W n)
    (h : BlockToeplitzBridge.rowMinor a C f x y ≠ 0) : ∀ i, x.val i ≤ y.val i :=
  ordered_of_minor_ne_zero (flat a C f) (fun x y hxy =>
    flat_zero_of_block_lt hC hf x y (by simpa only [Nat.div_one] using hxy)) x y h

/-- A nonzero scalar bridge history stays between the two fixed rows.
The bound is independent of the number of particles. -/
theorem rankBounds_of_weight_ne_zero {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℕ → Symbol 1} {N M m : ℕ}
    (hf : HolomorphicPrefix R f (m+1)) (h : History (1*N) m)
    (hw : weight a C f N M m h ≠ 0) (r : Fin (m+1)) (i : Fin (1*N)) :
    i.val ≤ (h r).val i ∧ (h r).val i ≤ M+i.val := by
  rw [weight_eq_product] at hw
  have hfirst := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1
  have hlast := (mul_ne_zero_iff.mp hw).2
  have hinter := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).2
  have hmono : Monotone (fun s : Fin (m+1) => (h s).val i) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro s
    exact ordered_of_flat_minor_ne_zero hC (hf (s.val+1) (by have := s.isLt; omega)) _ _
      (Finset.prod_ne_zero_iff.mp hinter s (Finset.mem_univ s)) i
  have hlo : i.val ≤ (h 0).val i :=
    ordered_of_flat_minor_ne_zero hC (hf 0 (Nat.zero_le _)) _ _ hfirst i
  have hhi : (h (Fin.last m)).val i ≤ M+i.val := by
    simpa only [terminalRow,Nat.one_mul] using
      ordered_of_flat_minor_ne_zero hC (hf (m+1) le_rfl) _ _ hlast i
  exact ⟨hlo.trans (hmono (Fin.zero_le r)),(hmono (Fin.le_last r)).trans hhi⟩

end InhomogeneousModels.BridgeScalar
