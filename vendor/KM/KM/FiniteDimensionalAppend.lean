module

public import DetStructures.Path.ProcessIndependence
public import Mathlib.Data.Fin.Tuple.Basic

                                                                         
                                                                           
                                                                        
                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.FiniteDimensionalAppend

/-- Appending one actual observation multiplies by its final transition. -/
theorem fdd_snoc {α : Type*} (P : ℝ → α → α → ℝ) (x : α) {p : ℕ}
    (A : Fin (p+1) → ℝ) (a : Fin (p+1) → α) (t : ℝ) (y : α) :
    DetStructures.fdd P (DetStructures.delta x) (Fin.snoc A t) (Fin.snoc a y) =
      DetStructures.fdd P (DetStructures.delta x) A a *
        P (t-A (Fin.last p)) (a (Fin.last p)) y := by
  simp only [DetStructures.Path.fdd_delta,Fin.snoc_apply_zero]
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_succ,Fin.succ_last,Fin.snoc_castSucc,Fin.snoc_last]
  ring

theorem append_last {α : Sort*} {p q : ℕ} (a : Fin p → α) (b : Fin (q+1) → α) :
    Fin.append a b (Fin.last (p+q)) = b (Fin.last q) :=
  Fin.append_right a b (Fin.last q)

/-- Exact concatenation at the last time of the past block. Zero-length
time edges and repeated endpoint observations are retained literally. -/
theorem fdd_append {α : Type*} (P : ℝ → α → α → ℝ) (x : α)
    (p q : ℕ) (A : Fin (p+1) → ℝ) (U : Fin (q+1) → ℝ)
    (a : Fin (p+1) → α) (b : Fin (q+1) → α) (S : ℝ)
    (hA : A (Fin.last p) = S) :
    DetStructures.fdd P (DetStructures.delta x) (m := p+1+q)
      (Fin.append (m := p+1) (n := q+1) A (fun j : Fin (q+1) => S+U j))
      (Fin.append (m := p+1) (n := q+1) a b) =
      DetStructures.fdd P (DetStructures.delta x) A a *
        DetStructures.fdd P (DetStructures.delta (a (Fin.last p))) U b := by
  induction q with
  | zero =>
    rw [Fin.append_right_eq_snoc,Fin.append_right_eq_snoc,fdd_snoc]
    simp only [DetStructures.Path.fdd_delta,Fin.prod_univ_zero,mul_one]
    rw [hA]
    simp only [add_sub_cancel_left]
  | succ q ih =>
    let V : Fin (q+1) → ℝ := fun j => U j.castSucc
    let c : Fin (q+1) → α := fun j => b j.castSucc
    have hU : U = Fin.snoc V (U (Fin.last (q+1))) := (Fin.snoc_init_self U).symm
    have hb : b = Fin.snoc c (b (Fin.last (q+1))) := (Fin.snoc_init_self b).symm
    have hshift : (fun j => S+U j) = Fin.snoc (fun j => S+V j) (S+U (Fin.last (q+1))) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc,V]
    rw [hshift,hb,Fin.append_snoc,Fin.append_snoc,fdd_snoc,ih V c]
    rw [hU,fdd_snoc]
    simp only [Fin.snoc_last,Nat.add_eq]
    rw [append_last (p := p+1) (q := q) A (fun j : Fin (q+1) => S+V j),
      append_last (p := p+1) (q := q) a c]
    have ht : S+U (Fin.last (q+1))-(S+V (Fin.last q)) =
        U (Fin.last (q+1))-V (Fin.last q) := by ring
    rw [ht]
    ring

/-- Monotone past and nonnegative local future times concatenate in their
literal order, with the common cut included in the past block. -/
theorem monotone_append (p q : ℕ) (A : Fin (p+1) → ℝ) (U : Fin (q+1) → ℝ)
    (S : ℝ) (hA : A (Fin.last p) = S) (hmonoA : Monotone A)
    (hmonoU : Monotone U) (hU : ∀ j, 0 ≤ U j) :
    Monotone (Fin.append A (fun j => S+U j)) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      simp only [Fin.append_left]
      apply hmonoA
      simpa only [Fin.le_def,Fin.val_castAdd] using hij
    · intro j _
      simp only [Fin.append_left,Fin.append_right]
      calc
        A i ≤ A (Fin.last p) := hmonoA (Fin.le_last i)
        _ = S := hA
        _ ≤ S+U j := le_add_of_nonneg_right (hU j)
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd] at hij
      have := j.isLt
      omega
    · intro j hij
      simp only [Fin.append_right]
      apply add_le_add le_rfl (hmonoU _)
      simpa only [Fin.le_def,Fin.val_natAdd,Nat.add_le_add_iff_left] using hij

#print axioms fdd_snoc
#print axioms fdd_append
#print axioms monotone_append
end KM.FiniteDimensionalAppend
