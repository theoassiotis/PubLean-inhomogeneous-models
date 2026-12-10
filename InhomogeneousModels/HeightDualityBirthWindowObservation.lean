module

public import InhomogeneousModels.HeightDualityBirthWindowExtension

/-! Actual finite-depth observation of a rectangular first-column window,
with one cemetery state for either boundary overflow. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

/-- Offset-free finite-depth particle coordinate; only valid entries are used
in window observations. -/
def finiteValue {N : ℕ} (z : Array N) (i r : ℕ) : ℕ :=
  DetStructures.entry (toDetState z.val) (i+r) i - i

theorem finiteValue_eq {N : ℕ} (z : Array N) (i r : ℕ) (h : i+r  <  N) :
    finiteValue z i r = z.val ⟨i+r,h⟩ ⟨i,by change i < i+r+1; omega⟩ - i := by
  rw [finiteValue, toDetState_entry z.val h (by omega)]

theorem finiteRaw_congr {N : ℕ} (z : Array N) {n m i j : ℕ}
    (hn : n < N) (hm : m < N) (hi : i < n+1) (hj : j < m+1) (hnm : n=m) (hij : i=j) :
    z.val ⟨n,hn⟩ ⟨i,hi⟩ = z.val ⟨m,hm⟩ ⟨j,hj⟩ := by
  subst m
  subst j
  rfl

theorem finiteValue_succ_le {N : ℕ} (z : Array N) (i r : ℕ) (h : i+r+1  <  N) :
    finiteValue z i (r+1) ≤ finiteValue z i r := by
  have hz := (z.property.2 (i+r) h ⟨i,by change i < i+r+1; omega⟩).1
  rw [finiteValue_eq z i (r+1) (by omega),finiteValue_eq z i r (by omega)]
  have he := finiteRaw_congr z (show i+(r+1) < N by omega) h
    (show i < i+(r+1)+1 by omega) (show i < i+r+1+1 by omega) (by omega) rfl
  rw [he]
  exact Nat.sub_le_sub_right hz i

theorem finiteValue_nextColumn_le {N : ℕ} (z : Array N) (i r : ℕ) (h : i+r+1  <  N) :
    finiteValue z i r ≤ finiteValue z (i+1) r := by
  have hz := (z.property.2 (i+r) h ⟨i,by change i < i+r+1; omega⟩).2
  rw [finiteValue_eq z i r (by omega),finiteValue_eq z (i+1) r (by omega)]
  have he := finiteRaw_congr z (show i+1+r < N by omega) h
    (show i+1 < i+1+r+1 by omega) (show i+1 < i+r+1+1 by omega) (by omega) rfl
  rw [he]
  change z.val ⟨i+r,by omega⟩ ⟨i,by change i < i+r+1; omega⟩  <
    z.val ⟨i+r+1,h⟩ ⟨i+1,by change i+1 < i+r+1+1; omega⟩ at hz
  omega

theorem finiteValue_mono_index {N : ℕ} (z : Array N) (i j r : ℕ)
    (hij : i ≤ j) (hj : j+r  <  N) : finiteValue z i r ≤ finiteValue z j r := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (finiteValue_nextColumn_le z j r (by omega))

def truncatedColumn {K L N : ℕ} (z : Array N) (hN : K+L ≤ N) (i : Fin K) : FiniteColumn where
  value r := if r < L then finiteValue z i.val r else 0
  antitone := by
    apply antitone_nat_of_succ_le
    intro r
    by_cases hr : r+1 < L
    · simp only [ite_eq_left hr, ite_eq_left (show r < L by omega)]
      exact finiteValue_succ_le z i.val r (by have := i.isLt; omega)
    · simp only [ite_eq_right hr]
      exact Nat.zero_le _
  stable := ⟨L,fun r hr => ite_eq_right (by omega)⟩

/-- Either positive occupancy of the lower boundary or excess top width is
an overflow. The lower-boundary observation at r=L is included explicitly. -/
def Fits {K L N : ℕ} (z : Array N) (D : ℕ) : Prop :=
  ∀ i : Fin K, finiteValue z i.val L = 0 ∧ finiteValue z i.val 0 ≤ D

def readWindow {K L D N : ℕ} (z : Array N) (hN : K+L ≤ N) (hfit : Fits (K:=K) (L:=L) z D) :
    Window K L D where
  cols := truncatedColumn z hN
  ordered i j hij r := by
    by_cases hr : r < L
    · simp only [truncatedColumn, ite_eq_left hr]
      exact finiteValue_mono_index z i.val j.val r hij (by have := j.isLt; omega)
    · simp [truncatedColumn, hr]
  tail i r hr := by simp [truncatedColumn,show ¬r < L by omega]
  bound i := by
    by_cases hL : 0 < L
    · simpa only [truncatedColumn,ite_eq_left hL] using (hfit i).2
    · simp [truncatedColumn,hL]

def observe {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N) : Option (Window K L D) :=
  if hfit : Fits (K:=K) (L:=L) z D then some (readWindow z hN hfit) else none

@[simp] theorem observe_eq_none_iff {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N) :
    observe (D:=D) hN z = none ↔ ¬Fits (K:=K) (L:=L) z D := by
  simp [observe]

theorem finiteValue_truncate (x : InfiniteArray) (i r N : ℕ) (h : i+r < N) :
    finiteValue (x.truncate N) i r = columnValue x i r := by
  rw [finiteValue_eq _ _ _ h]
  rfl

theorem observe_eq_some_iff {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (w : Window K L D) : observe hN z = some w ↔
      ∀ (i : Fin K) (r : ℕ), r ≤ L → finiteValue z i.val r = (w.cols i).value r := by
  constructor
  · intro he i r hr
    unfold observe at he
    split_ifs at he with hfit
    · have hw : readWindow z hN hfit = w := Option.some.inj he
      rw [← hw]
      change finiteValue z i.val r = (if r < L then finiteValue z i.val r else 0)
      by_cases hrl : r < L
      · exact (ite_eq_left hrl).symm
      · have hrL : r=L := by omega
        subst r
        exact (hfit i).1.trans (by simp)
  · intro h
    have hfit : Fits (K:=K) (L:=L) z D := fun i =>
      ⟨(h i L le_rfl).trans (w.tail i L le_rfl), (h i 0 (Nat.zero_le _)).le.trans (w.value_le i 0)⟩
    rw [observe,dite_eq_left hfit]
    congr 1
    ext i r
    by_cases hr : r < L
    · exact (ite_eq_left hr).trans (h i r hr.le)
    · exact (ite_eq_right hr).trans (w.tail i r (Nat.le_of_not_gt hr)).symm

@[simp] theorem observe_extend {K L D N : ℕ} (w : Window K L D) (hN : K+L ≤ N) :
    observe hN (w.extend.val.truncate N) = some w := by
  apply (observe_eq_some_iff hN _ w).2
  intro i r hr
  rw [finiteValue_truncate _ _ _ _ (by have := i.isLt; omega)]
  exact congrArg (fun f : FiniteColumn => f.value r) (w.column_extend_of_lt i.isLt)

theorem finiteValue_mono {N : ℕ} {z y : Array N} (hzy : z.val ≤ y.val) (i r : ℕ) :
    finiteValue z i r ≤ finiteValue y i r := by
  apply Nat.sub_le_sub_right
  unfold DetStructures.entry
  split_ifs with hn hi
  · unfold toDetState
    split_ifs
    · exact hzy _ _
    · exact le_rfl
  all_goals exact le_rfl

/-- Window overflow is absorbing under the source's increasing particle
updates. Thus the observed live states form an exact lower ideal. -/
theorem fits_of_le {K L D N : ℕ} {z y : Array N} (hzy : z.val ≤ y.val)
    (hy : Fits (K:=K) (L:=L) y D) : Fits (K:=K) (L:=L) z D := by
  intro i
  exact ⟨Nat.eq_zero_of_le_zero ((finiteValue_mono hzy i.val L).trans_eq (hy i).1),
    (finiteValue_mono hzy i.val 0).trans (hy i).2⟩

theorem observe_none_of_le {K L D N : ℕ} (hN : K+L ≤ N) {z y : Array N}
    (hzy : z.val ≤ y.val) (hz : observe (D:=D) hN z = none) : observe (D:=D) hN y = none := by
  apply (observe_eq_none_iff hN y).2
  exact fun hy => (observe_eq_none_iff hN z).1 hz (fits_of_le hzy hy)

end InhomogeneousModels.HeightDualityBirthWindow
