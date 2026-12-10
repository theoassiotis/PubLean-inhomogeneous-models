module

public import InhomogeneousModels.AztecParticleMarkCovers

/-! Fixed finite particle histories are exactly the causal product of
their marked cap/max constraints. This removes conditioning on a hidden
dimer orientation when computing the sheared law. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

private theorem lowerRight_congr_below {N : ℕ} (x y : RawArray N) (q : Slot N)
    (h : ∀ j : Fin N, j.val < q.1.val → x j = y j) : lowerRight x q = lowerRight y q := by
  unfold lowerRight
  split_ifs with hi
  · congr 1
    exact congrFun (h _ (by change q.1.val-1 < q.1.val; have := q.2.isLt; omega)) _
  · rfl

private theorem lowerLeftFloor_congr_below {N : ℕ} (x y : RawArray N) (q : Slot N)
    (h : ∀ j : Fin N, j.val < q.1.val → x j = y j) :
    lowerLeftFloor x q = lowerLeftFloor y q := by
  unfold lowerLeftFloor
  split_ifs with hi
  · congr 1
    exact congrFun (h _ (by change q.1.val-1 < q.1.val; have := q.2.isLt; omega)) _
  · rfl

/-- Bottom-to-top cap/max recursion has a unique raw array solution. -/
theorem marked_update_unique {N : ℕ} (old x y : RawArray N)
    (streams : ℕ → ℕ → AztecShuffle.PairDirection)
    (hx : ∀ q : Slot N, x q.1 q.2 = capAt (lowerRight x q)
      (max (old q.1 q.2 + markBit (streams q.1.val (old q.1 q.2))) (lowerLeftFloor x q)))
    (hy : ∀ q : Slot N, y q.1 q.2 = capAt (lowerRight y q)
      (max (old q.1 q.2 + markBit (streams q.1.val (old q.1 q.2))) (lowerLeftFloor y q))) :
    x = y := by
  have hh : ∀ (k : ℕ) (hk : k<N), x ⟨k,hk⟩ = y ⟨k,hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      funext i
      let q : Slot N := ⟨⟨k,hk⟩,i⟩
      have hb : ∀ j : Fin N, j.val < q.1.val → x j = y j := by
        intro j hj
        exact ih j.val hj j.isLt
      have he := hx q
      rw [lowerRight_congr_below x y q hb,lowerLeftFloor_congr_below x y q hb] at he
      exact he.trans (hy q).symm
  funext j
  exact hh j.val j.isLt

def HistoryConstraint {N T : ℕ} (states : Fin (T+1) → Array N)
    (ω : MarkField) : Prop :=
  ∀ (t : Fin T) (q : Slot N),
    (states t.succ).val q.1 q.2 =
      capAt (lowerRight (states t.succ).val q)
        (max ((states t.castSucc).val q.1 q.2 +
          markBit (ω (t.val,q.1.val) ((states t.castSucc).val q.1 q.2)))
          (lowerLeftFloor (states t.succ).val q))

/-- Exact finite-cylinder identity on the actual marked-cover space. -/
theorem markedArray_history_iff {N T : ℕ} (ω : MarkField)
    (states : Fin (T+1) → Array N) :
    (∀ t, markedArray ω t.val N = states t) ↔
      states 0 = packed N ∧ HistoryConstraint states ω := by
  constructor
  · intro h
    constructor
    · exact (h 0).symm.trans (markedArray_zero ω N)
    · intro t q
      have hu := markedArray_update ω t.val N q
      have hs := h t.succ
      have hc := h t.castSucc
      simp only [Fin.val_succ,Fin.val_castSucc] at hs hc
      rw [hs,hc] at hu
      exact hu
  · rintro ⟨hzero,hu⟩
    apply Fin.induction
    · exact (markedArray_zero ω N).trans hzero.symm
    · intro t ih
      apply Subtype.ext
      apply marked_update_unique (states t.castSucc).val _ _ (fun n x => ω (t.val,n) x)
      · intro q
        have hh := markedArray_update ω t.val N q
        simp only [Fin.val_castSucc] at ih
        rw [ih] at hh
        simpa only [Fin.val_succ] using hh
      · exact hu t

end InhomogeneousModels.AztecParticle
