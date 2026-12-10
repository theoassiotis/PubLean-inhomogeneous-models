module

public import InhomogeneousModels.EdgeCoordinates
public import InhomogeneousModels.ContinuousArrayAdapter

/-! Literal clock-update autonomy of the two boundary columns. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

/-- The actual right boundary, in its strict chamber. -/
def rightEdgeState {N : ℕ} (x : Array N) : W N := ⟨rightEdge x, rightEdge_strictMono x⟩
/-- The actual reversed left boundary, in its weak chamber. -/
def leftEdgeState {N : ℕ} (x : Array N) : WeakW N := ⟨leftEdge x, leftEdge_monotone x⟩

/-- A legal realization of one literal clock attempt. -/
def birthArray {N : ℕ} (x : Array N) (q : Slot N) : Array N :=
  ⟨birthUpdate x.val q, birthUpdate_legal x q⟩

@[simp] theorem rightEdgeState_lift {N : ℕ} (x : W N) :
    rightEdgeState (rightEdgeLift x) = x := Subtype.ext (rightEdge_rightEdgeLift x)
@[simp] theorem leftEdgeState_lift {N : ℕ} (x : WeakW N) :
    leftEdgeState (leftEdgeLift x) = x := Subtype.ext (leftEdge_leftEdgeLift x)

/-- A diagonal push can reach the right boundary only from that boundary. -/
theorem pushedBy_right_origin {N : ℕ} (x : RawArray N) (q : Slot N) (n : Fin N)
    (h : pushedBy x q ⟨n, Fin.last n.val⟩) : q.2.val = q.1.val := by
  have hq := q.2.isLt
  have hle := h.1
  change q.1.val ≤ n.val at hle
  have hidx := h.2.1
  change n.val = q.2.val + (n.val - q.1.val) at hidx
  omega

/-- Right-boundary push tests use only the right-boundary positions. -/
theorem pushedBy_right_congr {N : ℕ} (x y : RawArray N)
    (he : ∀ n : Fin N, x n (Fin.last n.val) = y n (Fin.last n.val))
    (q : Slot N) (hq : q.2.val = q.1.val) (n : Fin N) :
    pushedBy x q ⟨n, Fin.last n.val⟩ ↔ pushedBy y q ⟨n, Fin.last n.val⟩ := by
  have hq' : q.2 = Fin.last q.1.val := Fin.ext hq
  have hf : ∀ z w : RawArray N,
      (∀ n : Fin N, z n (Fin.last n.val) = w n (Fin.last n.val)) →
      pushedBy z q ⟨n, Fin.last n.val⟩ → pushedBy w q ⟨n, Fin.last n.val⟩ := by
    intro z w he' hp
    refine ⟨hp.1, hp.2.1, ?_⟩
    intro s hqs hsn hsi
    have hs : s.2 = Fin.last s.1.val := Fin.ext (by
      change s.2.val = s.1.val
      have := q.2.isLt
      omega)
    rw [hs, ← he' s.1, hq', ← he' q.1]
    simpa only [hs,hq'] using hp.2.2 s hqs hsn hsi
  exact ⟨hf x y he, hf y x (fun n => (he n).symm)⟩

/-- Interior clock attempts cannot change the right edge. -/
theorem birthArray_right_interior {N : ℕ} (x : Array N) (q : Slot N)
    (hq : q.2.val ≠ q.1.val) : rightEdgeState (birthArray x q) = rightEdgeState x := by
  apply Subtype.ext
  funext n
  have hn : ¬pushedBy x.val q ⟨n,Fin.last n.val⟩ :=
    fun h => hq (pushedBy_right_origin x.val q n h)
  change birthUpdate x.val q n (Fin.last n.val) = x.val n (Fin.last n.val)
  simp [birthUpdate,hn]

/-- Two starts with the same right edge have the same projected result of
an edge-origin clock. The edge is never blocked by an interior neighbour. -/
theorem birthArray_right_congr {N : ℕ} (x y : Array N)
    (he : rightEdgeState x = rightEdgeState y) (q : Slot N) :
    rightEdgeState (birthArray x q) = rightEdgeState (birthArray y q) := by
  have hv : ∀ n : Fin N, x.val n (Fin.last n.val) = y.val n (Fin.last n.val) :=
    fun n => congrFun (congrArg Subtype.val he) n
  by_cases hq : q.2.val = q.1.val
  · apply Subtype.ext
    funext n
    have hb (z : RawArray N) : lowerRight z q = none := by
      simp [lowerRight, show ¬q.2.val < q.1.val by omega]
    have hp := pushedBy_right_congr x.val y.val hv q hq n
    change birthUpdate x.val q n (Fin.last n.val) = birthUpdate y.val q n (Fin.last n.val)
    simp [birthUpdate,hb,hp,hv]
  · rw [birthArray_right_interior x q hq,birthArray_right_interior y q hq,he]

theorem leftEdgeState_column_eq {N : ℕ} (x y : Array N)
    (he : leftEdgeState x = leftEdgeState y) (n : Fin N) : x.val n 0 = y.val n 0 := by
  let i : Fin N := ⟨N-1-n.val, by have := n.isLt; omega⟩
  have h := congrFun (congrArg Subtype.val he) i
  have hn : (⟨N-1-i.val, by have := i.isLt; omega⟩ : Fin N) = n := Fin.ext (by
    dsimp [i]
    have := n.isLt
    omega)
  change x.val ⟨N-1-i.val,_⟩ 0 = y.val ⟨N-1-i.val,_⟩ 0 at h
  exact (congrArg (fun k : Fin N => x.val k 0) hn).symm.trans
    (h.trans (congrArg (fun k : Fin N => y.val k 0) hn))

/-- A push reaching a left-edge particle originated at that particle. -/
theorem pushedBy_left_origin {N : ℕ} (x : RawArray N) (q : Slot N) (n : Fin N)
    (h : pushedBy x q ⟨n,0⟩) : q.1 = n ∧ q.2.val = 0 := by
  have hle := h.1
  change q.1.val ≤ n.val at hle
  have hidx := h.2.1
  change 0 = q.2.val + (n.val-q.1.val) at hidx
  exact ⟨Fin.ext (by omega),by omega⟩

/-- Interior clock attempts cannot change the left edge. -/
theorem birthArray_left_interior {N : ℕ} (x : Array N) (q : Slot N)
    (hq : q.2.val ≠ 0) : leftEdgeState (birthArray x q) = leftEdgeState x := by
  apply Subtype.ext
  funext i
  have hn (n : Fin N) : ¬pushedBy x.val q ⟨n,0⟩ :=
    fun h => hq (pushedBy_left_origin x.val q n h).2
  change birthUpdate x.val q _ 0 = x.val _ 0
  simp [birthUpdate,hn]

private theorem pushedBy_self {N : ℕ} (x : RawArray N) (q : Slot N) : pushedBy x q q := by
  refine ⟨le_rfl,by simp,?_⟩
  intro s hqs hsq hsi
  have hs : s.1 = q.1 := Fin.ext (by omega)
  cases s with
  | mk sn si =>
    dsimp only at hs
    subst sn
    have hi : si = q.2 := Fin.ext (by simpa using hsi)
    subst si
    simp

/-- Left clocks consult only the old left neighbour for blocking, and no
other clock can reach that left-edge particle. -/
theorem birthArray_left_congr {N : ℕ} (x y : Array N)
    (he : leftEdgeState x = leftEdgeState y) (q : Slot N) :
    leftEdgeState (birthArray x q) = leftEdgeState (birthArray y q) := by
  have hv := leftEdgeState_column_eq x y he
  by_cases hq : q.2.val = 0
  · have hq' : q.2 = 0 := Fin.ext hq
    have hb : lowerRight x.val q = lowerRight y.val q := by
      unfold lowerRight
      split_ifs
      · congr 1
        have hi : (⟨q.2.val,by omega⟩ : Fin (q.1.val-1+1)) = 0 := Fin.ext hq
        simp only [hi,hv]
      · rfl
    have hstart : x.val q.1 q.2 = y.val q.1 q.2 := by simpa only [hq'] using hv q.1
    apply Subtype.ext
    funext i
    let n : Fin N := ⟨N-1-i.val,by have := i.isLt; omega⟩
    have hp : pushedBy x.val q ⟨n,0⟩ ↔ pushedBy y.val q ⟨n,0⟩ := by
      by_cases hn : q.1 = n
      · have heq : (⟨n,0⟩ : Slot N) = q := by
          apply Sigma.ext hn.symm
          exact (Fin.heq_ext_iff (congrArg (fun r : Fin N => r.val+1) hn.symm)).2 hq.symm
        rw [heq]
        exact iff_of_true (pushedBy_self x.val q) (pushedBy_self y.val q)
      · exact iff_of_false (fun h => hn (pushedBy_left_origin x.val q n h).1)
          (fun h => hn (pushedBy_left_origin y.val q n h).1)
    change birthUpdate x.val q n 0 = birthUpdate y.val q n 0
    simp only [birthUpdate,hb,hstart,hp,hv]
  · rw [birthArray_left_interior x q hq,birthArray_left_interior y q hq,he]

end InhomogeneousModels
