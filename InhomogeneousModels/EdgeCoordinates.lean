module

public import InhomogeneousModels.Edges
public import InhomogeneousModels.ScalarToeplitz
public import Mathlib.Order.Fin.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

private theorem rightEdge_strictMono_succ {N : ℕ} (z : Array (N + 1)) : StrictMono (rightEdge z) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (z.property.2 i.val (Nat.succ_lt_succ i.isLt) (Fin.last i.val)).2

private theorem leftEdge_monotone_succ {N : ℕ} (z : Array (N + 1)) : Monotone (leftEdge z) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hn : (N - (i.val + 1)) + 1 < N + 1 := by have := i.isLt; omega
  have h := (z.property.2 (N - (i.val + 1)) hn 0).1
  change z.val ⟨N + 1 - 1 - i.val, _⟩ 0 ≤ z.val ⟨N + 1 - 1 - (i.val + 1), _⟩ 0
  have h' : z.val ⟨(N - (i.val + 1)) + 1, hn⟩ 0 ≤
      z.val ⟨N - (i.val + 1), by omega⟩ 0 := h
  convert h' using 1
  · exact congrArg (fun n : Fin (N + 1) => z.val n 0) (Fin.ext (by
      change N + 1 - 1 - i.val = (N - (i.val + 1)) + 1
      have := i.isLt
      omega))
  · exact congrArg (fun n : Fin (N + 1) => z.val n 0) (Fin.ext (by
      change N + 1 - 1 - (i.val + 1) = N - (i.val + 1)
      omega))

theorem rightEdge_strictMono {N : ℕ} (z : Array N) : StrictMono (rightEdge z) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N => exact rightEdge_strictMono_succ z

theorem leftEdge_monotone {N : ℕ} (z : Array N) : Monotone (leftEdge z) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N => exact leftEdge_monotone_succ z

/-- The legal lift with constant columns, realizing any strictly increasing right edge. -/
def rightEdgeLift {N : ℕ} (x : W N) : Array N :=
  ⟨(fun n i => x.val ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt n.isLt)⟩),
    ⟨(fun n i j hij => x.property hij), by
      intro n hn i
      exact ⟨le_rfl, x.property (show (i.val : ℕ) < i.val + 1 from Nat.lt_succ_self _)⟩⟩⟩

@[simp] theorem rightEdge_rightEdgeLift {N : ℕ} (x : W N) : rightEdge (rightEdgeLift x) = x.val := by
  funext i
  rfl

/-- The legal lift whose diagonals carry the reversed weak edge.
The added column index makes every row strict. -/
def leftEdgeLift {N : ℕ} (x : WeakW N) : Array N := by
  let z : RawArray N := fun n i => x.val ⟨N - 1 - n.val + i.val, by
    have := n.isLt
    have := i.isLt
    omega⟩ + i.val
  refine ⟨z, ?_, ?_⟩
  · intro n i j hij
    have hle : x.val ⟨N - 1 - n.val + i.val, by have := n.isLt; have := i.isLt; omega⟩ ≤
        x.val ⟨N - 1 - n.val + j.val, by have := n.isLt; have := j.isLt; omega⟩ :=
      x.property (by change N - 1 - n.val + i.val ≤ N - 1 - n.val + j.val; omega)
    change _ + i.val < _ + j.val
    change i.val < j.val at hij
    omega
  · intro n hn i
    have hnN : n < N := by omega
    have heq : N - 1 - (n + 1) + (i.val + 1) = N - 1 - n + i.val := by omega
    constructor
    · change x.val ⟨N - 1 - (n + 1) + i.val, _⟩ + i.val ≤
        x.val ⟨N - 1 - n + i.val, _⟩ + i.val
      exact Nat.add_le_add_right (x.property (by
        change N - 1 - (n + 1) + i.val ≤ N - 1 - n + i.val
        omega)) _
    · change x.val ⟨N - 1 - n + i.val, _⟩ + i.val <
        x.val ⟨N - 1 - (n + 1) + (i.val + 1), _⟩ + (i.val + 1)
      simp only [heq]
      omega

@[simp] theorem leftEdge_leftEdgeLift {N : ℕ} (x : WeakW N) : leftEdge (leftEdgeLift x) = x.val := by
  funext i
  dsimp only [leftEdge, leftEdgeLift]
  change x.val ⟨N - 1 - (N - 1 - i.val) + 0, _⟩ + 0 = x.val i
  simp only [Nat.add_zero]
  exact congrArg x.val (Fin.ext (by
    change N - 1 - (N - 1 - i.val) = i.val
    have := i.isLt
    omega))

/-- The two legal-lift clauses in Theorem 9.5's `EdgeTransitions`, on the literal chambers. -/
theorem edgeTransitions_legal_lifts (N : ℕ) :
    (∀ x : W (N + 1), ∃ z : Array (N + 1), rightEdge z = x.val) ∧
      (∀ x : WeakW (N + 1), ∃ z : Array (N + 1), leftEdge z = x.val) := by
  exact ⟨fun x => ⟨rightEdgeLift x, rightEdge_rightEdgeLift x⟩,
    fun x => ⟨leftEdgeLift x, leftEdge_leftEdgeLift x⟩⟩

/-- The right inverse order kernel acts by a literal two-point difference. -/
theorem compose_psiRightInv_apply (a : Rates) (f : ℕ → ℕ → ℂ) (x y : ℕ) :
    compose (psiRightInv a) f x y =
      (a.atSite x : ℂ) * (f x y - f (x + 1) y) := by
  classical
  have hs (z : ℕ) : Summable (fun n => (a.atSite x : ℂ) * delta z n * f n y) := by
    apply (hasSum_single z (fun n hn => ?_)).summable
    simp [delta, Ne.symm hn]
  unfold compose psiRightInv
  simp only [mul_sub, sub_mul]
  rw [(hs x).tsum_sub (hs (x + 1))]
  simp [delta]

/-- The left-edge forward difference also has finite two-point support. -/
theorem compose_psiLeftInv_apply (a : Rates) (f : ℕ → ℕ → ℂ) (x y : ℕ) :
    compose (psiLeftInv a) f x y =
      (a.atSite x : ℂ) * (f (x + 1) y - f x y) := by
  classical
  have hs (z : ℕ) : Summable (fun n => (a.atSite x : ℂ) * delta z n * f n y) := by
    apply (hasSum_single z (fun n hn => ?_)).summable
    simp [delta, Ne.symm hn]
  unfold compose psiLeftInv
  simp only [mul_sub, sub_mul]
  rw [(hs (x + 1)).tsum_sub (hs x)]
  simp [delta]

/-- Lemma 9.3's right-edge inverse identity, including the zero site. -/
theorem psiRightInv_compose_psiRight (a : Rates) (x y : ℕ) :
    compose (psiRightInv a) (psiRight a) x y = (delta x y : ℂ) := by
  rw [compose_psiRightInv_apply]
  by_cases hxy : x = y
  · subst y
    simp [psiRight, delta, a.atSite_ne_zero]
  · by_cases hlt : x < y
    · simp [psiRight, delta, hxy, hlt.le, Nat.succ_le_of_lt hlt]
    · have hyx : y < x := by omega
      simp [psiRight, delta, hxy, not_le.mpr hyx, show ¬x + 1 ≤ y by omega]

/-- Lemma 9.3's left inverse identity on ℕ. The opposite composition has
the boundary correction at zero; this is the stated one-sided inverse. -/
theorem psiLeftInv_compose_psiLeft (a : Rates) (x y : ℕ) :
    compose (psiLeftInv a) (psiLeft a) x y = (delta x y : ℂ) := by
  rw [compose_psiLeftInv_apply]
  by_cases hxy : x = y
  · subst y
    simp [psiLeft, delta, a.atSite_ne_zero]
  · by_cases hlt : y < x
    · simp [psiLeft, delta, hxy, hlt, show y < x + 1 by omega]
    · have hxy' : x < y := by omega
      simp [psiLeft, delta, hxy, not_lt.mpr hxy'.le, show ¬y < x + 1 by omega]

                                                                                 
theorem psiLeft_compose_psiLeftInv (a : Rates) (x y : ℕ) :
    compose (psiLeft a) (psiLeftInv a) x y = (delta x y : ℂ) - delta 0 y := by
  classical
  have hterm (z : ℕ) (hz : z < x) : psiLeft a x z * psiLeftInv a z y =
      (delta (z + 1) y : ℂ) - delta z y := by
    simp only [psiLeft, hz, ite_true, psiLeftInv]
    rw [← mul_assoc, inv_mul_cancel₀ (a.atSite_ne_zero z), one_mul]
  have hsum (n : ℕ) : (∑ z ∈ Finset.range n, ((delta (z + 1) y : ℂ) - delta z y)) =
      (delta n y : ℂ) - delta 0 y := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  unfold compose
  rw [tsum_eq_sum (s := Finset.range x)]
  · calc
      _ = ∑ z ∈ Finset.range x, ((delta (z + 1) y : ℂ) - delta z y) :=
        Finset.sum_congr rfl (fun z hz => hterm z (Finset.mem_range.mp hz))
      _ = _ := hsum x
  · intro z hz
    have hzx : ¬z < x := by simpa only [Finset.mem_range] using hz
    simp [psiLeft, hzx]

end InhomogeneousModels
