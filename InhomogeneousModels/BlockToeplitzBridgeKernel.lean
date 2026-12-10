module

public import InhomogeneousModels.BlockToeplitzBridge
public import InhomogeneousModels.FiniteRowPropagator
public import InhomogeneousModels.ScalarDiscrete

/-! Equation (141) in source orientation, using chronological matrix-symbol products. -/

@[expose] public section

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BlockToeplitzBridge

open BlockToeplitz
open DetStructures.EynardMehta (LevelSite)

/-- The chronological product of `len` symbols starting at time `s`. -/
def symbolSegment {d : ℕ} (f : ℕ → Symbol d) (s : ℕ) : ℕ → Symbol d
  | 0 => fun _ => 1
  | len+1 => fun z => symbolSegment f s len z * f (s+len) z

/-- The source product f_s f_(s+1) ⋯ f_(t-1), with the empty product at s=t. -/
def intervalSymbol {d : ℕ} (f : ℕ → Symbol d) (s t : ℕ) : Symbol d :=
  symbolSegment f s (t-s)

theorem symbolSegment_zero_start {d : ℕ} (f : ℕ → Symbol d) (k : ℕ) :
    symbolSegment f 0 (k+1) = symbolPrefix f k := by
  induction k with
  | zero => funext z; simp [symbolSegment, symbolPrefix]
  | succ k ih =>
    change (fun z => symbolSegment f 0 (k+1) z * f (0+(k+1)) z) =
      (fun z => symbolPrefix f k z * f (k+1) z)
    rw [ih, Nat.zero_add]

theorem intervalSymbol_zero_start {d : ℕ} (f : ℕ → Symbol d) (k : ℕ) :
    intervalSymbol f 0 (k+1) = symbolPrefix f k := by
  simpa only [intervalSymbol, Nat.sub_zero] using symbolSegment_zero_start f k

theorem holomorphic_symbolSegment {d : ℕ} {R : ℝ} {f : ℕ → Symbol d} {s k : ℕ}
    (hf : ∀ i<k, Holomorphic R (f (s+i))) : Holomorphic R (symbolSegment f s k) := by
  induction k with
  | zero =>
    intro i j
    exact differentiableOn_const _
  | succ k ih =>
    exact holomorphic_mul (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf k (Nat.lt_succ_self k))

theorem holomorphic_intervalSymbol {d : ℕ} {R : ℝ} {f : ℕ → Symbol d} {s t : ℕ}
    (hf : ∀ i<t, Holomorphic R (f i)) : Holomorphic R (intervalSymbol f s t) :=
  holomorphic_symbolSegment (fun i hi => hf (s+i) (by omega))

private theorem flat_one {a : Rates} {R : ℝ} {C : Contour} (hR : 0<R)
    (hC : RateContour a R C) {d : ℕ} [NeZero d] (x y : ℕ) :
    flat a C (d := d) (fun _ => 1) x y = if x=y then 1 else 0 := by
  let e := Nat.divModEquiv d
  let u : Index d := e x
  let v : Index d := e y
  change toeplitz a C (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) u.2 v.2) u.1 v.1 = _
  have he : x=y ↔ u=v := e.injective.eq_iff.symm
  by_cases hr : u.2=v.2
  · have hf : (fun _ : ℂ => (1 : Matrix (Fin d) (Fin d) ℂ) u.2 v.2) =
        bernoulliSymbol 0 := by funext z; simp [Matrix.one_apply, hr, bernoulliSymbol]
    have hx : x=y ↔ u.1=v.1 := by simp [he, Prod.ext_iff, hr]
    rw [hf, lemma312 a R C hR hC 0]
    by_cases hy : u.1 = v.1
    · simp [bernoulliMass, hy, hx.mpr hy]
    · simp [bernoulliMass, Ne.symm hy, mt hx.mp hy]
  · have hxy : x≠y := fun h => hr (congrArg Prod.snd (he.mp h))
    simp [hr, hxy, toeplitz, Contour.integral_zero]

/-- The exact finite window contains all convolution terms needed at its targets. -/
theorem transition_eq_intervalSymbol {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M s t : ℕ)
    (hf : ∀ i<t+1, Holomorphic R (f i)) :
    FiniteRowEynardMehta.transition (transitionMatrix a C f N M) s t =
      Matrix.of (fun i j => flat a C (intervalSymbol f (s+1) (t+1)) i.val j.val) := by
  have hadvance : ∀ k, (∀ i<k, Holomorphic R (f (s+1+i))) →
      FiniteRowEynardMehta.advance (transitionMatrix a C f N M) s k =
        Matrix.of (fun i j => flat a C (symbolSegment f (s+1) k) i.val j.val) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [FiniteRowEynardMehta.advance]
      ext i j
      rw [Matrix.one_apply]
      change (if i=j then 1 else 0) = flat a C (fun _ => 1) i.val j.val
      rw [flat_one (a.spread_nonneg.trans_lt hR) hC]
      simp only [Fin.val_inj]
    | succ k ih =>
      intro hg
      have hg' : ∀ i<k, Holomorphic R (f (s+1+i)) := fun i hi => hg i (Nat.lt_succ_of_lt hi)
      rw [FiniteRowEynardMehta.advance, ih hg']
      ext i j
      rw [Matrix.mul_apply]
      have he : s+k+1 = s+1+k := by omega
      change (∑ z : Fin (cutoff d N M), flat a C (symbolSegment f (s+1) k) i.val z.val *
        flat a C (f (s+k+1)) z.val j.val) =
        flat a C (symbolSegment f (s+1) (k+1)) i.val j.val
      rw [he]
      calc
        _ = compose (flat a C (symbolSegment f (s+1) k)) (flat a C (f (s+1+k))) i.val j.val :=
          (flat_compose_finite hC (hg k (Nat.lt_succ_self k)) (M+N) i.val j.val j.isLt).symm
        _ = _ := flat_compose hR hC (holomorphic_symbolSegment hg')
          (hg k (Nat.lt_succ_self k)) _ _
  simpa only [FiniteRowEynardMehta.transition, intervalSymbol, Nat.add_sub_add_right] using
    hadvance (t-s) (fun i hi => hf (s+1+i) (by omega))

private theorem finiteBackward_eq_intervalSymbol {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (r : Fin (m+1)) (x : Fin (cutoff d N M)) (μ : Fin (d*N)) :
    (FiniteRowEynardMehta.blockBackward (m := m) (transitionMatrix a C f N M)
      (terminalMatrix a C f N M m)) (r,x) μ =
        flat a C (intervalSymbol f (r.val+1) (m+2)) x.val (d*M+μ.val) := by
  change (FiniteRowEynardMehta.transition (transitionMatrix a C f N M) r.val m *
    terminalMatrix a C f N M m) x μ = _
  rw [transition_eq_intervalSymbol hR hC N M r.val m (fun i hi => hf i hi.le), Matrix.mul_apply]
  change (∑ z : Fin (cutoff d N M), flat a C (intervalSymbol f (r.val+1) (m+1)) x.val z.val *
    flat a C (f (m+1)) z.val (d*M+μ.val)) =
    flat a C (intervalSymbol f (r.val+1) (m+2)) x.val (d*M+μ.val)
  have he : (fun z => intervalSymbol f (r.val+1) (m+1) z * f (m+1) z) =
      intervalSymbol f (r.val+1) (m+2) := by
    have hr : r.val≤m := Nat.le_of_lt_succ r.isLt
    have hlen : m+2-(r.val+1)=(m+1-(r.val+1))+1 := by omega
    have hidx : r.val+1+(m+1-(r.val+1))=m+1 := by omega
    simp only [intervalSymbol, hlen, symbolSegment, hidx]
  calc
    _ = compose (flat a C (intervalSymbol f (r.val+1) (m+1)))
          (flat a C (f (m+1))) x.val (d*M+μ.val) :=
      (flat_compose_finite hC (hf (m+1) le_rfl) (M+N) _ _ (terminal_lt_cutoff d N M μ)).symm
    _ = _ := by
      rw [flat_compose hR hC (holomorphic_intervalSymbol (fun i hi => hf i hi.le))
        (hf (m+1) le_rfl), he]

/-- Equation (141), with source time `r+1` and arbitrary flattened sites. -/
def sourceKernel {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) (q u : Fin (m+1) × ℕ) : ℂ :=
  (if u.1<q.1 then -flat a C (intervalSymbol f (u.1.val+1) (q.1.val+1)) u.2 q.2 else 0) +
    ∑ κ : Fin (d*N), ∑ μ : Fin (d*N),
      flat a C (intervalSymbol f 0 (q.1.val+1)) κ.val q.2 *
        (gram a C f N M m)⁻¹ μ κ *
        flat a C (intervalSymbol f (u.1.val+1) (m+2)) u.2 (d*M+μ.val)

/-- The finite bridge kernel agrees entrywise with the source (141). -/
theorem kernel_eq_sourceKernel {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (q u : LevelSite (m+1) (cutoff d N M)) :
    kernel a C f N M m q u = sourceKernel a C f N M m (q.1,q.2.val) (u.1,u.2.val) := by
  rw [kernel, Matrix.transpose_apply, receivingKernel, FiniteRowEynardMehta.kernel_apply,
    finiteGram_eq_gram hR hC N M m hf]
  have htran := transition_eq_intervalSymbol hR hC N M u.1.val q.1.val
    (fun i hi => hf i (by have := q.1.isLt; omega))
  rw [htran]
  unfold sourceKernel
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro κ _
  have hh := finiteForward_eq_symbolPrefix hR hC N M q.1.val
    (fun i hi => hf i (by have := q.1.isLt; omega))
  simp only [FiniteRowEynardMehta.blockForward, hh, Matrix.of_apply, intervalSymbol_zero_start]
  apply Finset.sum_congr rfl
  intro μ _
  rw [finiteBackward_eq_intervalSymbol hR hC N M m hf]
  ring

end InhomogeneousModels.BlockToeplitzBridge
