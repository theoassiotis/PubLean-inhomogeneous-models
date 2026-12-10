module

public import DetStructures.Path.PoissonClock.Marginal
public import DetStructures.Path.PoissonClock.Erlang.Memoryless
public import Mathlib.Algebra.BigOperators.Fin

/-! Joint finite-dimensional count laws of the actual exponential renewal clock. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace DetStructures.Path.Clock

/-- Cumulative sum through the indicated interval. -/
def cumulative {α : Type*} [AddCommMonoid α] {m : ℕ} (v : Fin m → α) (i : Fin m) : α :=
  ∑ j : Fin m, if j ≤ i then v j else 0

@[simp] theorem cumulative_cons_zero {α : Type*} [AddCommMonoid α] {m : ℕ}
    (a : α) (v : Fin m → α) : cumulative (Fin.cons a v) 0 = a := by
  simp [cumulative]

@[simp] theorem cumulative_cons_succ {α : Type*} [AddCommMonoid α] {m : ℕ}
    (a : α) (v : Fin m → α) (i : Fin m) :
    cumulative (Fin.cons a v) i.succ = a + cumulative v i := by
  simp [cumulative, Fin.sum_univ_succ]

/-- Epoch inequalities encoding all count observations at cumulative interval times. -/
def jointEpochWindow {m : ℕ} (δ : Fin m → ℝ) (d : Fin m → ℕ) : Set Space :=
  {ω | ∀ i, epoch ω (cumulative d i) ≤ cumulative δ i ∧
    cumulative δ i < epoch ω (cumulative d i + 1)}

theorem measurableSet_jointEpochWindow {m : ℕ} (δ : Fin m → ℝ) (d : Fin m → ℕ) :
    MeasurableSet (jointEpochWindow δ d) := by
  unfold jointEpochWindow
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_epoch _) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_epoch _))

@[simp] theorem jointEpochWindow_zero (δ : Fin 0 → ℝ) (d : Fin 0 → ℕ) :
    jointEpochWindow δ d = univ := by
  ext ω
  simp [jointEpochWindow]

theorem mem_jointEpochWindow_cons {m : ℕ} (t : ℝ) (δ : Fin m → ℝ)
    (n : ℕ) (d : Fin m → ℕ) (ω : Space) :
    ω ∈ jointEpochWindow (Fin.cons t δ) (Fin.cons n d) ↔
    (epoch ω n ≤ t ∧ t < epoch ω (n + 1)) ∧
      ∀ i, epoch ω (n + cumulative d i) ≤ t + cumulative δ i ∧
        t + cumulative δ i < epoch ω (n + cumulative d i + 1) := by
  simp only [jointEpochWindow, mem_ofPred_eq, Fin.forall_fin_succ,
    cumulative_cons_zero, cumulative_cons_succ]

private theorem cumulative_nonneg {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (i : Fin m) : 0 ≤ cumulative δ i := by
  exact Finset.sum_nonneg fun j _ => by
    split
    · exact hδ j
    · exact le_rfl

/-- Renewal recursion simultaneously retaining every later count constraint. -/
theorem jointEpochWindow_succ_renewal {c : ℝ} (hc : 0 < c) {m : ℕ}
    (t : ℝ) (δ : Fin m → ℝ) (n : ℕ) (d : Fin m → ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      (jointEpochWindow (Fin.cons t δ) (Fin.cons (n + 1) d)) =
    ∫⁻ x, (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      (jointEpochWindow (Fin.cons (t - x) δ) (Fin.cons n d)) ∂expMeasure c := by
  let := isProbabilityMeasure_expMeasure hc
  let A : Set (ℝ × Space) := {p | p.2 ∈
    jointEpochWindow (Fin.cons (t - p.1) δ) (Fin.cons n d)}
  have hA : MeasurableSet A := by
    change MeasurableSet {p : ℝ × Space | ∀ i,
      epoch p.2 (cumulative (Fin.cons n d) i) ≤ cumulative (Fin.cons (t - p.1) δ) i ∧
      cumulative (Fin.cons (t - p.1) δ) i < epoch p.2 (cumulative (Fin.cons n d) i + 1)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    refine (measurableSet_le ((measurable_epoch _).comp measurable_snd) ?_).inter
      (measurableSet_lt ?_ ((measurable_epoch _).comp measurable_snd))
    all_goals cases i using Fin.cases <;> simp only [cumulative_cons_zero, cumulative_cons_succ] <;> fun_prop
  have hpre : (fun ω : Space => (ω 0, fun k : ℕ => ω (k + 1))) ⁻¹' A =
      jointEpochWindow (Fin.cons t δ) (Fin.cons (n + 1) d) := by
    ext ω
    simp only [mem_preimage, A, mem_ofPred_eq, mem_jointEpochWindow_cons]
    have hw (a : ℕ) (b : ℝ) :
        (epoch (fun k => ω (k + 1)) a ≤ b - ω 0 ∧
          b - ω 0 < epoch (fun k => ω (k + 1)) (a + 1)) ↔
        (epoch ω (a + 1) ≤ b ∧ b < epoch ω (a + 1 + 1)) := by
      rw [epoch_head_tail ω a, epoch_head_tail ω (a + 1)]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    constructor
    · rintro ⟨hh, hrest⟩
      refine ⟨(hw n t).1 hh, ?_⟩
      intro i
      have hi := hrest i
      rw [show t - ω 0 + cumulative δ i = (t + cumulative δ i) - ω 0 by ring] at hi
      have hh := (hw (n + cumulative d i) (t + cumulative δ i)).1 hi
      simpa only [show n + 1 + cumulative d i = n + cumulative d i + 1 by omega] using hh
    · rintro ⟨hh, hrest⟩
      refine ⟨(hw n t).2 hh, ?_⟩
      intro i
      have hi := hrest i
      rw [show n + 1 + cumulative d i = n + cumulative d i + 1 by omega] at hi
      have hh := (hw (n + cumulative d i) (t + cumulative δ i)).2 hi
      simpa only [show (t + cumulative δ i) - ω 0 = t - ω 0 + cumulative δ i by ring] using hh
  rw [← hpre, ← Measure.map_apply (by fun_prop) hA, head_tail_map hc,
    Measure.prod_apply hA]
  rfl

theorem epoch_shiftHead_succ (t : ℝ) (ω : Space) (n : ℕ) :
    epoch (shiftHead t ω) (n + 1) = epoch ω (n + 1) - t := by
  rw [epoch_head_tail, epoch_head_tail, shiftHead_zero]
  simp only [shiftHead_succ]
  ring

/-- On a zero first count, the complete remaining observation event is an event of
    the exponential residual clock. -/
theorem jointEpochWindow_zero_cons {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) :
    jointEpochWindow (Fin.cons t δ) (Fin.cons 0 d) =
      {ω : Space | t < ω 0} ∩ (shiftHead t) ⁻¹' (jointEpochWindow δ d) := by
  ext ω
  rw [mem_jointEpochWindow_cons]
  simp only [epoch_zero, epoch_succ, zero_add, ht, true_and,
    mem_inter_iff, mem_ofPred_eq, mem_preimage, jointEpochWindow]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have hi := cumulative_nonneg hδ i
  cases hn : cumulative d i with
  | zero => simp [epoch_zero, hi, add_nonneg ht hi]; constructor <;> intro h <;> linarith
  | succ n =>
    simp only [epoch_shiftHead_succ, shiftHead_succ]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The probability of a whole joint epoch window after a zero first count. -/
theorem measure_jointEpochWindow_zero_cons {c : ℝ} (hc : 0 < c) {m : ℕ}
    (t : ℝ) (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      (jointEpochWindow (Fin.cons t δ) (Fin.cons 0 d)) =
    erlangMass c 0 t *
      (Measure.infinitePi (fun _ : ℕ => expMeasure c)) (jointEpochWindow δ d) := by
  by_cases ht : 0 ≤ t
  · rw [jointEpochWindow_zero_cons ht δ hδ d,
      measure_shiftHead_preimage hc ht (measurableSet_jointEpochWindow δ d)]
    simp [erlangMass, ht]
  · have he : jointEpochWindow (Fin.cons t δ) (Fin.cons 0 d) = ∅ := by
      ext ω
      simp only [mem_jointEpochWindow_cons, epoch_zero, ht, false_and,
        mem_empty_iff_false]
    simp [he, erlangMass, ht]

/-- Joint finite-dimensional arrival-count masses, with every increment retained.
The first interval may be negative; its mass and the event are then both zero. -/
theorem measure_jointEpochWindow_cons {c : ℝ} (hc : 0 < c) (m : ℕ)
    (t : ℝ) (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (n : ℕ) (d : Fin m → ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      (jointEpochWindow (Fin.cons t δ) (Fin.cons n d)) =
      erlangMass c n t * ∏ i, erlangMass c (d i) (δ i) := by
  induction m generalizing t n with
  | zero =>
    have he : jointEpochWindow (Fin.cons t δ) (Fin.cons n d) =
        {ω : Space | epoch ω n ≤ t ∧ t < epoch ω (n + 1)} := by
      ext ω
      simp [mem_jointEpochWindow_cons]
    simpa [he] using epoch_interval_eq_erlangMass hc n t
  | succ m ihm =>
    have htail :
        (Measure.infinitePi (fun _ : ℕ => expMeasure c)) (jointEpochWindow δ d) =
          ∏ i, erlangMass c (d i) (δ i) := by
      rw [← Fin.cons_self_tail δ, ← Fin.cons_self_tail d]
      rw [ihm (δ 0) (Fin.tail δ) (fun i => hδ i.succ) (d 0) (Fin.tail d),
        Fin.prod_univ_succ]
      rfl
    induction n generalizing t with
    | zero => rw [measure_jointEpochWindow_zero_cons hc t δ hδ d, htail]
    | succ n ihn =>
      rw [jointEpochWindow_succ_renewal hc t δ n d]
      simp_rw [ihn]
      rw [lintegral_mul_const _ (by fun_prop), lintegral_erlangMass hc]

/-- The joint event factors into the Poisson masses of every time increment. -/
theorem measure_jointEpochWindow {c : ℝ} (hc : 0 < c) {m : ℕ}
    (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) :
    clockMeasure c (jointEpochWindow δ d) = ∏ i, erlangMass c (d i) (δ i) := by
  let := clockMeasure_probability hc
  cases m with
  | zero => simp [jointEpochWindow_zero]
  | succ m =>
    rw [← Fin.cons_self_tail δ, ← Fin.cons_self_tail d]
    rw [show clockMeasure c = Measure.infinitePi (fun _ : ℕ => expMeasure c) by rfl,
      measure_jointEpochWindow_cons hc m (δ 0) (Fin.tail δ)
        (fun i => hδ i.succ) (d 0) (Fin.tail d), Fin.prod_univ_succ]
    rfl

/-- Full finite-dimensional independent-increment mass law for the actual count.
It specifies every joint count observation, rather than pairwise marginals. -/
theorem measure_joint_count {c : ℝ} (hc : 0 < c) {m : ℕ}
    (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) :
    clockMeasure c {ω : Space | ∀ i, count (cumulative δ i) ω = cumulative d i} =
      ∏ i, ENNReal.ofReal (Real.exp (-c * δ i) * (c * δ i) ^ (d i) / (d i).factorial) := by
  have he : {ω : Space | ∀ i, count (cumulative δ i) ω = cumulative d i} =ᵐ[clockMeasure c]
      jointEpochWindow δ d := by
    filter_upwards [ae_goodClock hc] with ω hω
    apply propext
    apply forall_congr'
    intro i
    exact count_eq_iff hω (cumulative_nonneg hδ i) (cumulative d i)
  rw [measure_congr he, measure_jointEpochWindow hc δ hδ d]
  apply Finset.prod_congr rfl
  intro i _
  simp [erlangMass, hδ i]

end DetStructures.Path.Clock
