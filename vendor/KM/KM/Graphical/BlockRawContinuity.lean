module

public import KM.Graphical.BlockRawQuiet
public import KM.Graphical.BlockRawHistory
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Quiet diagonal probabilities and Chapman–Kolmogorov imply continuity
in the physical observation times, including coincident observations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace KM.Graphical.BlockRawHistory

open BlockRawKernel BlockKernels
variable {α : Type*}

/-- An initial stochastic step changes a later entry by at most the
probability of leaving that initial state. -/
theorem bind_entry_abs_sub_le (p : PMF α) (Q : α → PMF α) (a b : α) :
    |((p.bind Q) b).toReal - (Q a b).toReal| ≤ 1 - (p a).toReal := by
  classical
  let rest (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, if x = a then 0 else f x
  have hp : p a + rest p = 1 := (ENNReal.tsum_eq_add_tsum_ite a).symm.trans p.tsum_coe
  have hr : rest p ≠ ∞ := by
    intro h
    simp [h] at hp
  have hpr : (rest p).toReal = 1 - (p a).toReal := by
    have h := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_add (p.apply_ne_top a) hr, ENNReal.toReal_one] at h
    linarith
  have hbind : (p.bind Q) b = p a * Q a b + rest (fun x => p x * Q x b) := by
    rw [PMF.bind_apply]
    exact ENNReal.tsum_eq_add_tsum_ite a
  have hrest : rest (fun x => p x * Q x b) ≤ rest p := by
    apply ENNReal.tsum_le_tsum
    intro x
    split_ifs
    · rfl
    · simpa only [mul_one] using (mul_le_mul_right (PMF.coe_le_one (Q x) b) (p x))
  have hreal (x : α) : (Q x b).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (Q x) b))
  have hu : ((p.bind Q) b).toReal ≤ (Q a b).toReal + (rest p).toReal := by
    have he : (p.bind Q) b ≤ Q a b + rest p := by
      rw [hbind]
      apply add_le_add _ hrest
      simpa only [one_mul] using (mul_le_mul_left (PMF.coe_le_one p a) (Q a b))
    have hf : Q a b + rest p ≠ ∞ := ENNReal.add_ne_top.mpr ⟨(Q a).apply_ne_top b, hr⟩
    have hh := ENNReal.toReal_mono hf he
    rw [ENNReal.toReal_add ((Q a).apply_ne_top b) hr] at hh
    exact hh
  have hl : (p a).toReal * (Q a b).toReal ≤ ((p.bind Q) b).toReal := by
    rw [← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono ((p.bind Q).apply_ne_top b)
    rw [hbind]
    exact le_self_add
  have hpl : 0 ≤ 1 - (p a).toReal := hpr ▸ ENNReal.toReal_nonneg
  have hprod : (1 - (p a).toReal) * (Q a b).toReal ≤ 1 - (p a).toReal :=
    mul_le_of_le_one_right hpl (hreal a)
  rw [hpr] at hu
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A common modulus of continuity, depending only on the initial state,
works for every terminal state and at every duration. -/
theorem semigroup_entry_abs_sub_le (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t a, (P s a).bind (P t) = P (s+t) a)
    (t s : ℝ≥0) (a b : α) :
    |(P t a b).toReal - (P s a b).toReal| ≤ 1 - (P (nndist t s) a a).toReal := by
  rcases le_total s t with h | h
  · rw [NNReal.nndist_eq, tsub_eq_zero_of_le h, max_eq_left (show (0:ℝ≥0) ≤ t-s from bot_le)]
    have he : (t - s) + s = t := tsub_add_cancel_of_le h
    simpa only [hCK, he] using bind_entry_abs_sub_le (P (t-s) a) (P s) a b
  · rw [NNReal.nndist_eq, tsub_eq_zero_of_le h, max_eq_right (show (0:ℝ≥0) ≤ s-t from bot_le), abs_sub_comm]
    have he : (s - t) + t = s := tsub_add_cancel_of_le h
    simpa only [hCK, he] using bind_entry_abs_sub_le (P (s-t) a) (P t) a b

/-- Right diagonal continuity at zero upgrades to continuity of every
entry on the entire nonnegative time axis. -/
theorem continuous_semigroup_entries (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t a, (P s a).bind (P t) = P (s+t) a)
    (h0 : ∀ a, Tendsto (fun t => (P t a a).toReal) (𝓝 0) (𝓝 1)) (a b : α) :
    Continuous (fun t => (P t a b).toReal) := by
  apply continuous_iff_continuousAt.2
  intro s
  change Tendsto (fun t => (P t a b).toReal) (𝓝 s) (𝓝 ((P s a b).toReal))
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : Tendsto (fun t : ℝ≥0 => nndist t s) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => nndist t s) :=
      continuous_nndist.comp (continuous_id.prodMk continuous_const)
    simpa only [nndist_self] using (hc.continuousAt.tendsto :
      Tendsto (fun t : ℝ≥0 => nndist t s) (𝓝 s) (𝓝 (nndist s s)))
  have hr : Tendsto (fun t : ℝ≥0 => 1 - (P (nndist t s) a a).toReal) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub ((h0 a).comp hdist) :
      Tendsto (fun t : ℝ≥0 => 1 - (P (nndist t s) a a).toReal) (𝓝 s) (𝓝 (1-1)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => dist_nonneg)
  intro t
  simpa only [Real.dist_eq] using semigroup_entry_abs_sub_le P hCK t s a b

private theorem diag_tendsto_of_quiet (f : ℝ≥0 → ℝ≥0∞) (c : ℝ)
    (hq : ∀ t : ℝ≥0, ENNReal.ofReal (Real.exp (-c * (t:ℝ))) ≤ f t) (hf : ∀ t, f t ≤ 1) :
    Tendsto (fun t => (f t).toReal) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (fun t : ℝ≥0 => Real.exp (-c * (t:ℝ))) := by fun_prop
  have hlow : Tendsto (fun t : ℝ≥0 => Real.exp (-c * (t:ℝ))) (𝓝 0) (𝓝 1) := by
    simpa using (hcont.continuousAt.tendsto :
      Tendsto (fun t : ℝ≥0 => Real.exp (-c * (t:ℝ))) (𝓝 0) (𝓝 (Real.exp (-c * ((0:ℝ≥0):ℝ)))))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro t
    dsimp only
    rw [← ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact ENNReal.toReal_mono ((hf t).trans_lt ENNReal.one_lt_top).ne (hq t)
  · intro t
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hf t)

theorem continuous_upRow_entry (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : Option (UpState R n)) : Continuous (fun t => (upRow R hA t a b).toReal) := by
  apply continuous_semigroup_entries (upRow R hA) (upRow_bind R hA)
  intro x
  cases x with
  | none => simp [upRow, PMF.pure_apply]
  | some x =>
    exact diag_tendsto_of_quiet _ _ (upRow_quiet_bound R hA x) (fun t => PMF.coe_le_one _ _)

theorem continuous_sameRow_entry (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : Option (SameState R n)) : Continuous (fun t => (sameRow R hA t a b).toReal) := by
  apply continuous_semigroup_entries (sameRow R hA) (sameRow_bind R hA)
  intro x
  cases x with
  | none => simp [sameRow, PMF.pure_apply]
  | some x =>
    exact diag_tendsto_of_quiet _ _ (sameRow_quiet_bound R hA x) (fun t => PMF.coe_le_one _ _)

/-- Simultaneous limits of a finite list of observation durations give the
corresponding probability at the limiting durations. -/
theorem continuous_historyPMF (P : ℝ≥0 → α → PMF α)
    (hP : ∀ a b, Continuous (fun t => (P t a b).toReal)) (a : α) {m : ℕ} (ys : Fin m → α) :
    Continuous (fun ts : Fin m → ℝ≥0 =>
      (historyPMF P a (List.ofFn ts) (List.ofFn ys)).toReal) := by
  induction m generalizing a with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp only [List.ofFn_succ, historyPMF_cons_mass, ENNReal.toReal_mul]
    apply Continuous.mul ((hP a (ys 0)).comp (continuous_apply 0))
    apply (ih (ys 0) (fun i => ys i.succ)).comp
    exact continuous_pi fun i => continuous_apply i.succ

/-- Diagonal probabilities tending to one imply vanishing disagreement
in the actual trace law. The starting law can have infinite support. -/
theorem measure_disagreement_tendsto {Ω : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : PMF α) (Q : ℕ → α → PMF α)
    (f : Ω → α) (g : ℕ → Ω → α) (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hpair : ∀ n x, μ {ω | f ω = x ∧ g n ω = x} = p x * Q n x x)
    (hQ : ∀ x, Tendsto (fun n => (Q n x x).toReal) atTop (𝓝 1)) :
    Tendsto (fun n => μ {ω | g n ω ≠ f ω}) atTop (𝓝 0) := by
  let A (n : ℕ) (x : α) : Set Ω := {ω | f ω = x ∧ g n ω = x}
  have hmass (n : ℕ) : μ {ω | g n ω = f ω} = ∑' x, p x * Q n x x := by
    have he : {ω | g n ω = f ω} = ⋃ x, A n x := by ext ω; simp [A, Set.mem_iUnion]
    have hAm (x : α) : MeasurableSet (A n x) :=
      (measurableSet_eq_fun hf measurable_const).inter (measurableSet_eq_fun (hg n) measurable_const)
    have hd : Pairwise fun x y => Disjoint (A n x) (A n y) := by
      intro x y hxy
      exact Set.disjoint_left.2 fun ω hx hy => hxy (hx.1.symm.trans hy.1)
    rw [he, measure_iUnion hd hAm]
    exact tsum_congr (hpair n)
  have hT : Tendsto (fun n : ℕ => ∑' x, (p x).toReal * (Q n x x).toReal) atTop (𝓝 1) := by
    have hbd : Summable (fun x => (p x).toReal) := ENNReal.summable_toReal (by rw [p.tsum_coe]; simp)
    have hh := tendsto_tsum_of_dominated_convergence (f := fun n x => (p x).toReal * (Q n x x).toReal)
      (g := fun x => (p x).toReal) hbd (fun x => by simpa using (hQ x).const_mul (p x).toReal) ?_
    · have hp : ∑' x, (p x).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
      rwa [hp] at hh
    · exact Eventually.of_forall fun n x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (Q n x) x)
  have hreal (n : ℕ) : (μ {ω | g n ω ≠ f ω}).toReal =
      1 - ∑' x, (p x).toReal * (Q n x x).toReal := by
    have he : {ω | g n ω ≠ f ω} = {ω | g n ω = f ω}ᶜ := rfl
    change μ.real {ω | g n ω ≠ f ω} = _
    rw [he, probReal_compl_eq_one_sub (measurableSet_eq_fun (hg n) hf), measureReal_def,
      hmass, ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (p.apply_ne_top x)
        ((Q n x).apply_ne_top x))]
    simp only [ENNReal.toReal_mul]
  have h := ENNReal.tendsto_ofReal (hT.const_sub 1)
  simpa only [sub_self, ENNReal.ofReal_zero, ← hreal, ENNReal.ofReal_toReal (measure_ne_top μ _),
    Function.comp_def] using h

end KM.Graphical.BlockRawHistory
