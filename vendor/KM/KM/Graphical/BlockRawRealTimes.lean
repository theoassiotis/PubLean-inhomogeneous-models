module

public import KM.Graphical.BlockRawContinuity
public import KM.Graphical.BlockRawAtoms
public import KM.PathSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous-time atoms are recovered from the ordered rational atoms by
right continuity of the actual paths and continuity of the raw semigroups. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace KM.Graphical.BlockRawHistory

open BlockRawFiniteLaw

/-- Rational times strictly to the right, with error at most twice the
reciprocal mesh size. -/
def rationalRight (t : ℝ) (N : ℕ) : ℚ :=
  ((⌈((N:ℝ)+1)*t⌉ : ℤ) + (1 : ℚ)) / ((N:ℚ)+1)

theorem rationalRight_gt (t : ℝ) (N : ℕ) : t < (rationalRight t N : ℝ) := by
  push_cast [rationalRight]
  have hpos : (0:ℝ) < (N:ℝ)+1 := by positivity
  apply (lt_div_iff₀ hpos).2
  linarith [Int.le_ceil (((N:ℝ)+1)*t)]

theorem rationalRight_lt (t : ℝ) (N : ℕ) :
    (rationalRight t N : ℝ) < t + 2 / ((N:ℝ)+1) := by
  push_cast [rationalRight]
  have hpos : (0:ℝ) < (N:ℝ)+1 := by positivity
  apply (div_lt_iff₀ hpos).2
  have hd : (2 : ℝ) / ((N:ℝ)+1) * ((N:ℝ)+1) = 2 := div_mul_cancel₀ _ hpos.ne'
  have he : (t + 2 / ((N:ℝ)+1)) * ((N:ℝ)+1) = t * ((N:ℝ)+1) + 2 := by
    rw [add_mul, hd]
  rw [he]
  linarith [Int.ceil_lt_add_one (((N:ℝ)+1)*t)]

theorem rationalRight_tendsto (t : ℝ) :
    Tendsto (fun N => (rationalRight t N : ℝ)) atTop (𝓝 t) := by
  have hu : Tendsto (fun N : ℕ => t + 2 / ((N:ℝ)+1)) atTop (𝓝 t) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa only [mul_one_div, mul_zero, add_zero] using h.const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun N => (rationalRight_gt t N).le) (fun N => (rationalRight_lt t N).le)

/-- Nonnegative real time represented by a rational to its right. -/
def approximatingTime (t : ℝ≥0) (N : ℕ) : ℝ≥0 := (rationalRight (t:ℝ) N : ℝ).toNNReal

theorem coe_approximatingTime (t : ℝ≥0) (N : ℕ) :
    (approximatingTime t N : ℝ) = (rationalRight (t:ℝ) N : ℝ) :=
  by rw [approximatingTime, Real.coe_toNNReal', max_eq_left (t.property.trans (rationalRight_gt t N).le)]

theorem approximatingTime_tendsto (t : ℝ≥0) :
    Tendsto (approximatingTime t) atTop (𝓝 t) := by
  change Tendsto (fun N => (rationalRight (t:ℝ) N : ℝ).toNNReal) atTop (𝓝 t)
  have h := continuous_real_toNNReal.continuousAt.tendsto.comp (rationalRight_tendsto (t:ℝ))
  simpa only [Function.comp_def, Real.toNNReal_coe] using h

private theorem eventually_strictMono_approximatingTime {m : ℕ} (t : Fin m → ℝ≥0)
    (ht : StrictMono t) : ∀ᶠ N in atTop, StrictMono (fun i => approximatingTime (t i) N) := by
  have h (i j : Fin m) : ∀ᶠ N in atTop, i < j → approximatingTime (t i) N < approximatingTime (t j) N := by
    by_cases hij : i < j
    · exact ((approximatingTime_tendsto (t i)).eventually_lt
        (approximatingTime_tendsto (t j)) (ht hij)).mono (fun _ hlt _ => hlt)
    · exact Eventually.of_forall fun _ hlt => (hij hlt).elim
  exact (eventually_all.2 fun i => eventually_all.2 (h i)).mono fun _ hN i j hij => hN i j hij

private def indexedDurations (s : ℝ≥0) : {m : ℕ} → (Fin m → ℝ≥0) → Fin m → ℝ≥0
  | 0, _ => Fin.elim0
  | m+1, t => Fin.cons (t 0 - s) (indexedDurations (t 0) (fun i : Fin m => t i.succ))

private theorem durations_ofFn (s : ℝ≥0) {m : ℕ} (t : Fin m → ℝ≥0) :
    durations s (List.ofFn t) = List.ofFn (indexedDurations s t) := by
  induction m generalizing s with
  | zero => simp [durations]
  | succ m ih =>
    rw [List.ofFn_succ (f := t), List.ofFn_succ (f := indexedDurations s t), durations,
      indexedDurations, Fin.cons_zero]
    simp only [Fin.cons_succ, ih]

private theorem continuous_nnreal_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x - g x) := by
  exact continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp hf).sub (NNReal.continuous_coe.comp hg))

private theorem continuous_indexedDurations {X : Type*} [TopologicalSpace X]
    (s : X → ℝ≥0) (hs : Continuous s) {m : ℕ} (t : X → Fin m → ℝ≥0)
    (ht : ∀ i, Continuous fun x => t x i) (i : Fin m) :
    Continuous (fun x => indexedDurations (s x) (t x) i) := by
  induction m generalizing s with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [indexedDurations, Fin.cons_zero]
      exact continuous_nnreal_sub (ht 0) hs
    · simp only [indexedDurations, Fin.cons_succ]
      exact ih (fun x => t x 0) (ht 0) (fun x k => t x k.succ) (fun k => ht k.succ) j

/-- Full time-ordered atoms vary continuously in all their physical times. -/
theorem continuous_historyPMF_times {α : Type*} (P : ℝ≥0 → α → PMF α)
    (hP : ∀ a b, Continuous (fun t => (P t a b).toReal)) (a : α) {m : ℕ} (z : Fin m → α) :
    Continuous (fun times : Fin m → ℝ≥0 =>
      (historyPMF P a (durations 0 (List.ofFn times)) (List.ofFn z)).toReal) := by
  simp only [durations_ofFn]
  apply (continuous_historyPMF P hP a z).comp
  apply continuous_pi
  intro i
  exact continuous_indexedDurations (fun _ => 0) continuous_const id (fun j => continuous_apply j) i

private theorem tendsto_measureReal_of_eventually_mem_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : ℕ → Set Ω) (t : Set Ω)
    (hs : ∀ n, MeasurableSet (s n)) (ht : MeasurableSet t)
    (ha : ∀ ω, ∀ᶠ n in atTop, ω ∈ s n ↔ ω ∈ t) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real t)) := by
  let f (n : ℕ) := (s n).indicator (1 : Ω → ℝ)
  let g := t.indicator (1 : Ω → ℝ)
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : Ω => (1:ℝ))
    (F := f) (f := g) (fun n => (measurable_const.indicator (hs n)).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · simpa only [f, g, integral_indicator, hs, ht, Pi.one_apply, setIntegral_one_eq_measureReal] using h
  · exact fun n => ae_of_all _ (fun ω => by by_cases he : ω ∈ s n <;> simp [f, he])
  · exact ae_of_all _ fun ω => by
      apply tendsto_const_nhds.congr'
      filter_upwards [ha ω] with n hn
      by_cases ht' : ω ∈ t
      · simp [f, g, ht', hn.2 ht']
      · have hs' : ω ∉ s n := fun h => ht' (hn.1 h)
        simp [f, g, ht', hs']

/-- Finite atoms at all physical times follow from the exact, nonnegative
rational-time atoms of a probability carried by genuine càdlàg paths. -/
theorem pathLaw_atom_of_rational_atoms {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ℝ≥0 → α → PMF α) (hP : ∀ a b, Continuous (fun t => (P t a b).toReal))
    (a : α) (μ : Measure (PathSpace.Space α)) [IsProbabilityMeasure μ]
    (hRat : ∀ {m : ℕ} (q : Fin m → ℚ) (t : Fin m → ℝ≥0),
      (∀ i, (q i : ℝ) = (t i : ℝ)) → StrictMono t → ∀ z : Fin m → α,
      μ {γ | ∀ i, PathSpace.eval (q i : ℝ) γ = z i} =
        historyPMF P a (durations 0 (List.ofFn t)) (List.ofFn z))
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : StrictMono t) (z : Fin m → α) :
    μ {γ | ∀ i, PathSpace.eval (t i : ℝ) γ = z i} =
      historyPMF P a (durations 0 (List.ofFn t)) (List.ofFn z) := by
  let tN (N : ℕ) (i : Fin m) := approximatingTime (t i) N
  let A (s : Fin m → ℝ≥0) : Set (PathSpace.Space α) := {γ | ∀ i, PathSpace.eval (s i : ℝ) γ = z i}
  have hm (s : Fin m → ℝ≥0) : MeasurableSet (A s) := by
    have he : A s = ⋂ i, {γ | PathSpace.eval (s i : ℝ) γ = z i} := by ext γ; simp [A]
    rw [he]
    exact MeasurableSet.iInter (fun i => (PathSpace.measurable_eval (s i : ℝ)) (measurableSet_singleton (z i)))
  have hlim : Tendsto (fun N => μ.real (A (tN N))) atTop (𝓝 (μ.real (A t))) := by
    apply tendsto_measureReal_of_eventually_mem_iff μ _ _ (fun N => hm _) (hm t)
    intro γ
    have hv (i : Fin m) : ∀ᶠ N in atTop,
        PathSpace.eval (tN N i : ℝ) γ = PathSpace.eval (t i : ℝ) γ := by
      have h := γ.property.isRightContinuous (t i : ℝ)
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
      have hs : Tendsto (fun N => (tN N i : ℝ)) atTop (𝓝[>] (t i : ℝ)) := by
        apply tendsto_nhdsWithin_iff.2
        simp only [tN, coe_approximatingTime]
        exact ⟨rationalRight_tendsto _, Eventually.of_forall (fun N => rationalRight_gt _ N)⟩
      exact hs.eventually h
    filter_upwards [eventually_all.2 hv] with N hN
    simp only [A, Set.mem_ofPred_eq, hN]
  have hprod : Tendsto (fun N => (historyPMF P a (durations 0 (List.ofFn (tN N)))
      (List.ofFn z)).toReal) atTop
      (𝓝 ((historyPMF P a (durations 0 (List.ofFn t)) (List.ofFn z)).toReal)) :=
    (continuous_historyPMF_times P hP a z).continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 (fun i => approximatingTime_tendsto (t i)))
  have hcongr : (fun N => (historyPMF P a (durations 0 (List.ofFn (tN N)))
      (List.ofFn z)).toReal) =ᶠ[atTop] (fun N => μ.real (A (tN N))) := by
    filter_upwards [eventually_strictMono_approximatingTime t ht] with N hN
    simpa only [A, tN, coe_approximatingTime, measureReal_def] using
      (congrArg ENNReal.toReal (hRat (fun i => rationalRight (t i : ℝ) N) (tN N)
        (fun i => (coe_approximatingTime (t i) N).symm) hN z)).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (PMF.apply_ne_top _ _)).mp
    (tendsto_nhds_unique hlim (hprod.congr' hcongr))

end KM.Graphical.BlockRawHistory
