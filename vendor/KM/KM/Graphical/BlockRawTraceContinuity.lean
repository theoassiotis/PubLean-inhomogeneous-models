module

public import KM.Graphical.BlockRawActualLower
public import KM.Graphical.BlockRawRealTimes
public import KM.Graphical.BlockRawTraceRegularity

/-! Right continuity in probability of the actual raw rational trace.
Quiet diagonal probabilities and the exact two-time atoms rule out
isolated rational spikes in the path reconstruction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace KM.Graphical.BlockRawRational

open BlockRawFiniteLaw BlockRawHistory
variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]

/-- One exact observation mass, including times clamped to zero. -/
theorem law_single_time (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x) (a x : α) (q : ℚ) :
    law P a {f | f q = x} = P (time q) a x := by
  have h := law_atom_ofFn P hCK a (fun _ : Fin 1 => q)
    (show StrictMono (fun _ : Fin 1 => time q) by intro i j hij; omega)
    (fun _ => x)
  simpa [Fin.forall_fin_one, List.ofFn_succ, durations, PMF.pure_apply] using h

/-- Two exact ordered observation masses. -/
theorem law_two_time (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x) (a x y : α)
    (s t : ℚ) (hst : time s < time t) :
    law P a {f | f s = x ∧ f t = y} = P (time s) a x * P (time t - time s) x y := by
  let q : Fin 2 → ℚ := Fin.cons s (fun _ => t)
  let z : Fin 2 → α := Fin.cons x (fun _ => y)
  have hq : StrictMono (time ∘ q) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have h := law_atom_ofFn P hCK a q hq z
  simpa [q, z, Fin.forall_fin_succ', Fin.forall_fin_one, List.ofFn_succ,
    durations, PMF.pure_apply] using h

/-- Before and at time zero the entire rational trace equals its start. -/
theorem ae_law_preZero (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x) (a : α) :
    ∀ᵐ f ∂law P a, ∀ q : ℚ, q ≤ 0 → f q = a := by
  apply ae_all_iff.2
  intro q
  by_cases hq : q ≤ 0
  · have ht : time q = 0 := Subtype.ext (max_eq_right (by exact_mod_cast hq))
    have h := law_single_time P hCK a a q
    rw [ht, h0, PMF.pure_apply, ite_eq_left rfl] at h
    have hm : MeasurableSet {f : ℚ → α | f q = a} := by
      change MeasurableSet ((fun f : ℚ → α => f q) ⁻¹' {a})
      exact (measurable_pi_apply q) (measurableSet_singleton a)
    have hq' : ∀ᵐ f ∂law P a, f q = a := by
      apply ae_iff.mpr
      change law P a ({f : ℚ → α | f q = a}ᶜ) = 0
      rw [measure_compl hm (measure_ne_top _ _), h, measure_univ, tsub_self]
    exact hq'.mono fun _ hf _ => hf
  · exact ae_of_all _ (fun _ h => (hq h).elim)

/-- Right-time disagreement probabilities vanish on the actual rational trace. -/
theorem law_right_disagreement_tendsto (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x)
    (hP : ∀ x y, Continuous (fun s => (P s x y).toReal)) (a : α) (q : ℚ) :
    Tendsto (fun N => law P a {f | f (rationalRight (q:ℝ) N) ≠ f q}) atTop (𝓝 0) := by
  by_cases hq : 0 ≤ q
  · let u := rationalRight (q:ℝ)
    let s := time q
    let δ (N : ℕ) := time (u N) - s
    have hs : (s : ℝ) = (q:ℝ) := max_eq_left (by exact_mod_cast hq)
    have hsu (N : ℕ) : s < time (u N) := by
      change (s : ℝ) < max (u N : ℝ) 0
      rw [hs]
      exact (rationalRight_gt (q:ℝ) N).trans_le (le_max_left _ _)
    have htime : Tendsto (fun N => time (u N)) atTop (𝓝 s) := by
      have H := continuous_real_toNNReal.continuousAt.tendsto.comp (rationalRight_tendsto (q:ℝ))
      exact H
    have hδ : Tendsto δ atTop (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 => t - s) :=
        continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const)
      simpa only [δ, Function.comp_def, tsub_self] using hc.continuousAt.tendsto.comp htime
    apply measure_disagreement_tendsto (law P a) (P s a) (fun N => P (δ N))
      (fun f => f q) (fun N f => f (u N)) (measurable_pi_apply q) (fun _ => measurable_pi_apply _)
    · exact fun N x => law_two_time P hCK a x x q (u N) (hsu N)
    · intro x
      simpa [Function.comp_def, h0, PMF.pure_apply] using
        ((hP x x).continuousAt.tendsto.comp hδ)
  · have hlt : (q : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hq
    apply tendsto_const_nhds.congr'
    filter_upwards [(rationalRight_tendsto (q:ℝ)).eventually_lt_const hlt] with N hN
    symm
    apply ae_iff.mp
    filter_upwards [ae_law_preZero P hCK h0 a] with f hf
    rw [hf q (le_of_not_ge hq), hf _ (by exact_mod_cast hN.le)]

/-- A finite-oscillation raw trace is almost surely a regular trace. -/
theorem ae_law_regularTrace [Encodable α] (P : ℝ≥0 → α → PMF α)
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x)
    (hP : ∀ x y, Continuous (fun s => (P s x y).toReal)) (a : α)
    (hfin : ∀ᵐ f ∂law P a,
      DiscreteCadlagOscillation.FiniteOscillation (BlockRawTrace.encodeTrace f)) :
    ∀ᵐ f ∂law P a, DiscreteCadlagOscillation.RegularTrace (BlockRawTrace.encodeTrace f) :=
  BlockRawTrace.ae_regularTrace_of_finiteOscillation (law P a) hfin
    (fun q => rationalRight (q:ℝ)) (fun q N => by exact_mod_cast rationalRight_gt (q:ℝ) N)
    (fun q => rationalRight_tendsto (q:ℝ)) (law_right_disagreement_tendsto P hCK h0 hP a)

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] in
/-- Cemetery observations in the actual rational law are absorbing on a
single probability-one event for all ordered rational pairs. -/
theorem ae_law_absorbing {β : Type*} [Countable β] [MeasurableSpace (Option β)]
    [MeasurableSingletonClass (Option β)] (P : ℝ≥0 → Option β → PMF (Option β))
    (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (h0 : ∀ x, P 0 x = PMF.pure x) (hAbs : ∀ t, P t none = PMF.pure none)
    (a : Option β) :
    ∀ᵐ f ∂law P a, ∀ s t : ℚ, s ≤ t → f s = none → f t = none := by
  apply ae_all_iff.2
  intro s
  apply ae_all_iff.2
  intro t
  rcases lt_trichotomy s t with hst | rfl | hts
  · by_cases ht : t ≤ 0
    · filter_upwards [ae_law_preZero P hCK h0 a] with f hf _ hnone
      rw [hf t ht, ← hf s (hst.le.trans ht)]
      exact hnone
    · have ht' : (0:ℝ) < t := by exact_mod_cast lt_of_not_ge ht
      have hh : time s < time t := by
        change max (s:ℝ) 0 < max (t:ℝ) 0
        calc
          _ < (t:ℝ) := max_lt (by exact_mod_cast hst) ht'
          _ ≤ _ := le_max_left _ _
      have hnull (b : β) : law P a {f | f s = none ∧ f t = some b} = 0 := by
        rw [law_two_time P hCK a none (some b) s t hh, hAbs]
        simp [PMF.pure_apply]
      apply (ae_iff.mpr ?_).mono (fun _ h _ => h)
      have he : {f : ℚ → Option β | ¬ (f s = none → f t = none)} =
          ⋃ b : β, {f | f s = none ∧ f t = some b} := by
        ext f
        cases h : f t <;> simp [h]
      rw [he]
      exact measure_iUnion_null hnull
  · exact ae_of_all _ (fun _ _ h => h)
  · exact ae_of_all _ (fun _ h => (hts.not_ge h).elim)

end KM.Graphical.BlockRawRational
