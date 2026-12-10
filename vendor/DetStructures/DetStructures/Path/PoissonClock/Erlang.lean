module

public import DetStructures.Path.PoissonClock.Definitions
public import DetStructures.Path.PoissonClock.Erlang.Integral
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace DetStructures.Path.Clock

theorem head_tail_indep {c : ℝ} (hc : 0 < c) :
    IndepFun (fun ω : Space => ω 0) (fun ω : Space => fun k : ℕ => ω (k + 1))
      (Measure.infinitePi (fun _ : ℕ => expMeasure c)) := by
  let : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hi : iIndepFun (fun k : ℕ => fun ω : Space => ω k)
      (Measure.infinitePi (fun _ : ℕ => expMeasure c)) :=
    iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)
  have hd : Disjoint ({0} : Set ℕ) (Ioi 0) := by simp
  have hh := hi.indepFun_set {0} (Ioi 0) hd (by fun_prop)
  exact hh.comp (φ := fun f : ({0} : Set ℕ) → ℝ => f ⟨0, by simp⟩)
    (ψ := fun (f : Ioi (0 : ℕ) → ℝ) (k : ℕ) => f ⟨k + 1, by exact Nat.zero_lt_succ k⟩) (by fun_prop) (by fun_prop)

theorem head_tail_map {c : ℝ} (hc : 0 < c) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c)).map
      (fun ω : Space => (ω 0, fun k : ℕ => ω (k + 1))) =
        (expMeasure c).prod (Measure.infinitePi (fun _ : ℕ => expMeasure c)) := by
  let : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  rw [(head_tail_indep hc).map_prod_eq_prod_map_map
      ((measurable_pi_apply 0).aemeasurable)
      ((by fun_prop : Measurable (fun ω : Space => fun k : ℕ => ω (k + 1))).aemeasurable),
    Measure.infinitePi_map_eval,
    Measure.map_infinitePi_infinitePi_of_inj
      (f := fun k : ℕ => k + 1) (fun _ _ h => Nat.add_right_cancel h)]

theorem epoch_head_tail (ω : Space) (n : ℕ) :
    epoch ω (n + 1) = ω 0 + epoch (fun k => ω (k + 1)) n := by
  simpa [epoch, add_comm] using Finset.sum_range_succ' ω n

/-- Exact renewal equation for the finite epoch interval. -/
theorem epoch_window_renewal {c : ℝ} (hc : 0 < c) (n : ℕ) (t u : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω (n + 1) ≤ t ∧ u < epoch ω (n + 2)} =
    ∫⁻ x, (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω n ≤ t - x ∧ u - x < epoch ω (n + 1)} ∂expMeasure c := by
  let : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  let A : Set (ℝ × Space) := {p | epoch p.2 n ≤ t - p.1 ∧ u - p.1 < epoch p.2 (n + 1)}
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_le ((measurable_epoch n).comp measurable_snd)
        (measurable_const.sub measurable_fst)
    · exact measurableSet_lt (measurable_const.sub measurable_fst)
        ((measurable_epoch (n + 1)).comp measurable_snd)
  have hpre : (fun ω : Space => (ω 0, fun k : ℕ => ω (k + 1))) ⁻¹' A =
      {ω : Space | epoch ω (n + 1) ≤ t ∧ u < epoch ω (n + 2)} := by
    ext ω
    simp only [mem_preimage, A, mem_ofPred_eq, epoch_head_tail ω n,
      show n + 2 = (n + 1) + 1 by omega, epoch_head_tail ω (n + 1)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [← hpre, ← Measure.map_apply (by fun_prop) hA, head_tail_map hc,
    Measure.prod_apply hA]
  rfl

/-- Renewal equation with the same threshold at both endpoints. -/
theorem epoch_interval_renewal {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω (n + 1) ≤ t ∧ t < epoch ω (n + 2)} =
    ∫⁻ x, (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω n ≤ t - x ∧ t - x < epoch ω (n + 1)} ∂expMeasure c :=
  epoch_window_renewal hc n t t

theorem expMeasure_Ioi {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure c (Ioi t) = ENNReal.ofReal (Real.exp (-c * t)) := by
  let := isProbabilityMeasure_expMeasure hc
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf, cdf_expMeasure_eq hc, ite_eq_left ht]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1
    simp only [neg_mul]
    ring
  · exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))

/-- The exact mass of each finite renewal interval under iid exponential holding times. -/
theorem epoch_interval_eq_erlangMass {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω n ≤ t ∧ t < epoch ω (n + 1)} = erlangMass c n t := by
  let := isProbabilityMeasure_expMeasure hc
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · have hpre : {ω : Space | epoch ω 0 ≤ t ∧ t < epoch ω (0 + 1)} =
          (fun ω : Space => ω 0) ⁻¹' Ioi t := by
        ext ω
        simp [ht]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
        Measure.infinitePi_map_eval, expMeasure_Ioi hc ht]
      simp [erlangMass, ht]
    · simp [erlangMass, ht]
  | succ n ih =>
    rw [epoch_interval_renewal hc n t]
    simp_rw [ih]
    exact lintegral_erlangMass hc n t

/-- Poisson marginal derived from the actual exponential product measure. -/
theorem measure_epoch_interval {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω n ≤ t ∧ t < epoch ω (n + 1)} =
        ENNReal.ofReal (Real.exp (-c * t) * (c * t) ^ n / n.factorial) := by
  rw [epoch_interval_eq_erlangMass hc, erlangMass, ite_eq_left ht]

/-- The residual holding time after a deterministic time is exponential on every count event. -/
theorem epoch_interval_residual_eq {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      {ω : Space | epoch ω n ≤ t ∧ t + r < epoch ω (n + 1)} =
        ENNReal.ofReal (Real.exp (-c * r)) * erlangMass c n t := by
  let := isProbabilityMeasure_expMeasure hc
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · have hpre : {ω : Space | epoch ω 0 ≤ t ∧ t + r < epoch ω (0 + 1)} =
          (fun ω : Space => ω 0) ⁻¹' Ioi (t + r) := by
        ext ω
        simp [ht]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
        Measure.infinitePi_map_eval, expMeasure_Ioi hc (add_nonneg ht hr)]
      simp only [erlangMass, ite_eq_left ht, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · simp [erlangMass, ht]
  | succ n ih =>
    rw [epoch_window_renewal hc n t (t + r)]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-c * r)) * erlangMass c n (t - x)
          ∂expMeasure c := by
        apply lintegral_congr
        intro x
        rw [show t + r - x = (t - x) + r by ring, ih]
      _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_erlangMass hc]

/-- Exponential memorylessness as an equality of translated restricted measures. -/
theorem expMeasure_restrict_Ioi_map_sub {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure c).restrict (Ioi t)).map (fun x => x - t) =
      ENNReal.ofReal (Real.exp (-c * t)) • expMeasure c := by
  let := isProbabilityMeasure_expMeasure hc
  let μ := ((expMeasure c).restrict (Ioi t)).map (fun x => x - t)
  let ν := ENNReal.ofReal (Real.exp (-c * t)) • expMeasure c
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hμuniv : μ univ = ENNReal.ofReal (Real.exp (-c * t)) := by
    dsimp [μ]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact expMeasure_Ioi hc ht
  have htail (a : ℝ) : μ (Ioi a) = ν (Ioi a) := by
    dsimp [μ, ν]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
    by_cases ha : 0 ≤ a
    · have hset : (fun x : ℝ => x - t) ⁻¹' Ioi a ∩ Ioi t = Ioi (t + a) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        constructor <;> intro hx
        · linarith [hx.1]
        · exact ⟨by linarith, by linarith⟩
      rw [hset, expMeasure_Ioi hc (add_nonneg ht ha), expMeasure_Ioi hc ha,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · have hset : (fun x : ℝ => x - t) ⁻¹' Ioi a ∩ Ioi t = Ioi t := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        constructor <;> intro hx
        · exact hx.2
        · exact ⟨by linarith, hx⟩
      have hneg : expMeasure c (Ioi a) = 1 := by
        rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
          measure_univ, ← ofReal_cdf, cdf_expMeasure_eq hc, ite_eq_right ha]
        simp
      rw [hset, expMeasure_Ioi hc ht, hneg, mul_one]
  apply Measure.ext_of_Iic
  intro a
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (measure_ne_top ν _), htail, hμuniv]
  simp [ν]

end DetStructures.Path.Clock
