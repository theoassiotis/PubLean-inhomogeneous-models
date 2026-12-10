module

public import DetStructures.Path.PoissonClock.Erlang

@[expose] public section
noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace DetStructures.Path.Clock

/-- Remove a deterministic amount from the first holding time. -/
def shiftHead (t : ℝ) (ω : Space) (k : ℕ) : ℝ :=
  Nat.casesOn k (ω 0 - t) (fun j => ω (j + 1))

@[simp] theorem shiftHead_zero (t : ℝ) (ω : Space) : shiftHead t ω 0 = ω 0 - t := rfl
@[simp] theorem shiftHead_succ (t : ℝ) (ω : Space) (k : ℕ) :
    shiftHead t ω (k + 1) = ω (k + 1) := rfl

@[fun_prop] theorem measurable_shiftHead (t : ℝ) : Measurable (shiftHead t) := by
  apply measurable_pi_iff.2
  intro k
  cases k <;> simp only [shiftHead_zero, shiftHead_succ] <;> fun_prop

/-- Splitting a sequence into its first coordinate and its tail. -/
def headTailEquiv : Space ≃ᵐ ℝ × Space where
  toFun ω := (ω 0, fun k => ω (k + 1))
  invFun p k := Nat.casesOn k p.1 p.2
  left_inv ω := by ext k; cases k <;> rfl
  right_inv p := by cases p; rfl
  measurable_toFun := by
    change Measurable (fun ω : Space => (ω 0, fun k : ℕ => ω (k + 1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun (p : ℝ × Space) (k : ℕ) => (Nat.casesOn k p.1 p.2 : ℝ))
    apply measurable_pi_iff.2
    intro k
    cases k
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private theorem shiftHead_factor (t : ℝ) :
    shiftHead t = headTailEquiv.symm ∘ Prod.map (fun x => x - t) id ∘ headTailEquiv := by
  funext ω k
  cases k <;> rfl

/-- Exponential memorylessness for the whole coordinate clock. -/
theorem map_shiftHead_restrict {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.infinitePi (fun _ : ℕ => expMeasure c)).restrict {ω : Space | t < ω 0}).map
      (shiftHead t) = ENNReal.ofReal (Real.exp (-c * t)) •
        Measure.infinitePi (fun _ : ℕ => expMeasure c) := by
  let := isProbabilityMeasure_expMeasure hc
  let μ := Measure.infinitePi (fun _ : ℕ => expMeasure c)
  have hmap : μ.map headTailEquiv = (expMeasure c).prod μ := head_tail_map hc
  have hr : (μ.restrict {ω : Space | t < ω 0}).map headTailEquiv =
      ((expMeasure c).restrict (Ioi t)).prod μ := by
    have hpre : headTailEquiv ⁻¹' (Ioi t ×ˢ (univ : Set Space)) =
        {ω : Space | t < ω 0} := by
      ext ω
      simp [headTailEquiv]
    rw [Measure.restrict_prod_eq_prod_univ, ← hmap,
      Measure.restrict_map headTailEquiv.measurable (measurableSet_Ioi.prod MeasurableSet.univ), hpre]
  change (μ.restrict {ω : Space | t < ω 0}).map (shiftHead t) = _ • μ
  calc
    _ = (((μ.restrict {ω : Space | t < ω 0}).map headTailEquiv).map
        (Prod.map (fun x : ℝ => x - t) id)).map headTailEquiv.symm := by
      rw [Measure.map_map headTailEquiv.symm.measurable (by fun_prop),
        Measure.map_map (by fun_prop) headTailEquiv.measurable, shiftHead_factor]
      rfl
    _ = ((((expMeasure c).restrict (Ioi t)).map (fun x => x - t)).prod μ).map
        headTailEquiv.symm := by
      rw [hr, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    _ = (ENNReal.ofReal (Real.exp (-c * t)) • ((expMeasure c).prod μ)).map
        headTailEquiv.symm := by
      rw [expMeasure_restrict_Ioi_map_sub hc ht, Measure.prod_smul_left]
    _ = ENNReal.ofReal (Real.exp (-c * t)) • μ := by
      rw [Measure.map_smul _ headTailEquiv.symm.measurable.aemeasurable, ← hmap, Measure.map_map headTailEquiv.symm.measurable
        headTailEquiv.measurable]
      simp

/-- An arbitrary measurable event of the residual clock has its original probability. -/
theorem measure_shiftHead_preimage {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    {A : Set Space} (hA : MeasurableSet A) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure c))
      ({ω : Space | t < ω 0} ∩ (shiftHead t) ⁻¹' A) =
      ENNReal.ofReal (Real.exp (-c * t)) *
        (Measure.infinitePi (fun _ : ℕ => expMeasure c)) A := by
  have h := congrArg (fun μ : Measure Space => μ A) (map_shiftHead_restrict hc ht)
  rw [Measure.map_apply (measurable_shiftHead t) hA,
    Measure.restrict_apply (hA.preimage (measurable_shiftHead t)), Measure.smul_apply] at h
  simpa only [inter_comm, smul_eq_mul] using h

end DetStructures.Path.Clock
