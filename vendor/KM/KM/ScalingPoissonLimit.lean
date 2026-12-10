module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import KM.ScalingPoissonBasic

                                                                   
                                                                              
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators Topology NNReal
namespace KM.ScalingPoisson

/-- The pushforward of the Poisson law by centering, variance scaling, and
a further deterministic shift `a`. -/
def standardized (r : ℝ≥0) (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure r).map (fun i : ℕ => ((i : ℝ) - (r : ℝ)) / Real.sqrt r - a),
    inferInstance⟩

private def charArg (r : ℝ≥0) (t : ℝ) : ℂ :=
  (((Real.sqrt (r : ℝ))⁻¹ * t : ℝ) : ℂ) * Complex.I

private theorem charFun_standardized (r : ℝ≥0) (a t : ℝ) :
    charFun (standardized r a : Measure ℝ) t =
      Complex.exp ((r : ℂ) * (Complex.exp (charArg r t) - 1 - charArg r t) -
        ((a*t : ℝ) : ℂ) * Complex.I) := by
  let c := (Real.sqrt (r : ℝ))⁻¹
  let b := -(c * (r : ℝ)) - a
  have h : (fun i : ℕ => ((i : ℝ) - (r : ℝ)) / Real.sqrt r - a) =
      (fun x : ℝ => x + b) ∘ (fun i : ℕ => c * (i : ℝ)) := by
    funext i
    simp only [Function.comp_apply, div_eq_mul_inv, c, b]
    ring
  change charFun ((poissonMeasure r).map (fun i : ℕ => ((i : ℝ) - (r : ℝ)) /
    Real.sqrt r - a)) t = _
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_map_mul_comp (by fun_prop), charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, charArg, c, b, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_sub]
  ring

private theorem charArg_sq_mul (r : ℝ≥0) (hr : 0 < (r : ℝ)) (t : ℝ) :
    charArg r t ^ 2 * (r : ℂ) = -(t : ℂ)^2 := by
  simp only [charArg, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [mul_pow, mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt r.coe_nonneg, Complex.I_sq]
  have h : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

private theorem tendsto_char_exponent (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => (r n : ℂ) * (Complex.exp (charArg (r n) t) - 1 - charArg (r n) t))
      atTop (𝓝 (-(t : ℂ)^2 / 2)) := by
  have hinv : Tendsto (fun n => (Real.sqrt (r n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)
  have hz : Tendsto (fun n => charArg (r n) t) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hinv.mul_const t)).mul_const
      Complex.I
    simpa [charArg] using hc
  let g (z : ℂ) : ℂ := Complex.exp z - (1 + z + z ^ 2 / 2)
  have ho : (fun n => g (charArg (r n) t)) =o[atTop] (fun n => charArg (r n) t ^ 2) := by
    have ho' := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz
    have he (z : ℂ) : (∑ i ∈ Finset.range (2+1), z^i / (i.factorial : ℂ)) = 1+z+z^2/2 := by
      norm_num [Finset.sum_range_succ]
    change (fun n => Complex.exp (charArg (r n) t) - ∑ i ∈ Finset.range (2+1),
      charArg (r n) t ^ i / (i.factorial : ℂ)) =o[atTop] (fun n => charArg (r n) t ^ 2) at ho'
    simpa only [he, g] using ho'
  have hq : Tendsto (fun n => charArg (r n) t ^ 2 * (r n : ℂ)) atTop (𝓝 (-(t : ℂ)^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop.1 hr 1)] with n hn
    exact (charArg_sq_mul (r n) (by linarith) t).symm
  have hrem := (ho.mul_isBigO (isBigO_refl (fun n => (r n : ℂ)) atTop)).tendsto_zero_of_tendsto hq
  have hlimit := hrem.add (hq.div_const 2)
  rw [zero_add] at hlimit
  apply hlimit.congr'
  exact Eventually.of_forall fun n => by dsimp [g]; ring

/-- Poisson laws with rates diverging to infinity converge to the standard
normal after centering and variance scaling. The additional shift may vary
with the rate as long as it tends to zero. -/
theorem tendsto_standardized (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => standardized (r n) (a n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  intro t
  simp only [charFun_standardized]
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  simp only [charFun_gaussianReal, Complex.ofReal_zero]
  have hz : Tendsto (fun n => ((a n*t : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (ha.mul_const t)).mul_const
      Complex.I
  have h := (tendsto_char_exponent r hr t).sub hz
  exact Complex.continuous_exp.continuousAt.tendsto.comp (by simpa [neg_div] using h)

private theorem tendsto_standardized_mass_Ici (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun n => (standardized (r n) (a n) : Measure ℝ).real (Ici b)) atTop
      (𝓝 ((gaussianReal 0 1).real (Ici b))) := by
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hnull : (G : Measure ℝ) (frontier (Ici b)) = 0 := by
    change gaussianReal 0 1 (frontier (Ici b)) = 0
    simp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_standardized r hr a ha) hnull
  exact (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) _)).comp h

private theorem gaussian_mass_Ici (b : ℝ) :
    (gaussianReal 0 1).real (Ici b) = 1 - cdf (gaussianReal 0 1) b := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  exact (measureReal_congr Ioi_ae_eq_Ici).symm

private theorem gaussian_mass_Ici_zero : (gaussianReal 0 1).real (Ici 0) = 1/2 := by
  have hreflect : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsym := congrArg (fun (μ : Measure ℝ) => μ (Ici (0 : ℝ))) hreflect
  change ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Ici 0) = gaussianReal 0 1 (Ici 0) at hsym
  have hset : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 := by ext x; simp
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, hset] at hsym
  have hs := congrArg ENNReal.toReal hsym
  change (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) at hs
  have h := gaussian_mass_Ici 0
  rw [cdf_eq_real, hs] at h
  linarith

private theorem tail_eq_standardized_Ici (r : ℝ≥0) (hr : 0 < (r : ℝ)) (k : ℕ) (a : ℝ) :
    tail (r : ℝ) k = (standardized r a : Measure ℝ).real
      (Ici (((k : ℝ) - (r : ℝ)) / Real.sqrt r - a)) := by
  rw [tail_eq_measureReal]
  change (poissonMeasure r).real (Ici k) = ((poissonMeasure r).map (fun i : ℕ =>
    ((i : ℝ) - (r : ℝ)) / Real.sqrt r - a)).real (Ici _)
  have hset : (fun i : ℕ => ((i : ℝ) - (r : ℝ)) / Real.sqrt r - a) ⁻¹'
      Ici (((k : ℝ) - (r : ℝ)) / Real.sqrt r - a) = Ici k := by
    ext i
    simp only [mem_Ici, mem_preimage, sub_le_sub_iff_right,
      div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hr), Nat.cast_le]
  rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici, hset]

private theorem tendsto_tail_normalized_zero (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (k : ℕ → ℕ)
    (h : Tendsto (fun n => ((k n : ℝ) - (r n : ℝ)) / Real.sqrt (r n)) atTop (𝓝 0)) :
    Tendsto (fun n => tail (r n : ℝ) (k n)) atTop (𝓝 (1/2)) := by
  have hlim := tendsto_standardized_mass_Ici r hr _ h 0
  rw [gaussian_mass_Ici_zero] at hlim
  apply hlim.congr'
  filter_upwards [(tendsto_atTop.1 hr 1)] with n hn
  rw [tail_eq_standardized_Ici (r n) (by linarith) (k n) _, sub_self]

private theorem tendsto_tail_normalized_atTop (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (k : ℕ → ℕ)
    (h : Tendsto (fun n => ((k n : ℝ) - (r n : ℝ)) / Real.sqrt (r n)) atTop atTop) :
    Tendsto (fun n => tail (r n : ℝ) (k n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (tail_nonneg (r n).coe_nonneg _)
  · intro b hb
    have hG : Tendsto (fun c => (gaussianReal 0 1).real (Ici c)) atTop (𝓝 0) := by
      simpa only [gaussian_mass_Ici, sub_self] using
        ((tendsto_cdf_atTop (gaussianReal 0 1)).const_sub (1 : ℝ))
    obtain ⟨c, hc⟩ := ((tendsto_order.1 hG).2 b hb).exists
    have hf := tendsto_standardized_mass_Ici r hr (fun _ => 0) tendsto_const_nhds c
    filter_upwards [(tendsto_atTop.1 hr 1), (tendsto_atTop.1 h c), (tendsto_order.1 hf).2 b hc]
      with n hn hnc hnf
    refine lt_of_le_of_lt ?_ hnf
    rw [tail_eq_standardized_Ici (r n) (by linarith) (k n) 0, sub_zero]
    exact measureReal_mono (Ici_subset_Ici.2 hnc)

private theorem tendsto_tail_normalized_atBot (r : ℕ → ℝ≥0)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (k : ℕ → ℕ)
    (h : Tendsto (fun n => ((k n : ℝ) - (r n : ℝ)) / Real.sqrt (r n)) atTop atBot) :
    Tendsto (fun n => tail (r n : ℝ) (k n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hG : Tendsto (fun c => (gaussianReal 0 1).real (Ici c)) atBot (𝓝 1) := by
      simpa only [gaussian_mass_Ici, sub_zero] using
        ((tendsto_cdf_atBot (gaussianReal 0 1)).const_sub (1 : ℝ))
    obtain ⟨c, hc⟩ := ((tendsto_order.1 hG).1 b hb).exists
    have hf := tendsto_standardized_mass_Ici r hr (fun _ => 0) tendsto_const_nhds c
    filter_upwards [(tendsto_atTop.1 hr 1), (tendsto_atBot.1 h c), (tendsto_order.1 hf).1 b hc]
      with n hn hnc hnf
    refine lt_of_lt_of_le hnf ?_
    rw [tail_eq_standardized_Ici (r n) (by linarith) (k n) 0, sub_zero]
    exact measureReal_mono (Ici_subset_Ici.2 hnc)
  · intro b hb
    exact Eventually.of_forall fun n => (tail_le_one (r n).coe_nonneg _).trans_lt hb

/-- With rate `n*a` and an integer cutoff within bounded distance of
`n*η`, the Poisson upper tail tends to zero below the critical rate, one
half at equality, and one above it. -/
theorem tendsto_tail_of_cutoff {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (k : ℕ → ℕ)
    (hcut : ∃ C : ℝ, ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ)*η| ≤ C) :
    Tendsto (fun n : ℕ => tail ((n : ℝ)*a) (k n)) atTop
      (𝓝 (if a < η then 0 else if a = η then 1/2 else 1)) := by
  obtain ⟨C, hC⟩ := hcut
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases ha.eq_or_lt with ha0 | ha
  · subst a
    simp only [hη, ite_true, mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hC, (tendsto_atTop.1 (hnat.atTop_mul_const hη) (C+1))] with n hn hn'
    have hk : k n ≠ 0 := by
      intro h
      have h' := (abs_le.mp hn).1
      simp only [h, Nat.cast_zero] at h'
      linarith
    simp [hk]
  · let r (n : ℕ) : ℝ≥0 := ⟨(n : ℝ)*a, by positivity⟩
    have hr : Tendsto (fun n => (r n : ℝ)) atTop atTop := hnat.atTop_mul_const ha
    have hs : Tendsto (fun n => Real.sqrt (r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hr
    let err (n : ℕ) := ((k n : ℝ) - (n : ℝ)*η) / Real.sqrt (r n)
    let cutoff (n : ℕ) := ((k n : ℝ) - (r n : ℝ)) / Real.sqrt (r n)
    have herr : Tendsto err atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
        (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hs).const_mul C)
      filter_upwards [hC] with n hn
      change |((k n : ℝ) - (n : ℝ)*η) / Real.sqrt (r n)| ≤ C * (Real.sqrt (r n))⁻¹
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hdecompose : cutoff =ᶠ[atTop] (fun n => err n + Real.sqrt (r n)*((η-a)/a)) := by
      filter_upwards [(tendsto_atTop.1 hr 1)] with n hn
      have hpos : 0 < (r n : ℝ) := by linarith
      have hne : Real.sqrt (r n) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsquare := Real.sq_sqrt (r n).coe_nonneg
      have he : (n : ℝ)*a / Real.sqrt (r n) = Real.sqrt (r n) := by
        change (r n : ℝ) / Real.sqrt (r n) = _
        rw [div_eq_iff hne, ← pow_two]
        exact hsquare.symm
      calc
        cutoff n = err n + ((n : ℝ)*(η-a))/Real.sqrt (r n) := by
          change ((k n : ℝ) - (n : ℝ)*a) / Real.sqrt (r n) =
            ((k n : ℝ) - (n : ℝ)*η) / Real.sqrt (r n) + ((n : ℝ)*(η-a))/Real.sqrt (r n)
          ring
        _ = err n + ((n : ℝ)*a / Real.sqrt (r n))*((η-a)/a) := by
          field_simp
        _ = _ := by rw [he]
    rcases lt_trichotomy a η with hlt | heq | hgt
    · rw [ite_eq_left hlt]
      apply tendsto_tail_normalized_atTop r hr k
      change Tendsto cutoff atTop atTop
      apply Tendsto.congr' hdecompose.symm
      have hh := hs.atTop_mul_const (div_pos (sub_pos.mpr hlt) ha)
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_atTop.1 hh (b+1)), (tendsto_order.1 herr).1 (-1) (by norm_num)]
        with n hn he
      linarith
    · rw [ite_eq_right heq.not_lt, ite_eq_left heq]
      apply tendsto_tail_normalized_zero r hr k
      change Tendsto cutoff atTop (𝓝 0)
      apply Tendsto.congr' hdecompose.symm
      simpa [heq] using herr
    · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
      apply tendsto_tail_normalized_atBot r hr k
      change Tendsto cutoff atTop atBot
      apply Tendsto.congr' hdecompose.symm
      have hh := hs.atTop_mul_const_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hgt) ha)
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [(tendsto_atBot.1 hh (b-1)), (tendsto_order.1 herr).2 1 (by norm_num)]
        with n hn he
      linarith

/-- The exact shifted cutoff occurring in the heat Taylor remainder. -/
theorem tendsto_tail_natFloor {τ η x : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hx : 0 ≤ x)
    (m j : ℕ) : Tendsto (fun n : ℕ => tail ((n : ℝ)*τ*x) (⌊(n : ℝ)*η⌋₊+m-j)) atTop
      (𝓝 (if x < η/τ then 0 else if x = η/τ then 1/2 else 1)) := by
  have hcut : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(((⌊(n : ℝ)*η⌋₊+m-j : ℕ) : ℝ)) - (n : ℝ)*η| ≤ C := by
    refine ⟨(m : ℝ)+j+1, Eventually.of_forall fun n => ?_⟩
    let f := ⌊(n : ℝ)*η⌋₊
    let q := f + m - j
    have hlow : f ≤ q + j := by dsimp [q]; omega
    have hupp : q ≤ f + m := Nat.sub_le _ _
    have hlow' : (f : ℝ) ≤ (q : ℝ)+j := by exact_mod_cast hlow
    have hupp' : (q : ℝ) ≤ (f : ℝ)+m := by exact_mod_cast hupp
    have hf : (f : ℝ) ≤ (n : ℝ)*η := Nat.floor_le (by positivity)
    have hf' : (n : ℝ)*η < (f : ℝ)+1 := Nat.lt_floor_add_one _
    change |(q : ℝ) - (n : ℝ)*η| ≤ _
    exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],
      by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hlt : τ*x < η ↔ x < η/τ := by rw [lt_div_iff₀ hτ, mul_comm τ x]
  have heq : τ*x = η ↔ x = η/τ := by rw [eq_div_iff hτ.ne', mul_comm τ x]
  simpa only [← mul_assoc, hlt, heq] using
    (tendsto_tail_of_cutoff (mul_nonneg hτ.le hx) hη (fun n => ⌊(n : ℝ)*η⌋₊+m-j) hcut)

end KM.ScalingPoisson
