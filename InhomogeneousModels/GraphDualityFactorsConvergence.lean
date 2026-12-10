module

public import InhomogeneousModels.GraphDualityFactors

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
noncomputable section
namespace InhomogeneousModels
namespace GraphParameters

/-- An absolutely summable bound on factor deviations gives compact uniform
convergence, by taking the infinite product in the Banach algebra C(K,ℂ). -/
theorem uniform_product_of_summable_bound {K : Set ℂ} (hK : IsCompact K)
    (F : ℕ → ℂ → ℂ) (H : ℂ → ℂ) (hF : ∀ i, ContinuousOn (F i) K)
    (hH : ContinuousOn H K) (b : ℕ → ℝ) (hb : Summable b)
    (hb₀ : ∀ i, 0 ≤ b i) (hbound : ∀ i z, z ∈ K → ‖F i z - 1‖ ≤ b i) :
    TendstoUniformlyOn (fun m z => H z * ∏ i ∈ Finset.range m, F i z)
      (fun z => H z * ∏' i, F i z) atTop K := by
  classical
  by_cases hKe : K = ∅
  · subst K
    exact tendstoUniformlyOn_empty
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := ⟨⟨hKne.choose, hKne.choose_spec⟩⟩
  let FK : ℕ → C(K, ℂ) := fun i =>
    ⟨fun z => F i z, continuousOn_iff_continuous_domRestrict.mp (hF i)⟩
  let HK : C(K, ℂ) := ⟨fun z => H z, continuousOn_iff_continuous_domRestrict.mp hH⟩
  have hn (i : ℕ) : ‖FK i - 1‖ ≤ b i := by
    apply (ContinuousMap.norm_le _ (hb₀ i)).mpr
    intro z
    exact hbound i z z.2
  have hs : Summable (fun i => ‖FK i - 1‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  have hm : Multipliable FK := by
    have hh := multipliable_one_add_of_summable hs
    convert hh using 1
    funext i
    ring
  have ht : Tendsto (fun m => HK * ∏ i ∈ Finset.range m, FK i) atTop
      (𝓝 (HK * ∏' i, FK i)) := tendsto_const_nhds.mul hm.tendsto_prod_tprod_nat
  rw [tendstoUniformlyOn_iff_restrict]
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  convert hu using 1
  · funext m z
    simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply, FK, HK,
      Set.domRestrict_apply]
    rfl
  · funext z
    simp only [Set.domRestrict_apply, ContinuousMap.mul_apply, HK]
    congr 1
    exact ContinuousMap.tprod_apply hm z

variable {a : Rates}

theorem factor_sub_one (ω : GraphParameters a) {R : ℝ} (hR : a.spread < R)
    (hβR : ω.beta 0 * R < 1) (i : ℕ) {z : ℂ} (hz : z ∈ halfPlane R) :
    ω.factor i z - 1 = -((ω.alpha i + ω.beta i : ℝ) : ℂ) * z /
      (1 + (ω.beta i : ℂ) * z) := by
  unfold factor
  rw [div_sub_one (ω.denominator_ne_zero hR hβR i hz)]
  congr 1
  push_cast
  ring

theorem factor_sub_one_norm_le (ω : GraphParameters a) {R B : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hB : 0 ≤ B) (i : ℕ)
    {z : ℂ} (hz : z ∈ halfPlane R) (hzB : ‖z‖ ≤ B) :
    ‖ω.factor i z - 1‖ ≤ (ω.alpha i + ω.beta i) * (B / (1 - ω.beta 0 * R)) := by
  rw [ω.factor_sub_one hR hβR i hz, norm_div, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (ω.alpha_nonneg i) (ω.beta_nonneg i))]
  have hδ : 0 < 1 - ω.beta 0 * R := by linarith
  calc
    _ ≤ ((ω.alpha i + ω.beta i) * B) / (1 - ω.beta 0 * R) :=
      div_le_div₀ (mul_nonneg (add_nonneg (ω.alpha_nonneg i) (ω.beta_nonneg i)) hB)
        (mul_le_mul_of_nonneg_left hzB (add_nonneg (ω.alpha_nonneg i) (ω.beta_nonneg i)))
        hδ (ω.denominator_norm_lower hR hβR i hz)
    _ = _ := by ring

theorem multipliable_factor (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) {z : ℂ} (hz : z ∈ halfPlane R) :
    Multipliable (fun i => ω.factor i z) := by
  have hs : Summable (fun i => ‖ω.factor i z - 1‖) :=
    (ω.summable.mul_right (‖z‖ / (1 - ω.beta 0 * R))).of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun i => ω.factor_sub_one_norm_le hR hβR (norm_nonneg _) i hz le_rfl)
  have hh := multipliable_one_add_of_summable hs
  convert hh using 1
  funext i
  ring

/-- The denominator product is nonzero on the source holomorphy half-plane. -/
theorem denominator_tprod_ne_zero (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) {z : ℂ} (hz : z ∈ halfPlane R) :
    (∏' i, (1 + (ω.beta i : ℂ) * z)) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (fun i => ω.denominator_ne_zero hR hβR i hz)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ω.beta_nonneg _)] using ω.beta_summable.mul_right ‖z‖

/-- The countable quotient product agrees with the quotient of its separately
convergent Bernoulli numerator and geometric denominator products. -/
theorem symbol_product_formula (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) {z : ℂ} (hz : z ∈ halfPlane R) :
    ω.symbol z = birthSymbol ω.time z *
      ((∏' i, (1 - (ω.alpha i : ℂ) * z)) / (∏' i, (1 + (ω.beta i : ℂ) * z))) := by
  have hα : Multipliable (fun i => 1 - (ω.alpha i : ℂ) * z) := by
    apply multipliable_one_sub_of_summable
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ω.alpha_nonneg _)] using ω.alpha_summable.mul_right ‖z‖
  have hβ : Multipliable (fun i => 1 + (ω.beta i : ℂ) * z) := by
    apply multipliable_one_add_of_summable
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ω.beta_nonneg _)] using ω.beta_summable.mul_right ‖z‖
  have hquot := hα.tendsto_prod_tprod_nat.div hβ.tendsto_prod_tprod_nat
    (ω.denominator_tprod_ne_zero hR hβR hz)
  have hfactor := (ω.multipliable_factor hR hβR hz).tendsto_prod_tprod_nat
  have he : (fun m => (∏ i ∈ Finset.range m, (1 - (ω.alpha i : ℂ) * z)) /
      (∏ i ∈ Finset.range m, (1 + (ω.beta i : ℂ) * z))) =
      (fun m => ∏ i ∈ Finset.range m, ω.factor i z) := by
    funext m
    exact (Finset.prod_div_distrib _ _).symm
  change Tendsto (fun m => (∏ i ∈ Finset.range m, (1 - (ω.alpha i : ℂ) * z)) /
      (∏ i ∈ Finset.range m, (1 + (ω.beta i : ℂ) * z))) atTop _ at hquot
  rw [he] at hquot
  exact congrArg (fun w => birthSymbol ω.time z * w) (tendsto_nhds_unique hfactor hquot)

/-- A uniform explicit bound for all finite prefix products on a bounded
subset of the half-plane. -/
theorem prefix_norm_le_exp (ω : GraphParameters a) {R B : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hB : 0 ≤ B)
    {z : ℂ} (hz : z ∈ halfPlane R) (hzB : ‖z‖ ≤ B) (m : ℕ) :
    ‖ω.prefixSymbol m z‖ ≤ ‖birthSymbol ω.time z‖ *
      Real.exp ((∑' i, (ω.alpha i + ω.beta i)) * (B / (1 - ω.beta 0 * R))) := by
  let b : ℕ → ℝ := fun i => (ω.alpha i + ω.beta i) * (B / (1 - ω.beta 0 * R))
  have hb₀ : ∀ i, 0 ≤ b i := fun i => mul_nonneg
    (add_nonneg (ω.alpha_nonneg i) (ω.beta_nonneg i)) (div_nonneg hB (by linarith))
  have hb : Summable b := ω.summable.mul_right _
  have hprod : ‖∏ i ∈ Finset.range m, ω.factor i z‖ ≤ Real.exp (∑' i, b i) := by
    apply (Finset.norm_prod_le _ _).trans
    apply le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_))
      ((Real.prod_one_add_le_exp_sum (Finset.range m) hb₀).trans
        (Real.exp_le_exp.mpr (hb.sum_le_tsum _ (fun _ _ => hb₀ _))))
    have hh := norm_add_le (ω.factor i z - 1) 1
    simp only [sub_add_cancel, norm_one] at hh
    have he := ω.factor_sub_one_norm_le hR hβR hB i hz hzB
    dsimp [b]
    linarith
  unfold prefixSymbol
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq
    (by rw [tsum_mul_right])

theorem prefix_tendstoUniformlyOn (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ halfPlane R) :
    TendstoUniformlyOn ω.prefixSymbol ω.symbol atTop K := by
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  apply uniform_product_of_summable_bound hK ω.factor (birthSymbol ω.time)
    (fun i => ((ω.differentiableOn_factor hR hβR i).continuousOn.mono hKR))
    (by unfold birthSymbol; fun_prop)
    (fun i => (ω.alpha i + ω.beta i) * (B / (1 - ω.beta 0 * R)))
    (ω.summable.mul_right _) (fun i => by
      apply mul_nonneg (add_nonneg (ω.alpha_nonneg i) (ω.beta_nonneg i))
      exact div_nonneg hB.le (by linarith))
  intro i z hz
  exact ω.factor_sub_one_norm_le hR hβR hB.le i (hKR hz) (hbound z hz)

theorem prefix_tendstoLocallyUniformlyOn (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) :
    TendstoLocallyUniformlyOn ω.prefixSymbol ω.symbol atTop (halfPlane R) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_halfPlane R)]
  exact fun K hKR hK => ω.prefix_tendstoUniformlyOn hR hβR hK hKR

/-- All prefix symbols and the infinite symbol share a bound on each fixed
compact subset; the bound is independent of prefix length. -/
theorem prefix_and_symbol_uniform_bound (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ halfPlane R) :
    ∃ M : ℝ, 0 < M ∧ (∀ m z, z ∈ K → ‖ω.prefixSymbol m z‖ ≤ M) ∧
      ∀ z ∈ K, ‖ω.symbol z‖ ≤ M := by
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hH : ContinuousOn (birthSymbol ω.time) K := by unfold birthSymbol; fun_prop
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hH
  let E := Real.exp ((∑' i, (ω.alpha i + ω.beta i)) * (B / (1 - ω.beta 0 * R)))
  let M := (max A 0 + 1) * E
  have hMpos : 0 < M := mul_pos (by positivity) (Real.exp_pos _)
  have hp : ∀ m z, z ∈ K → ‖ω.prefixSymbol m z‖ ≤ M := by
    intro m z hz
    apply (ω.prefix_norm_le_exp hR hβR hB.le (hKR hz) (hbound z hz) m).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact (hA z hz).trans ((le_max_left _ _).trans (by linarith))
  refine ⟨M, hMpos, hp, ?_⟩
  intro z hz
  exact le_of_tendsto ((ω.prefix_tendstoUniformlyOn hR hβR hK hKR).tendsto_at hz).norm
    (Eventually.of_forall (fun m => hp m z hz))

theorem differentiableOn_prefixSymbol (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (m : ℕ) :
    DifferentiableOn ℂ (ω.prefixSymbol m) (halfPlane R) := by
  apply DifferentiableOn.mul
  · unfold birthSymbol
    fun_prop
  · exact DifferentiableOn.fun_finsetProd (fun i _ => ω.differentiableOn_factor hR hβR i)

theorem differentiableOn_symbol (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) :
    DifferentiableOn ℂ ω.symbol (halfPlane R) :=
  (ω.prefix_tendstoLocallyUniformlyOn hR hβR).differentiableOn
    (Eventually.of_forall (ω.differentiableOn_prefixSymbol hR hβR)) (isOpen_halfPlane R)

/-- Vanishing geometric parameters remove the finite boundary of holomorphy,
without interpreting an inverse of zero as an upper parameter bound. -/
theorem differentiable_symbol_of_beta_head_zero (ω : GraphParameters a) (hβ : ω.beta 0 = 0) :
    Differentiable ℂ ω.symbol := by
  intro z
  let R := max (a.spread + 1) (-z.re + 1)
  have hR : a.spread < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hz : z ∈ halfPlane R := by
    have hh : -z.re + 1 ≤ R := le_max_right _ _
    change -R < z.re
    linarith
  exact (ω.differentiableOn_symbol hR (by simp [hβ])).differentiableAt
    ((isOpen_halfPlane R).mem_nhds hz)

@[simp] theorem symbol_zero (ω : GraphParameters a) : ω.symbol 0 = 1 := by
  simp [symbol, factor, birthSymbol]

end GraphParameters
end InhomogeneousModels
