module

public import InhomogeneousModels.BesselKernelLimitOffsets
public import InhomogeneousModels.ScalarCircle

/-! Concrete factors of the rescaled Section 14 kernel, including all fixed
integer centered offsets. No individual-rate limit is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

/-- Uniform convergence is preserved by multiplication on a compact set
when the two limiting functions are continuous there. -/
theorem uniform_mul_compact {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {F G : ℕ → T → ℂ} {f g : T → ℂ}
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G g atTop K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun N x => F N x * G N x) (fun x => f x * g x) atTop K := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  exact uniform_mul hF hG (A := max A 0) (B := max B 0) (le_max_right _ _) (le_max_right _ _)
    (fun x hx => (hA x hx).trans (le_max_left _ _))
    (fun x hx => (hB x hx).trans (le_max_left _ _))

theorem uniform_const {T : Type*} (f : T → ℂ) (K : Set T) :
    TendstoUniformlyOn (fun _N : ℕ => f) f atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact Eventually.of_forall (fun _N _x _hx => by simpa using hε)

/-- The characteristic-polynomial ratio after removing its explicit power
and rate prefactors in (146). Variable order is `(z,v)`, as in the integrals. -/
def prefixRatio (a : Rates) (ζ : ℝ) (N : ℕ) (x y : ℤ) (zv : ℂ × ℂ) : ℂ :=
  prefixProduct a ζ N y zv.2 / prefixProduct a ζ N (x + 1) zv.1

theorem prefixRatio_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (x y : ℤ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N => prefixRatio a ζ N x y)
      (fun zv : ℂ × ℂ => Complex.exp ((zv.2 - zv.1) * ((ζ * (ā - 1) : ℝ) : ℂ)))
      atTop ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  let K := (Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)
  have hr := (normalizedRatio_tendstoUniformlyOn a ζ ā hmean ρ hρ).comp Prod.swap
  have hr' : TendstoUniformlyOn (fun (N : ℕ) (zv : ℂ × ℂ) => normalizedRatio a ζ N zv.swap)
      (fun zv => Complex.exp ((zv.2 - zv.1) * ((ζ * (ā - 1) : ℝ) : ℂ))) atTop K :=
    hr.mono (fun _ h => ⟨h.2, h.1⟩)
  have hy := (offsetProduct_tendstoUniformlyOn a ζ y ρ hρ).comp (fun zv : ℂ × ℂ => zv.2)
  have hx := (offsetProduct_tendstoUniformlyOn a ζ (x + 1) ρ hρ).comp (fun zv : ℂ × ℂ => zv.1)
  have hy' : TendstoUniformlyOn (fun (N : ℕ) (zv : ℂ × ℂ) => offsetProduct a ζ N y zv.2)
      (fun _ => 1) atTop K := hy.mono (fun _ h => h.2)
  have hx' : TendstoUniformlyOn (fun (N : ℕ) (zv : ℂ × ℂ) => offsetProduct a ζ N (x + 1) zv.1)
      (fun _ => 1) atTop K := hx.mono (fun _ h => h.1)
  have hc := uniform_div_one hy' hx'
  have hm := uniform_mul_compact ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) ρ))
    hr' hc (by fun_prop) continuousOn_const
  simp only [mul_one] at hm
  apply hm.congr
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop y.natAbs, eventually_ge_atTop (x + 1).natAbs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (ρ * coefficientBound a ζ))] with N hN hNy hNx hsmall
  intro zv hzv
  have hv : ‖zv.2‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hzv.2
  have hz : ‖zv.1‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hzv.1
  rw [prefixRatio, prefixProduct_eq a ζ y hN hNy hρ hsmall hv,
    prefixProduct_eq a ζ (x + 1) hN hNx hρ hsmall hz]
  simp only [normalizedRatio, Prod.swap, div_eq_mul_inv, mul_inv_rev]
  ring

private def twoRates : Rates where
  atSite := fun _ => 2
  boundedBelow := ⟨2, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  boundedAbove := ⟨2, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  lowerPositive := by norm_num [Set.range_const]

private theorem twoRates_mean : Tendsto (rateMean twoRates) atTop (𝓝 2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [rateMean, twoRates, hN']

def binomialProduct (ζ : ℝ) (N : ℕ) (v : ℂ) : ℂ := (1 - (ζ : ℂ) * v / N) ^ N

private theorem normalizedProduct_twoRates (ζ : ℝ) (N : ℕ) (v : ℂ) :
    normalizedProduct twoRates (-ζ) N v = binomialProduct ζ N v := by
  simp only [normalizedProduct, twoRates, binomialProduct]
  rw [Finset.prod_const, Finset.card_range]
  congr 1
  push_cast
  ring

def binomialRatio (ζ : ℝ) (N : ℕ) (zv : ℂ × ℂ) : ℂ :=
  binomialProduct ζ N zv.1 / binomialProduct ζ N zv.2

theorem binomialRatio_tendstoUniformlyOn (ζ : ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (binomialRatio ζ)
      (fun zv : ℂ × ℂ => Complex.exp ((zv.2 - zv.1) * (ζ : ℂ)))
      atTop ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  have h := normalizedRatio_tendstoUniformlyOn twoRates (-ζ) 2 twoRates_mean ρ hρ
  have he : normalizedRatio twoRates (-ζ) = binomialRatio ζ := by
    funext N zv
    exact congrArg₂ (fun u v : ℂ => u / v)
      (normalizedProduct_twoRates ζ N zv.1) (normalizedProduct_twoRates ζ N zv.2)
  rw [he] at h
  convert h using 1
  funext zv
  congr 1
  push_cast
  ring

private theorem coefficientBound_twoRates (ζ : ℝ) : coefficientBound twoRates (-ζ) = |ζ| * 3 := by
  norm_num [coefficientBound, Rates.upper, twoRates, Set.range_const]

theorem binomialProduct_ne_zero (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * (|ζ| * 3)) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) : binomialProduct ζ N v ≠ 0 := by
  rw [← normalizedProduct_twoRates]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply normalizedFactor_ne_zero twoRates (-ζ) hN hρ _ hv
  simpa only [coefficientBound_twoRates] using hsmall

theorem continuous_prefixProduct (a : Rates) (ζ : ℝ) (N : ℕ) (d : ℤ) :
    Continuous (prefixProduct a ζ N d) := by
  unfold prefixProduct shortProduct
  apply continuous_finsetProd
  intro k _
  exact continuous_const.add ((continuous_id.mul continuous_const).div_const _)

theorem continuous_binomialProduct (ζ : ℝ) (N : ℕ) : Continuous (binomialProduct ζ N) := by
  exact (continuous_const.sub ((continuous_const.mul continuous_id).div_const _)).pow N

theorem continuousOn_prefixRatio (a : Rates) (ζ : ℝ) (x y : ℤ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ)) :
    ContinuousOn (prefixRatio a ζ N x y)
      ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  apply ContinuousOn.div
  · exact (continuous_prefixProduct a ζ N y).comp continuous_snd |>.continuousOn
  · exact (continuous_prefixProduct a ζ N (x + 1)).comp continuous_fst |>.continuousOn
  · intro zv hzv
    exact shortProduct_ne_zero a ζ hN hρ hsmall
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzv.1) _ _

theorem continuousOn_binomialRatio (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * (|ζ| * 3)) ≤ (N : ℝ)) :
    ContinuousOn (binomialRatio ζ N)
      ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  apply ContinuousOn.div
  · exact (continuous_binomialProduct ζ N).comp continuous_fst |>.continuousOn
  · exact (continuous_binomialProduct ζ N).comp continuous_snd |>.continuousOn
  · intro zv hzv
    exact binomialProduct_ne_zero ζ hN hρ hsmall
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzv.2)

/-- The two large finite-product ratios combine to the exact exponential
`exp(ζ ā (v-z))` in (148); this retains the source's sign and variable order. -/
theorem bulk_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (x y : ℤ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N zv => prefixRatio a ζ N x y zv * binomialRatio ζ N zv)
      (fun zv : ℂ × ℂ => Complex.exp ((zv.2 - zv.1) * ((ζ * ā : ℝ) : ℂ)))
      atTop ((Metric.closedBall (0 : ℂ) ρ) ×ˢ (Metric.closedBall (0 : ℂ) ρ)) := by
  have h := uniform_mul_compact ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) ρ))
    (prefixRatio_tendstoUniformlyOn a ζ ā hmean x y ρ hρ)
    (binomialRatio_tendstoUniformlyOn ζ ρ hρ) (by fun_prop) (by fun_prop)
  have he : (fun zv : ℂ × ℂ => Complex.exp ((zv.2 - zv.1) * ((ζ * (ā - 1) : ℝ) : ℂ)) *
      Complex.exp ((zv.2 - zv.1) * (ζ : ℂ))) =
      (fun zv => Complex.exp ((zv.2 - zv.1) * ((ζ * ā : ℝ) : ℂ))) := by
    funext zv
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he] at h
  exact h

end BesselKernelLimit
end InhomogeneousModels
