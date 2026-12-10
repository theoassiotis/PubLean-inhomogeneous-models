module

public import InhomogeneousModels.BesselKernelLimitUniform

/-! Integer-offset factors for the centered coordinates in Section 14.
Negative offsets are treated by finite inverse products, so no pointwise
limit of individual rates is introduced. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

/-- The normalized characteristic-polynomial prefix at centered offset d. -/
def prefixProduct (a : Rates) (ζ : ℝ) (N : ℕ) (d : ℤ) (v : ℂ) : ℂ :=
  shortProduct a ζ N 0 ((N : ℤ) + d).toNat v

/-- A finite correction to the N-term bulk product, with inverse products
for negative offsets. -/
def offsetProduct (a : Rates) (ζ : ℝ) (N : ℕ) : ℤ → ℂ → ℂ
  | .ofNat k, v => shortProduct a ζ N N k v
  | .negSucc k, v => 1 / shortProduct a ζ N (N - (k + 1)) (k + 1) v

theorem offsetProduct_tendstoUniformlyOn (a : Rates) (ζ : ℝ) (d : ℤ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N => offsetProduct a ζ N d) (fun _ : ℂ => 1)
      atTop (Metric.closedBall 0 ρ) := by
  cases d with
  | ofNat k => exact shortProduct_tendstoUniformlyOn a ζ id k ρ hρ
  | negSucc k =>
    have h := shortRatio_tendstoUniformlyOn a ζ (fun _ => 0) (fun N => N - (k + 1)) 0 (k + 1) ρ hρ
    convert h using 1
    funext N v
    simp [offsetProduct, shortProduct]

theorem shortProduct_append (a : Rates) (ζ : ℝ) (N M l k : ℕ) (v : ℂ) :
    shortProduct a ζ N M (l + k) v =
      shortProduct a ζ N M l v * shortProduct a ζ N (M + l) k v := by
  simp only [shortProduct, Finset.prod_range_add, Nat.add_assoc]

theorem shortProduct_ne_zero (a : Rates) (ζ : ℝ) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ))
    {v : ℂ} (hv : ‖v‖ ≤ ρ) (M l : ℕ) : shortProduct a ζ N M l v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact normalizedFactor_ne_zero a ζ hN hρ hsmall hv _

/-- The exact finite-product decomposition, including negative offsets. -/
theorem prefixProduct_eq (a : Rates) (ζ : ℝ) (d : ℤ) {N : ℕ} (hN : 0 < N)
    (hNd : d.natAbs ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 2 * (ρ * coefficientBound a ζ) ≤ (N : ℝ)) {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    prefixProduct a ζ N d v = normalizedProduct a ζ N v * offsetProduct a ζ N d v := by
  cases d with
  | ofNat k =>
    have hc : ((N : ℤ) + (Int.ofNat k)).toNat = N + k := by
      change ((N : ℤ) + (k : ℤ)).toNat = N + k
      omega
    rw [prefixProduct, hc, offsetProduct, shortProduct_append]
    simp only [Nat.zero_add, shortProduct, normalizedProduct]
  | negSucc k =>
    have hNk : k + 1 ≤ N := by simpa using hNd
    have hc : ((N : ℤ) + Int.negSucc k).toNat = N - (k + 1) := by omega
    let M := N - (k + 1)
    have hm : M + (k + 1) = N := by dsimp [M]; omega
    have hb : normalizedProduct a ζ N v =
        shortProduct a ζ N 0 M v * shortProduct a ζ N M (k + 1) v := by
      have he : normalizedProduct a ζ N v = shortProduct a ζ N 0 N v := by
        simp only [normalizedProduct, shortProduct, zero_add]
      rw [he]
      calc
        _ = shortProduct a ζ N 0 (M + (k + 1)) v := congrArg (fun l => shortProduct a ζ N 0 l v) hm.symm
        _ = _ := by rw [shortProduct_append, Nat.zero_add]
    rw [prefixProduct, hc, offsetProduct]
    change shortProduct a ζ N 0 M v = _
    rw [hb]
    have hn := shortProduct_ne_zero a ζ hN hρ hsmall hv M (k + 1)
    dsimp [M] at *
    field_simp

/-- The normalized prefix converges for every fixed integer centered offset. -/
theorem prefixProduct_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (d : ℤ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    TendstoUniformlyOn (fun N => prefixProduct a ζ N d)
      (fun v : ℂ => Complex.exp (v * ((ζ * (ā - 1) : ℝ) : ℂ)))
      atTop (Metric.closedBall 0 ρ) := by
  have hb := normalizedProduct_tendstoUniformlyOn a ζ ā hmean ρ hρ
  have ho := offsetProduct_tendstoUniformlyOn a ζ d ρ hρ
  have hm := uniform_mul hb ho (A := Real.exp (ρ * |ζ * (ā - 1)|)) (B := 1)
    (Real.exp_pos _).le (by norm_num) (fun v hv => by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv) (abs_nonneg _))
    (fun _ _ => by simp)
  simp only [mul_one] at hm
  apply hm.congr
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop d.natAbs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (ρ * coefficientBound a ζ))] with N hN hNd hsmall
  intro v hv
  exact (prefixProduct_eq a ζ d hN hNd hρ hsmall
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)).symm

end BesselKernelLimit
end InhomogeneousModels
