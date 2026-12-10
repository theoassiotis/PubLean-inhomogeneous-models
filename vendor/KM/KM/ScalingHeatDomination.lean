module

public import KM.ScalingPoissonDomination
public import KM.ScalingPoissonBasic
public import KM.ScalingHeatRemainder

/-! One uniform majorant on the compact spectral enclosure for the actual
rescaled heat remainder, in all relative ranks and both spectral parities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace KM.ScalingLimit
open BoundedPaths TaylorKernelRemainder ScalingHeatRemainder

/-- The exact remainder integrand for the scaled entry, with fixed parities
and sites. -/
def scaledRemainder (E : Environment) (τ η : ℝ) (z z' : Point) (N : ℕ) : ℝ → ℂ :=
  remainderIntegrand E z.1.isDual z'.1.isDual ((N:ℝ)*τ)
    (displacement η N+z.1.second) (displacement η N+z'.1.second) z.2 z'.2

theorem scaledRemainder_zero (E : Environment) (τ η : ℝ) (z z' : Point) (N : ℕ) :
    scaledRemainder E τ η z z' N 0 = 0 := by
  apply remainderIntegrand_zero
  have h : 0 < z.1.second := by cases z.1 <;> simp [Level.second]
  omega

/-- The exact finite Poisson expansion with the displacement cancelled
in the integer power. -/
theorem scaledRemainder_eq_poisson (E : Environment) (τ η : ℝ) (z z' : Point) (N : ℕ)
    {s : ℝ} (hs : s ≠ 0) :
    scaledRemainder E τ η z z' N s = rowWeight E z.1.isDual z.2 s *
      ∑ j ∈ Finset.range ((Q E.rates z'.1.isDual z'.2).natDegree+1),
        (s:ℂ)^((z.1.second:ℤ)-z'.1.second+j) * ((Q E.rates z'.1.isDual z'.2).coeff j : ℂ) *
          (ScalingPoisson.tail ((N:ℝ)*τ*s) (displacement η N+z'.1.second-j) : ℂ) := by
  unfold scaledRemainder
  rw [remainderIntegrand_eq_poissonComplement E _ _ _ _ _ _ _ hs]
  simp only [ScalingPoisson.tail, Nat.cast_add, add_sub_add_left_eq_sub]

private theorem norm_poisson_power (d : ℤ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (k : ℕ) :
    ‖(s : ℂ)^d * (ScalingPoisson.tail r k : ℂ)‖ = s^d * ScalingPoisson.tail r k := by
  rw [norm_mul, norm_zpow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg (ScalingPoisson.tail_nonneg hr k)]

/-- Each signed-power monomial has a uniform bound for positive spectral
coordinates in the enclosure, including arbitrarily close to zero. -/
theorem eventually_bounded_poisson_power
    (τ η K : ℝ) (hτ : 0 < τ) (hη : 0 < η) (hK : 0 ≤ K)
    (m j : ℕ) (d : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ K →
      ‖(s : ℂ)^d * (ScalingPoisson.tail ((N:ℝ)*τ*s)
          (displacement η N + m-j) : ℂ)‖ ≤ C := by
  cases d with
  | ofNat a =>
      refine ⟨K^a, pow_nonneg hK a, ?_⟩
      filter_upwards with N s hs hsK
      have hr : 0 ≤ (N:ℝ)*τ*s := by positivity
      rw [norm_poisson_power _ hs.le hr]
      change s^(a:ℤ) * _ ≤ _
      rw [zpow_natCast]
      exact (mul_le_of_le_one_right (pow_nonneg hs.le a) (ScalingPoisson.tail_le_one hr _)).trans
        (pow_le_pow_left₀ hs.le hsK _)
  | negSucc a =>
      let d := a+1
      let C := τ/(η/2)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      refine ⟨C^d, pow_nonneg hC d, ?_⟩
      filter_upwards [eventually_cutoff_shift_bound η hη m j d] with N hcut s hs _
      let k := displacement η N + m-j
      let r := (N:ℝ)*τ*s
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hbase : r / (((k-d : ℕ):ℝ)+1) ≤ C*s := by
        apply (div_le_iff₀ (by positivity)).2
        have hmul : C*s*((N:ℝ)*(η/2)) ≤ C*s*(((k-d : ℕ):ℝ)+1) :=
          mul_le_mul_of_nonneg_left hcut.2 (mul_nonneg hC hs.le)
        have he : C*s*((N:ℝ)*(η/2)) = r := by
          dsimp [C,r]
          field_simp [hη.ne']
          <;> ring
        rwa [he] at hmul
      have htail : ScalingPoisson.tail r k ≤ (C*s)^d := by
        have h := poissonComplement_shift_le r hr (k-d) d
        rw [Nat.sub_add_cancel hcut.1] at h
        exact h.trans (pow_le_pow_left₀ (by positivity) hbase d)
      change ‖(s : ℂ)^(Int.negSucc a) * (ScalingPoisson.tail r k : ℂ)‖ ≤ C^d
      have he : Int.negSucc a = -(d:ℤ) := by simp [d, Int.negSucc_eq]
      rw [norm_poisson_power _ hs.le hr, he, zpow_neg, zpow_natCast]
      calc
        _ ≤ (s^d)⁻¹ * (C*s)^d := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = _ := by rw [mul_pow]; field_simp [pow_ne_zero _ hs.ne']

/-- A scalar bound independent of time on the entire spectral enclosure,
including mass at zero. -/
theorem eventually_bounded_scaledRemainder (E : Environment) (τ η : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (z z' : Point) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ s ∈ Icc (0:ℝ) (3*E.clock),
      ‖scaledRemainder E τ η z z' N s‖ ≤ C := by
  classical
  let d : ℤ := (z.1.second : ℤ)-z'.1.second
  let p := Q E.rates z'.1.isDual z'.2
  let J := Finset.range (p.natDegree+1)
  let row := rowWeight E z.1.isDual z.2
  let K := 3*E.clock
  have hK : 0 ≤ K := by dsimp [K]; linarith [E.clock_pos]
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) K)).bddAbove_image
    (continuous_rowWeight E z.1.isDual z.2).norm.continuousOn
  have hrow (s : ℝ) (hs : s ∈ Icc (0:ℝ) K) : ‖row s‖ ≤ C :=
    hC (Set.mem_image_of_mem _ hs)
  have hC₀ : 0 ≤ C := (norm_nonneg (row 0)).trans (hrow 0 ⟨le_rfl,hK⟩)
  choose B hB hpow using fun j => eventually_bounded_poisson_power τ η K hτ hη hK
    z'.1.second j (d+j)
  let D : ℝ := ∑ j ∈ J, B j * ‖(p.coeff j : ℂ)‖
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) (norm_nonneg _))
  refine ⟨C*D, mul_nonneg hC₀ hD, ?_⟩
  have hall := (J.eventually_all).2 (fun j _ => hpow j)
  filter_upwards [hall] with N hN s hs
  by_cases hs0 : s = 0
  · rw [hs0, scaledRemainder_zero, norm_zero]
    exact mul_nonneg hC₀ hD
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hform : scaledRemainder E τ η z z' N s = row s *
      ∑ j ∈ J, (s:ℂ)^(d+j) * (p.coeff j : ℂ) *
        (ScalingPoisson.tail ((N:ℝ)*τ*s) (displacement η N+z'.1.second-j) : ℂ) := by
    exact scaledRemainder_eq_poisson E τ η z z' N hs0
  rw [hform, norm_mul]
  apply mul_le_mul (hrow s hs) _ (norm_nonneg _) hC₀
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_right_comm, norm_mul]
  exact mul_le_mul_of_nonneg_right (hN j hj s hspos hs.2) (norm_nonneg _)

end KM.ScalingLimit
