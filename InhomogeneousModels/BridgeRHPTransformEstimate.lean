module

public import InhomogeneousModels.BridgeRHPTransformJumps

/-! Proposition 13.16, scalar case. Compact bounds on the fixed factors
and the rate-product estimates give a uniform Neumann estimate for the
actual error on inner and outer evaluation circles. -/
@[expose] public section

noncomputable section
open Set Filter Bornology Metric
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

/-- Uniform in the particle number on the fixed inner auxiliary circle. -/
theorem innerJumpCoefficient_bound {a : Rates} {c η r : ℝ} {M : ℕ} {F Sp Sm : ℂ → ℂ}
    (hc : 0 ≤ c) (hc3 : c < 1/3) (hcr : c < r) (hrc : r < 1-2*c)
    (hηr : η < r) (hrη : r < η⁻¹) (ha : CoreBounds a c)
    (hFac : Factorization F Sp Sm η M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N z, ‖z‖ = r →
      ‖innerJumpCoefficient a M N F Sp z‖ ≤ B*(contraction c r)^N := by
  have hcont : ContinuousOn (fun z : ℂ => (Sp z)^2/F z) (Cauchy.Circle r) := by
    intro z hz
    have he : ‖z‖ = r := by simpa using hz
    exact (((hFac.plus_holomorphic z (he ▸ hrη)).pow 2).div
      (hFac.annulus_differentiable (he ▸ hηr) (he ▸ hrη))
      (hFac.annulus_nonzero (he ▸ hηr) (he ▸ hrη))).continuousAt.continuousWithinAt
  obtain ⟨B0,hB0⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hq : 0 ≤ contraction c r := (radius_bounds hc hc3 hcr hrc).2.2.2.2.1.le
  refine ⟨B*(contraction c r)^M, mul_nonneg hB (pow_nonneg hq _),?_⟩
  intro N z hz
  rw [innerJumpCoefficient, show -((rateProduct a (M+N) : ℂ)*Sp z)^2 *
      (p a (M+N) (1-z)/F z) =
      -((rateProduct a (M+N) : ℂ)^2 * p a (M+N) (1-z)) * ((Sp z)^2/F z) by ring,
    norm_mul, norm_neg]
  calc
    _ ≤ ((contraction c r)^M*(contraction c r)^N)*B :=
      mul_le_mul (inner_conjugated_p_bound hc hc3 hcr hrc ha M N z hz)
        ((hB0 z (by simpa using hz)).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))
    _ = _ := by ring

/-- Uniform in the particle number on the fixed outer auxiliary circle. -/
theorem outerJumpCoefficient_bound {a : Rates} {c η r : ℝ} {M : ℕ} {F Sp Sm : ℂ → ℂ}
    (hc : 0 ≤ c) (hc3 : c < 1/3) (hcr : c < r) (hrc : r < 1-2*c)
    (hηR : η < r⁻¹) (hRη : r⁻¹ < η⁻¹) (ha : CoreBounds a c)
    (hcη : c < η) (hFac : Factorization F Sp Sm η M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N z, ‖z‖ = r⁻¹ →
      ‖outerJumpCoefficient a M N F Sm z‖ ≤ B*(contraction c r)^N := by
  have hcont : ContinuousOn (fun z : ℂ => (Sm z/p a M (1-z))^2/F z) (Cauchy.Circle r⁻¹) := by
    intro z hz
    have he : ‖z‖ = r⁻¹ := by simpa using hz
    have hηz : η < ‖z‖ := he ▸ hηR
    have hzη : ‖z‖ < η⁻¹ := he ▸ hRη
    have hp := p_ne_zero hc ha M z (hcη.trans hηz)
    exact ((((hFac.minus_holomorphic z hηz).div (shifted_p_differentiableAt a M z) hp).pow 2).div
      (hFac.annulus_differentiable hηz hzη)
      (hFac.annulus_nonzero hηz hzη)).continuousAt.continuousWithinAt
  obtain ⟨B0,hB0⟩ := (isCompact_sphere (0 : ℂ) r⁻¹).exists_bound_of_continuousOn hcont
  let B := max B0 0
  let U := ((r⁻¹+c)/(1-c)^3)^M
  have hB : 0 ≤ B := le_max_right _ _
  have hb := radius_bounds hc hc3 hcr hrc
  have hq : 0 ≤ contraction c r := hb.2.2.2.2.1.le
  have hU : 0 ≤ U := pow_nonneg (div_nonneg (add_nonneg (inv_nonneg.mpr hb.1.le) hc)
    (pow_nonneg hb.2.2.1.le _)) _
  refine ⟨B*U, mul_nonneg hB hU,?_⟩
  intro N z hz
  let A : ℂ := rateProduct a (M+N)
  let P := p a M (1-z)
  let Q := p a (M+N) (1-z)
  have hA : A ≠ 0 := rateProduct_complex_ne_zero a (M+N)
  have hcz : c < ‖z‖ := hcη.trans (hz ▸ hηR)
  have hP : P ≠ 0 := p_ne_zero hc ha M z hcz
  have hQ : Q ≠ 0 := p_ne_zero hc ha (M+N) z hcz
  have hF : F z ≠ 0 := hFac.annulus_nonzero (hz ▸ hηR) (hz ▸ hRη)
  change ‖(Sm z/(A*P))^2*(P^2/(Q*F z))‖ ≤ _
  rw [show (Sm z/(A*P))^2*(P^2/(Q*F z)) =
    (A⁻¹^2*(P^2/Q))*((Sm z/P)^2/F z) by field_simp, norm_mul]
  calc
    _ ≤ (U*(contraction c r)^N)*B :=
      mul_le_mul (outer_conjugated_p_ratio_bound hc hc3 hcr hrc ha M N z hz)
        ((hB0 z (by simpa using hz)).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg hU (pow_nonneg hq _))
    _ = _ := by ring

/-- Fixed inner and outer evaluation circles in the factorization annulus
carry the actual uniform relative error from Proposition 13.16. -/
theorem scalar_error_uniform {a : Rates} {c η r ρ σ : ℝ} {M : ℕ}
    {F Sp Sm : ℂ → ℂ} {Yi Yo : ℕ → ℂ → ScalarMatrix}
    (hc : 0 ≤ c) (hc3 : c < 1/3) (ha : CoreBounds a c) (hcη : c < η)
    (hηρ : η < ρ) (hρr : ρ < r) (hrc : r < 1-2*c)
    (hRσ : r⁻¹ < σ) (hση : σ < η⁻¹)
    (hFac : Factorization F Sp Sm η M)
    (count : ℕ → ℕ) (hcount : ∀ n, n ≤ count n)
    (hY : ∀ n, ShiftedSolution a c η M (count n) F (Yi n) (Yo n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      (∀ z : ℂ, ‖z‖=ρ →
        ‖errorInside (rateProduct a (M+count n)) Sp (Yi n) z-1‖ ≤ B*(contraction c r)^n) ∧
      (∀ w : ℂ, ‖w‖=σ →
        ‖errorOutside (rateProduct a (M+count n)) (fun z => p a (M+count n) (1-z)) Sm (Yo n) w-1‖
          ≤ B*(contraction c r)^n) := by
  have hηr := hηρ.trans hρr
  have hcr := hcη.trans hηr
  have hb := radius_bounds hc hc3 hcr hrc
  have hR1 : 1 < r⁻¹ := (one_lt_inv₀ hb.1).mpr hb.2.1
  have hrR := hb.2.1.trans hR1
  have hRη := hRσ.trans hση
  have hηR := hηr.trans hrR
  let E (N : ℕ) := sections hc hcη hηr hrR hRη hFac (hY N) ha
  let D (N : ℕ) : Cauchy.AlternatingJumps (E N) := scalarJumps hc hcη hηr hrR hRη hFac (hY N) ha
  obtain ⟨Bi,hBi,hi⟩ := innerJumpCoefficient_bound hc hc3 hcr hrc hηr (hrR.trans hRη) ha hFac
  obtain ⟨Bo,hBo,ho⟩ := outerJumpCoefficient_bound hc hc3 hcr hrc hηR hRη ha hcη hFac
  have hq := hb.2.2.2.2.1.le
  have hiD (n : ℕ) : ‖(D n).wInner‖ ≤ Bi*(contraction c r)^n := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hBi (pow_nonneg hq _))).mpr
    intro z
    exact ((norm_upperDeviation_le _).trans (hi (count n) z (by simp))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hb.2.2.2.2.2.le (hcount n)) hBi)
  have hoD (n : ℕ) : ‖(D n).wOuter‖ ≤ Bo*(contraction c r)^n := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hBo (pow_nonneg hq _))).mpr
    intro z
    exact ((norm_lowerDeviation_le _).trans (ho (count n) z (by simp))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hb.2.2.2.2.2.le (hcount n)) hBo)
  have hseed (n : ℕ) : ‖(D n).seed‖ ≤ 1 := by
    apply (D n).seed_norm_le.trans
    change max ‖(1:ScalarMatrix)*firstColumn‖ ‖(1:ScalarMatrix)*secondColumn‖ ≤ 1
    simpa only [one_mul] using max_le norm_firstColumn_le norm_secondColumn_le
  let B := 2*1*((r/min |r-ρ| |r-σ|)*Bi + (r⁻¹/min |r⁻¹-ρ| |r⁻¹-σ|)*Bo)
  refine ⟨max B 0, le_max_right _ _,?_⟩
  have hB := Cauchy.eventually_eval_sub_norm_le_on_two_circles hb.1 hrR D hq hb.2.2.2.2.2
    hiD hoD hseed hρr.ne (hρr.trans hrR).ne (hrR.trans hRσ).ne' hRσ.ne'
  filter_upwards [hB] with n hn
  have hnorm (z : ℂ) (hz : z ∈ Cauchy.Circle ρ ∪ Cauchy.Circle σ) :
      ‖(E n).eval z-1‖ ≤ max B 0 * (contraction c r)^n :=
    (hn z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq _))
  constructor
  · intro z hz
    have hm : z ∈ Cauchy.Circle ρ := by simpa using hz
    simpa only [Cauchy.Sections.eval, hz, ite_eq_left hρr, E, sections] using hnorm z (Or.inl hm)
  · intro w hw
    have hm : w ∈ Cauchy.Circle σ := by simpa using hw
    simpa only [Cauchy.Sections.eval, hw, ite_eq_right (hrR.trans hRσ).not_gt,
      ite_eq_right hRσ.not_gt, E, sections] using
      hnorm w (Or.inr hm)

end InhomogeneousModels.BridgeRHP
