module

public import InhomogeneousModels.DiscreteSpectralContours
public import InhomogeneousModels.ScalarCorrelationGeometry

/-! The literal mixed packed endpoint functions (98)--(100),
arXiv:2310.18055v2, Section 7. Integer degrees retain the negative
propagated Ψ indices in (99). -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped BigOperators Topology
namespace InhomogeneousModels

/-- Equations (98),(99), with the source's Ψ naming and integer degree. -/
def packedMixedPsi (a : Rates) (C : Contour) (α β : List ℝ) (t : ℝ)
    (j : ℤ) (x : ℕ) : ℂ :=
  -(a.atSite x : ℂ)⁻¹ * C.integral
    (fun w => w ^ j * packedSymbol α β t w / p a (x + 1) w)

/-- Equation (100), with the source's Φ naming. -/
def packedMixedPhi (a : Rates) (I : Contour) (α β : List ℝ) (t : ℝ)
    (j x : ℕ) : ℂ :=
  I.integral (fun u => p a x u / packedSymbol α β t u / u ^ (j + 1))

/-- Nonnegative Ψ degrees are Newton coefficients of the mixed symbol. -/
theorem packedMixedPsi_nat_eq_toeplitz (a : Rates) (C : Contour)
    (α β : List ℝ) (t : ℝ) (j x : ℕ) :
    packedMixedPsi a C α β t (j : ℤ) x =
      toeplitz a C (fun w => w ^ j * packedSymbol α β t w) 0 x := by
  unfold packedMixedPsi toeplitz
  congr 1
  apply congrArg C.integral
  funext w
  simp only [zpow_natCast, p, Finset.range_zero, Finset.prod_empty, one_div]
  ring

private theorem list_prod_differentiableOn {ι : Type*} (f : ι → ℂ → ℂ)
    (l : List ι) {U : Set ℂ} (hf : ∀ i ∈ l, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => (l.map (fun i => f i z)).prod) U := by
  induction l with
  | nil => simp [differentiableOn_const]
  | cons i l ih =>
    change DifferentiableOn ℂ (f i * fun z => (l.map (fun k => f k z)).prod) U
    exact (hf i List.mem_cons_self).mul (ih (fun k hk => hf k (List.mem_cons_of_mem _ hk)))

/-- Holomorphy of the actual finite mixed symbol on a common half-plane. -/
theorem packedSymbol_differentiableOn {R : ℝ} (α β : List ℝ) (t : ℝ)
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1) :
    DifferentiableOn ℂ (packedSymbol α β t) (halfPlane R) := by
  unfold packedSymbol
  apply DifferentiableOn.mul
  · apply DifferentiableOn.mul
    · apply list_prod_differentiableOn
      intro b hb
      unfold bernoulliSymbol
      fun_prop
    · apply list_prod_differentiableOn
      intro b hb
      exact differentiableOn_geometricSymbol (hβ b hb) (hβR b hb)
  · exact (differentiable_birthSymbol t).differentiableOn

/-- Zero parameters introduce no zero of the mixed symbol. -/
theorem packedSymbol_ne_zero_on_inner_trace {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β})
    (t : ℝ) {u : ℂ} (hu : u ∈ I.trace) : packedSymbol α β t u ≠ 0 := by
  unfold packedSymbol
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply List.prod_ne_zero
      intro hz
      rcases List.mem_map.mp hz with ⟨b, hb, hzero⟩
      revert hzero
      by_cases hb0 : b = 0
      · simp [hb0, bernoulliSymbol]
      · have hc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
        intro hz
        have he : u = (b : ℂ)⁻¹ := by
          apply mul_left_cancel₀ hc
          rw [mul_inv_cancel₀ hc]
          exact (sub_eq_zero.mp hz).symm
        exact (hCI.2.2.2.2.2 b hb hb0).1 (he ▸ hu)
    · apply List.prod_ne_zero
      intro hz
      rcases List.mem_map.mp hz with ⟨b, hb, hzero⟩
      revert hzero
      unfold geometricSymbol
      apply inv_ne_zero
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
        intro hz
        have he : u = -(b : ℂ)⁻¹ := by
          apply mul_left_cancel₀ hc
          rw [mul_neg, mul_inv_cancel₀ hc]
          linear_combination hz
        have hi := hCI.2.2.2.1 (Or.inl hu)
        have ho := hCI.2.2.2.2.1 b hb hb0
        exact zero_ne_one (ho.2.symm.trans (he ▸ hi.2))
  · exact Complex.exp_ne_zero _

/-- The outer function at natural degree is independent of the Figure 4 pair. -/
theorem packedMixedPsi_nat_contour_eq {a : Rates} {C I D J : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β})
    (hDJ : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β})
    (t : ℝ) (j x : ℕ) :
    packedMixedPsi a C α β t (j : ℤ) x = packedMixedPsi a D α β t (j : ℤ) x := by
  obtain ⟨F, _, hF, _, hfac, _⟩ := packedSymbol_finite_poles α β t
  unfold packedMixedPsi
  congr 1
  have he (w : ℂ) : w ^ (j : ℤ) * packedSymbol α β t w / p a (x + 1) w =
      (w ^ j * F w / (p a (x + 1) w * w ^ 0)) * inverseProduct (geometricPoles β) w := by
    rw [hfac, zpow_natCast, pow_zero, mul_one]
    ring
  simp_rw [he]
  exact C.integral_div_rate_pow_mul_inverseProduct_eq D a hCI.1 hDJ.1 hCI.2.1 hDJ.2.1
    (x + 1) 0 _ (fun z hz => ⟨geometricPoles_outside hCI z hz, geometricPoles_outside hDJ z hz⟩)
    ((differentiable_id.pow j).mul hF)

/-- Contour invariance for all integer Ψ indices, including the propagated
negative degrees, retaining the zero pole inside both outer contours. -/
theorem packedMixedPsi_contour_eq {a : Rates} {C I D J : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β})
    (hDJ : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β})
    (t : ℝ) (j : ℤ) (x : ℕ) :
    packedMixedPsi a C α β t j x = packedMixedPsi a D α β t j x := by
  cases j with
  | ofNat j => exact packedMixedPsi_nat_contour_eq hCI hDJ t j x
  | negSucc j =>
    obtain ⟨F, _, hF, _, hfac, _⟩ := packedSymbol_finite_poles α β t
    unfold packedMixedPsi
    congr 1
    have he (w : ℂ) : w ^ (Int.negSucc j) * packedSymbol α β t w / p a (x + 1) w =
        (F w / (p a (x + 1) w * w ^ (j + 1))) * inverseProduct (geometricPoles β) w := by
      rw [hfac, zpow_negSucc]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [he]
    exact C.integral_div_rate_pow_mul_inverseProduct_eq D a hCI.1 hDJ.1 hCI.2.1 hDJ.2.1
      (x + 1) (j + 1) _
      (fun z hz => ⟨geometricPoles_outside hCI z hz, geometricPoles_outside hDJ z hz⟩) hF

/-- Outer Ψ transfer only needs the actual poles and the prescribed zero
winding; no auxiliary inner contour is needed. -/
theorem packedMixedPsi_contour_eq_of_poles {a : Rates} {C D : Contour} {α β : List ℝ}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside)
    (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (h0C : (0 : ℂ) ∈ C.inside) (h0D : (0 : ℂ) ∈ D.inside)
    (hgC : ∀ z ∈ geometricPoles β, z ∈ C.outside)
    (hgD : ∀ z ∈ geometricPoles β, z ∈ D.outside)
    (t : ℝ) (j : ℤ) (x : ℕ) :
    packedMixedPsi a C α β t j x = packedMixedPsi a D α β t j x := by
  obtain ⟨F, _, hF, _, hfac, _⟩ := packedSymbol_finite_poles α β t
  unfold packedMixedPsi
  congr 1
  cases j with
  | ofNat j =>
    change C.integral (fun w => w ^ (j : ℤ) * packedSymbol α β t w / p a (x + 1) w) =
      D.integral (fun w => w ^ (j : ℤ) * packedSymbol α β t w / p a (x + 1) w)
    have he (w : ℂ) : w ^ (j : ℤ) * packedSymbol α β t w / p a (x + 1) w =
        (w ^ j * F w / (p a (x + 1) w * w ^ 0)) * inverseProduct (geometricPoles β) w := by
      rw [hfac, zpow_natCast, pow_zero, mul_one]
      ring
    simp_rw [he]
    exact C.integral_div_rate_pow_mul_inverseProduct_eq D a hC hD h0C h0D (x + 1) 0 _
      (fun z hz => ⟨hgC z hz, hgD z hz⟩) ((differentiable_id.pow j).mul hF)
  | negSucc j =>
    have he (w : ℂ) : w ^ (Int.negSucc j) * packedSymbol α β t w / p a (x + 1) w =
        (F w / (p a (x + 1) w * w ^ (j + 1))) * inverseProduct (geometricPoles β) w := by
      rw [hfac, zpow_negSucc]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [he]
    exact C.integral_div_rate_pow_mul_inverseProduct_eq D a hC hD h0C h0D (x + 1) (j + 1) _
      (fun z hz => ⟨hgC z hz, hgD z hz⟩) hF

/-- The inner function is independent of the Figure 4 pair. -/
theorem packedMixedPhi_contour_eq {a : Rates} {C I D J : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β})
    (hDJ : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β})
    (t : ℝ) (j x : ℕ) : packedMixedPhi a I α β t j x = packedMixedPhi a J α β t j x := by
  obtain ⟨_, G, _, hG, _, hfac⟩ := packedSymbol_finite_poles α β t
  have he (u : ℂ) : p a x u / packedSymbol α β t u / u ^ (j + 1) =
      (p a x u * G u * inverseProduct (bernoulliPoles α) u) / u ^ (j + 1) := by
    simp only [div_eq_mul_inv, hfac, mul_assoc]
  unfold packedMixedPhi
  simp_rw [he]
  exact I.integral_div_pow_mul_inverseProduct_eq J hCI.2.2.1 hDJ.2.2.1 (j + 1) _
    (fun z hz => ⟨bernoulliPoles_outside hCI z hz, bernoulliPoles_outside hDJ z hz⟩)
    ((differentiable_p a x).mul hG)

/-- Every finite geometric list has a common strict holomorphic margin. -/
theorem exists_packedHolomorphic (a : Rates) (β : List ℝ)
    (hβ : ∀ b ∈ β, GeometricBound a b) :
    ∃ R : ℝ, a.spread < R ∧ ∀ b ∈ β, b * R ≤ 1 := by
  classical
  have hev : ∀ᶠ R in 𝓝 a.spread, ∀ b ∈ β.toFinset, b * R < 1 := by
    rw [Filter.eventually_all_finset]
    intro b hb
    have hc : ContinuousAt (fun R : ℝ => b * R) a.spread :=
      continuous_const.continuousAt.mul continuous_id.continuousAt
    exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (hβ b (List.mem_toFinset.mp hb)).2)
  have hright : ∀ᶠ R in 𝓝[>] a.spread, a.spread < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hgood⟩ := (hright.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R, hR, fun b hb => (hgood b (List.mem_toFinset.mpr hb)).le⟩

/-- A finite mixed symbol admits a ratio-controlled Figure 4 pair, even
when geometric parameters have no global upper bound at zero spread. -/
theorem exists_packedMixed_spectral_contours_with_zero (a : Rates) (α β : List ℝ)
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b) :
    ∃ (R : ℝ) (C I : Contour) (r : ℝ), a.spread < R ∧ RateContour a R C ∧
      (∀ b ∈ β, b * R ≤ 1) ∧ CorrelationContours a C I {b | b ∈ α} {b | b ∈ β} ∧
      0 ≤ r ∧ r < 1 ∧ (∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) ∧
      ∀ w ∈ C.trace, ∀ k, ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  classical
  obtain ⟨R, hR, hβR⟩ := exists_packedHolomorphic a β hβ
  obtain ⟨C, ε, r, hε, hC, hU, hr, hr', hdist⟩ :=
    exists_newtonContour_near_zero a R (a.spread_nonneg.trans_lt hR)
  let A := ∑ b ∈ α.toFinset, b
  have hA : 0 ≤ A := Finset.sum_nonneg (fun b hb => hα b (List.mem_toFinset.mp hb))
  let rad := min ε (1 / (A + 1)) / 2
  have hrad : 0 < rad := div_pos (lt_min hε (by positivity)) (by norm_num)
  have hradε : rad < ε := by
    have hn := min_le_left ε (1 / (A + 1))
    dsimp [rad]
    linarith
  have hradA : rad < 1 / (A + 1) := by
    have hpos : 0 < 1 / (A + 1) := by positivity
    have hn := min_le_right ε (1 / (A + 1))
    dsimp [rad]
    linarith
  let I := circleContour 0 rad hrad
  have hinner : I.trace ∪ I.inside ⊆ closedBall (0 : ℂ) ε := by
    intro u hu
    simp only [I, mem_union, circleContour_trace, circleContour_inside, mem_sphere, mem_ball] at hu
    rcases hu with hu | hu
    · exact mem_closedBall.mpr (hu.trans_le hradε.le)
    · exact mem_closedBall.mpr (hu.trans hradε).le
  refine ⟨R, C, I, r, hR, hC, hβR, ⟨hC.2, hU (mem_closedBall_self hε.le), ?_,
    hinner.trans hU, ?_, ?_⟩, hr, hr', ?_, ?_⟩
  · rw [circleContour_inside]
    exact mem_ball_self hrad
  · intro b hb hb0
    have hbpos := lt_of_le_of_ne (hβ b hb).1 (Ne.symm hb0)
    exact geometricPole_outside_rateContour hC hbpos (hβR b hb)
  · intro b hb hb0
    have hbpos := lt_of_le_of_ne (hα b hb) (Ne.symm hb0)
    have hble : b ≤ A := Finset.single_le_sum
      (fun c hc => hα c (List.mem_toFinset.mp hc)) (List.mem_toFinset.mpr hb)
    have hradb : rad < b⁻¹ := hradA.trans (by
      simpa only [one_div] using one_div_lt_one_div_of_lt hbpos (show b < A + 1 by linarith))
    rw [circleContour_outside, mem_compl_iff, mem_closedBall, dist_zero_right,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbpos)]
    exact not_le.mpr hradb
  · intro u hu
    exact hdist u (hinner (Or.inl hu))

  · intro w hw k
    have hz := hdist 0 (mem_closedBall_self hε.le) w hw k
    simpa only [zero_sub, norm_neg] using hz

/-- A finite mixed symbol admits a ratio-controlled Figure 4 pair. -/
theorem exists_packedMixed_spectral_contours (a : Rates) (α β : List ℝ)
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b) :
    ∃ (R : ℝ) (C I : Contour) (r : ℝ), a.spread < R ∧ RateContour a R C ∧
      (∀ b ∈ β, b * R ≤ 1) ∧ CorrelationContours a C I {b | b ∈ α} {b | b ∈ β} ∧
      0 ≤ r ∧ r < 1 ∧ ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  obtain ⟨R, C, I, r, hR, hC, hβR, hCI, hr, hr', hd, _⟩ :=
    exists_packedMixed_spectral_contours_with_zero a α β hα hβ
  exact ⟨R, C, I, r, hR, hC, hβR, hCI, hr, hr', hd⟩

end InhomogeneousModels
