module

public import InhomogeneousModels.DiscreteRowSpectral

@[expose] public section

open Set Metric
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

/-- One ratio-controlled contour pair can serve the entire finite schedule.
The outer margin uses the geometric bound and the inner radius uses the
Bernoulli bound, including its attained endpoint. -/
theorem exists_discrete_spectral_contours (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) (h : ℕ) :
    ∃ (R : ℝ) (C I : Contour) (r : ℝ), a.spread < R ∧ RateContour a R C ∧
      KilledDiscrete.HolomorphicWindow R steps 0 h ∧
      CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h) ∧
      0 ≤ r ∧ r < 1 ∧ ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  obtain ⟨R, hR, hgeom⟩ := KilledDiscrete.exists_holomorphicWindow a steps 0 h (fun i _ => hsteps i)
  obtain ⟨C, ε, r, hε, hC, hU, hr, hr', hdist⟩ :=
    exists_newtonContour_near_zero a R (a.spread_nonneg.trans_lt hR)
  have hA : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  let rad := min ε a.upper / 2
  have hrad : 0 < rad := div_pos (lt_min hε hA) (by norm_num)
  have hradε : rad < ε := by
    have hn := min_le_left ε a.upper
    dsimp [rad]
    linarith
  have hradA : rad < a.upper := by
    have hn := min_le_right ε a.upper
    dsimp [rad]
    linarith
  let I := circleContour 0 rad hrad
  have hinner : I.trace ∪ I.inside ⊆ closedBall (0 : ℂ) ε := by
    intro u hu
    simp only [I, mem_union, circleContour_trace, circleContour_inside, mem_sphere, mem_ball] at hu
    rcases hu with hu | hu
    · exact mem_closedBall.mpr (hu.trans_le hradε.le)
    · exact mem_closedBall.mpr (hu.trans hradε).le
  refine ⟨R, C, I, r, hR, hC, hgeom, ⟨hC.2, hU (mem_closedBall_self hε.le), ?_,
    hinner.trans hU, ?_, ?_⟩, hr, hr', ?_⟩
  · rw [circleContour_inside]
    exact mem_ball_self hrad
  · rintro β ⟨k, hk, hkh, hstep⟩ hb0
    have hb : GeometricBound a β := by simpa only [hstep, DiscreteStep.admissible] using hsteps k
    have hbpos := lt_of_le_of_ne hb.1 (Ne.symm hb0)
    exact geometricPole_outside_rateContour hC hbpos
      (hgeom k (Finset.mem_Ico.mpr ⟨hk, by simpa only [zero_add] using hkh⟩) β hstep)
  · rintro α ⟨k, _, _, hstep⟩ ha0
    have ha : BernoulliBound a α := by simpa only [hstep, DiscreteStep.admissible] using hsteps k
    have hapos := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    have halower : a.upper ≤ α⁻¹ := by
      have hInv := (inv_le_inv₀ (inv_pos.mpr hA) hapos).mpr ha.2
      simpa only [inv_inv] using hInv
    rw [circleContour_outside, mem_compl_iff, mem_closedBall, dist_zero_right,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hapos)]
    exact not_le.mpr (hradA.trans_le halower)
  · intro u hu
    exact hdist u (hinner (Or.inl hu))

/-- An entire factor multiplying a mixed symbol preserves the same exterior
geometric poles. This includes the monomial factors of the endpoint basis. -/
theorem toeplitz_entire_mul_discreteSymbol_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x y : ℕ) :
    toeplitz a C (fun z => f z * discreteSymbol steps s t z) x y =
      toeplitz a D (fun z => f z * discreteSymbol steps s t z) x y := by
  obtain ⟨α, β, hsymbol, hα, hβ⟩ := exists_discreteSymbol_packedSymbol steps s t
  have hc : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hCI ht
  have hd : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hDJ ht
  obtain ⟨F, _, hF, _, hFfac, _⟩ := packedSymbol_finite_poles α β 0
  have he (z : ℂ) : p a x z / p a (y + 1) z * (f z * discreteSymbol steps s t z) =
      ((p a x z * f z * F z) / (p a (y + 1) z * z ^ 0)) * inverseProduct (geometricPoles β) z := by
    rw [hsymbol, hFfac, pow_zero, mul_one]
    ring
  unfold toeplitz
  simp_rw [he]
  congr 1
  exact C.integral_div_rate_pow_mul_inverseProduct_eq D a hCI.1 hDJ.1 hCI.2.1 hDJ.2.1
    (y + 1) 0 _ (fun z hz => ⟨geometricPoles_outside hc z hz, geometricPoles_outside hd z hz⟩)
    (((differentiable_p a x).mul hf).mul hF)

/-- The backward endpoint coefficient only sees zero and the prescribed
exterior Bernoulli poles, counted with multiplicity. -/
theorem discreteRowPsi_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) (j x : ℕ) : discreteRowPsi a I steps t j x = discreteRowPsi a J steps t j x := by
  obtain ⟨α, β, hsymbol, hα, hβ⟩ := exists_discreteSymbol_packedSymbol steps 0 t
  have hc : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hCI ht
  have hd : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hDJ ht
  obtain ⟨_, G, _, hG, _, hGfac⟩ := packedSymbol_finite_poles α β 0
  have he (z : ℂ) : p a x z / discreteSymbol steps 0 t z / z ^ (j + 1) =
      (p a x z * G z * inverseProduct (bernoulliPoles α) z) / z ^ (j + 1) := by
    simp only [hsymbol, div_eq_mul_inv, hGfac, mul_assoc]
  unfold discreteRowPsi
  simp_rw [he]
  exact I.integral_div_pow_mul_inverseProduct_eq J hCI.2.2.1 hDJ.2.2.1 (j + 1) _
    (fun z hz => ⟨bernoulliPoles_outside hc z hz, bernoulliPoles_outside hd z hz⟩)
    ((differentiable_p a x).mul hG)

private theorem discreteRowPhi_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) (j x : ℕ) : discreteRowPhi a C steps t j x = discreteRowPhi a D steps t j x :=
  toeplitz_entire_mul_discreteSymbol_contour_eq hCI hDJ ht (differentiable_id.pow j) 0 x

private theorem toeplitz_discreteSymbol_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) (x y : ℕ) :
    toeplitz a C (discreteSymbol steps s t) x y = toeplitz a D (discreteSymbol steps s t) x y := by
  simpa only [one_mul] using toeplitz_entire_mul_discreteSymbol_contour_eq hCI hDJ (s := s) ht
    (f := fun _ => 1) (differentiable_const 1) x y

/-- Absolute biorthogonality for the discrete endpoint families on every
Figure 4 contour pair for the finite observation horizon. -/
theorem discrete_row_biorthogonal_hasSum {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a) {h t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) (i j : ℕ) :
    Summable (fun x => ‖discreteRowPhi a C steps t i x * discreteRowPsi a I steps t j x‖) ∧
      HasSum (fun x => discreteRowPhi a C steps t i x * discreteRowPsi a I steps t j x)
        (delta i j : ℂ) := by
  obtain ⟨R, D, J, r, hR, hD, hgeom, hDJ, hr, hr', hdist⟩ := exists_discrete_spectral_contours a steps hsteps h
  simpa only [discreteRowPhi_contour_eq hCI hDJ ht, discreteRowPsi_contour_eq hCI hDJ ht] using
    discrete_row_biorthogonal_hasSum_of_ratio hD hsteps hgeom hDJ ht hr hr' hdist i j

/-- The mixed-time backward propagation formula on every prescribed pair. -/
theorem discreteRowPsi_backward_hasSum {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a) {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) (j x : ℕ) :
    Summable (fun y => ‖toeplitz a C (discreteSymbol steps s t) x y * discreteRowPsi a I steps t j y‖) ∧
      HasSum (fun y => toeplitz a C (discreteSymbol steps s t) x y * discreteRowPsi a I steps t j y)
        (discreteRowPsi a I steps s j x) := by
  obtain ⟨R, D, J, r, hR, hD, hgeom, hDJ, hr, hr', hdist⟩ := exists_discrete_spectral_contours a steps hsteps h
  simpa only [toeplitz_discreteSymbol_contour_eq hCI hDJ ht, discreteRowPsi_contour_eq hCI hDJ ht,
    discreteRowPsi_contour_eq hCI hDJ (hst.trans ht)] using
    discreteRowPsi_backward_hasSum_of_ratio hD hsteps hgeom hDJ hst ht hr hr' hdist j x

/-- The mixed-time forward propagation formula on every prescribed pair. -/
theorem discreteRowPhi_forward_hasSum_of_contours {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a) {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) (i y : ℕ) :
    HasSum (fun x => discreteRowPhi a C steps s i x * toeplitz a C (discreteSymbol steps s t) x y)
      (discreteRowPhi a C steps t i y) := by
  obtain ⟨R, D, J, r, hR, hD, hgeom, hDJ, hr, hr', hdist⟩ := exists_discrete_spectral_contours a steps hsteps h
  simpa only [discreteRowPhi_contour_eq hCI hDJ (hst.trans ht), toeplitz_discreteSymbol_contour_eq hCI hDJ ht,
    discreteRowPhi_contour_eq hCI hDJ ht] using discreteRowPhi_forward_hasSum hR hD hsteps hgeom hst ht i y

/-- The complete mixed discrete kernel is independent of the Figure 4 pair. -/
theorem rowKernel_discrete_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hs : s ≤ h) (ht : t ≤ h) (n x y : ℕ) :
    rowKernel a C I (discreteSymbol steps) n (s, x) (t, y) =
      rowKernel a D J (discreteSymbol steps) n (s, x) (t, y) := by
  rw [rowKernel_discrete_eq_spectral hCI n hs ht, rowKernel_discrete_eq_spectral hDJ n hs ht]
  simp only [toeplitz_discreteSymbol_contour_eq hCI hDJ ht, discreteRowPhi_contour_eq hCI hDJ ht,
    discreteRowPsi_contour_eq hCI hDJ hs]

/-- The finite mixed row transition kernels compose on every admissible
Figure 4 contour, by Proposition 4.4 and cancellation of the h ratios. -/
theorem discrete_rowTransition_compose {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a) {h r s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (x y : W n) :
    compose (rowTransition a C (discreteSymbol steps r s))
      (rowTransition a C (discreteSymbol steps s t)) x y =
      rowTransition a C (discreteSymbol steps r t) x y := by
  obtain ⟨R, D, J, ρ, hR, hD, hgeom, hDJ, hr, hr', hdist⟩ := exists_discrete_spectral_contours a steps hsteps h
  have he (v w : ℕ) (hw : w ≤ h) : rowTransition a C (discreteSymbol steps v w) (N := n) =
      rowTransition a D (discreteSymbol steps v w) := by
    funext u z
    unfold rowTransition rowMinor
    simp only [toeplitz_discreteSymbol_contour_eq hCI hDJ hw]
  rw [he r s (hst.trans ht), he s t ht, he r t ht]
  have hsymbol : (fun z => discreteSymbol steps r s z * discreteSymbol steps s t z) =
      discreteSymbol steps r t := funext (discreteSymbol_mul steps hrs hst)
  have hcb := proposition44 hR hD
    (discreteSymbol_differentiable_of_prefix hsteps (s := r) hgeom (hst.trans ht))
    (discreteSymbol_differentiable_of_prefix hsteps (s := s) hgeom ht) x y
  rw [hsymbol] at hcb
  have hterm (z : W n) : rowTransition a D (discreteSymbol steps r s) x z *
      rowTransition a D (discreteSymbol steps s t) z y =
      (derivativeDet a y / derivativeDet a x) *
        (rowMinor a D (discreteSymbol steps r s) x z * rowMinor a D (discreteSymbol steps s t) z y) := by
    unfold rowTransition
    field_simp [derivativeDet_ne_zero a x, derivativeDet_ne_zero a z]
  unfold compose
  simp_rw [hterm, tsum_mul_left]
  exact congrArg (fun z : ℂ => derivativeDet a y / derivativeDet a x * z) hcb

end InhomogeneousModels
