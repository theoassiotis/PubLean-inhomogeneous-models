module

public import InhomogeneousModels.ScalarComposition
public import InhomogeneousModels.ScalarEstimates
public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.PackedKernelBirth
public import InhomogeneousModels.ContinuousTopProcess
public import InhomogeneousModels.PackedContourDeformation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
namespace InhomogeneousModels

/-- The zero-based forward endpoint from Section 7, for continuous symbols. -/
def rowPhi (a : Rates) (C : Contour) (t : ℝ) (i x : ℕ) : ℂ :=
  toeplitz a C (fun w => w ^ i * birthSymbol t w) 0 x

/-- The zero-based backward endpoint from Section 7, for continuous symbols. -/
def rowPsi (a : Rates) (I : Contour) (t : ℝ) (j x : ℕ) : ℂ :=
  I.integral (fun u => p a x u * birthSymbol (-t) u / u ^ (j + 1))

                                                                                    
theorem Contour.integral_div_pow_eq_iteratedDeriv (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (j : ℕ) :
    I.integral (fun u => f u / u ^ (j + 1)) = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
  let D := circleContour 0 1 (by norm_num)
  have hD : (0 : ℂ) ∈ D.inside := by rw [circleContour_inside]; exact Metric.mem_ball_self (by norm_num)
  rw [I.integral_div_pow_eq_of_entire D hI hD _ hf, circleContour_integral]
  have h := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (f := f) (c := 0) (R := 1) (s := (∅ : Set ℂ)) (by norm_num) j countable_empty
    hf.continuous.continuousOn (fun z _ => hf z)
  have heq : (fun z : ℂ => (1 / (z - 0) ^ (j + 1)) • f z) =
      (fun z => f z / z ^ (j + 1)) := by funext z; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq] at h
  rw [h]
  simp only [smul_eq_mul]
  change (twoPiI / (j.factorial : ℂ) * iteratedDeriv j f 0) / twoPiI = _
  field_simp [twoPiI_ne_zero]

/-- The backward endpoint is the exact Taylor coefficient of `p_x(u) exp(tu)`.
This finite convolution is the triangular endpoint matrix in Section 7. -/
theorem rowPsi_eq_taylor_coeff (a : Rates) (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (t : ℝ) (j x : ℕ) :
    rowPsi a I t j x = ∑ k ∈ Finset.range (j + 1),
      (ratePolynomial a x).coeff k * ((t : ℂ) ^ (j - k) / ((j - k).factorial : ℂ)) := by
  have hsymbol : birthSymbol (-t) = fun u : ℂ => Complex.exp ((t : ℂ) * u) := by
    funext u
    simp only [birthSymbol, Complex.ofReal_neg, neg_neg]
  have hF : Differentiable ℂ (fun u => p a x u * birthSymbol (-t) u) :=
    (differentiable_p a x).mul (differentiable_birthSymbol (-t))
  rw [rowPsi, I.integral_div_pow_eq_iteratedDeriv hI hF]
  rw [iteratedDeriv_fun_mul (differentiable_p a x).contDiff.contDiffAt
    (differentiable_birthSymbol (-t)).contDiff.contDiffAt]
  simp_rw [iteratedDeriv_p_zero, hsymbol, iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hchoose : (j.choose k : ℂ) * (k.factorial : ℂ) * ((j - k).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hjfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hkfac : ((j - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (j - k).factorial_ne_zero
  field_simp
  linear_combination (ratePolynomial a x).coeff k * (t : ℂ) ^ (j - k) * hchoose

theorem rowPsi_contour_eq (a : Rates) (I J : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (hJ : (0 : ℂ) ∈ J.inside) (t : ℝ) (j x : ℕ) : rowPsi a I t j x = rowPsi a J t j x := by
  unfold rowPsi
  exact I.integral_div_pow_eq_of_entire J hI hJ _
    ((differentiable_p a x).mul (differentiable_birthSymbol (-t)))

/-- Forward propagation of the Section 7 endpoint, including actual summability. -/
theorem rowPhi_forward_hasSum {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (s t : ℝ) (i y : ℕ) :
    HasSum (fun x => rowPhi a C s i x * toeplitz a C (birthSymbol (t - s)) x y)
      (rowPhi a C t i y) := by
  have hf : DifferentiableOn ℂ (fun w : ℂ => w ^ i * birthSymbol s w) (halfPlane R) :=
    (differentiable_id.pow i).differentiableOn.mul (differentiable_birthSymbol s).differentiableOn
  have hg := (differentiable_birthSymbol (t - s)).differentiableOn (s := halfPlane R)
  have heq := lemma34 a R C hR hC _ _ hf hg 0 y
  have hsymbol : (fun z : ℂ => (z ^ i * birthSymbol s z) * birthSymbol (t - s) z) =
      (fun z : ℂ => z ^ i * birthSymbol t z) := by
    funext z
    simp only [birthSymbol]
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [hsymbol] at heq
  have hs : Summable (fun x => rowPhi a C s i x * toeplitz a C (birthSymbol (t - s)) x y) := by
    apply summable_of_ne_finset_zero (s := Finset.range (y + 1))
    intro x hx
    have hyx : y < x := by simp only [Finset.mem_range, not_lt] at hx; omega
    rw [toeplitz_eq_zero_of_lt hC hg hyx, mul_zero]
  exact hs.hasSum_iff.mpr heq

/-- Termwise integration of the Newton expansion, with absolute convergence.
The geometric remainder supplies a summable bound after multiplying by any
continuous function on the inner contour. -/
theorem newton_integral_hasSum {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    (hI : I.trace ⊆ C.inside) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (g : ℂ → ℂ) (hg : ContinuousOn g I.trace) :
    Summable (fun n => ‖toeplitz a C f 0 n * I.integral (fun u => p a n u * g u)‖) ∧
      HasSum (fun n => toeplitz a C f 0 n * I.integral (fun u => p a n u * g u))
        (I.integral (fun u => f u * g u)) := by
  obtain ⟨K, hK, hrem⟩ := newton_remainder_bound hC hf I.isCompact_trace hI hr hdist
  obtain ⟨B₀, hB₀⟩ := I.isCompact_trace.exists_bound_of_continuousOn hg
  let B := max B₀ 0
  let L := (∫ t in 0..1, ‖deriv I.curve t‖) / ‖twoPiI‖
  have hB : 0 ≤ B := le_max_right _ _
  have hL : 0 ≤ L := div_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => norm_nonneg _)) (norm_nonneg _)
  have hgb (u : ℂ) (hu : u ∈ I.trace) : ‖g u‖ ≤ B := (hB₀ u hu).trans (le_max_left _ _)
  have hcont (n : ℕ) : ContinuousOn (fun u => p a n u * g u) I.trace :=
    (differentiable_p a n).continuous.continuousOn.mul hg
  have hpartial (n : ℕ) : ContinuousOn (newtonPartial a C f n) I.trace :=
    continuousOn_finsetSum _ (fun k hk =>
      (differentiable_p a k).continuous.continuousOn.mul continuousOn_const)
  have hfc : ContinuousOn f I.trace := hf.continuousOn.mono (fun u hu => hC.1 (Or.inr (hI hu)))
  have hterm (n : ℕ) (u : ℂ) (hu : u ∈ I.trace) :
      ‖p a n u * toeplitz a C f 0 n‖ ≤ (K + K * r) * r ^ n := by
    have heq : p a n u * toeplitz a C f 0 n =
        (f u - newtonPartial a C f n u) - (f u - newtonPartial a C f (n + 1) u) := by
      simp only [newtonPartial, Finset.sum_range_succ]
      ring
    calc
      _ ≤ K * r ^ n + K * r ^ (n + 1) := by
        rw [heq]
        exact (norm_sub_le _ _).trans (add_le_add (hrem n u hu) (hrem (n + 1) u hu))
      _ = _ := by rw [pow_succ]; ring
  have hIterm (n : ℕ) : toeplitz a C f 0 n * I.integral (fun u => p a n u * g u) =
      I.integral (fun u => (p a n u * toeplitz a C f 0 n) * g u) := by
    rw [← I.integral_const_mul]
    apply I.integral_congr
    intro u hu
    ring
  have hnorm : Summable (fun n => ‖toeplitz a C f 0 n * I.integral (fun u => p a n u * g u)‖) := by
    apply ((summable_geometric_of_lt_one hr hr').mul_left (L * (K + K * r) * B)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro n
    rw [hIterm, show L * (K + K * r) * B * r ^ n = L * (((K + K * r) * r ^ n) * B) by ring]
    apply I.norm_integral_le
    intro u hu
    rw [norm_mul]
    exact mul_le_mul (hterm n u hu) (hgb u hu) (norm_nonneg _)
      (mul_nonneg (add_nonneg hK (mul_nonneg hK hr)) (pow_nonneg hr _))
  refine ⟨hnorm, (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr ?_⟩
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n,
      toeplitz a C f 0 k * I.integral (fun u => p a k u * g u)) =
      I.integral (fun u => newtonPartial a C f n u * g u) := by
    simp_rw [hIterm]
    rw [← I.integral_finset_sum (Finset.range n)
      (fun k u => (p a k u * toeplitz a C f 0 k) * g u) (fun k hk =>
      ((differentiable_p a k).continuous.continuousOn.mul continuousOn_const).mul hg)]
    apply I.integral_congr
    intro u hu
    simp only [newtonPartial, Finset.sum_mul]
  have hlim : Tendsto (fun n : ℕ => (L * K * B) * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (L * K * B)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  rw [hsum, dist_comm, dist_eq_norm, ← I.integral_sub
    (f := fun u => f u * g u) (g := fun u => newtonPartial a C f n u * g u)
    (hfc.mul hg) ((hpartial n).mul hg)]
  have hb : ‖I.integral (fun u => f u * g u - newtonPartial a C f n u * g u)‖ ≤
      (L * K * B) * r ^ n := by
    rw [show (L * K * B) * r ^ n = L * ((K * r ^ n) * B) by ring]
    apply I.norm_integral_le
    intro u hu
    rw [← sub_mul, norm_mul]
    exact mul_le_mul (hrem n u hu) (hgb u hu) (norm_nonneg _) (mul_nonneg hK (pow_nonneg hr _))
  exact hb.trans_lt hn

theorem birthSymbol_mul (s t : ℝ) (z : ℂ) :
    birthSymbol s z * birthSymbol t z = birthSymbol (s + t) z := by
  simp only [birthSymbol, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem rowPsi_weight_continuous (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    (t : ℝ) (j : ℕ) : ContinuousOn (fun u => birthSymbol (-t) u / u ^ (j + 1)) I.trace :=
  (continuous_birthSymbol (-t)).continuousOn.div (continuousOn_id.pow _)
    (fun _u hu => pow_ne_zero _ (fun h => hI.1 (h ▸ hu)))

private theorem rowPsi_weight_integral (a : Rates) (I : Contour) (t : ℝ) (j n : ℕ) :
    I.integral (fun u => p a n u * (birthSymbol (-t) u / u ^ (j + 1))) = rowPsi a I t j n := by
  unfold rowPsi
  apply I.integral_congr
  intro u hu
  ring

/-- The actual absolutely convergent pairing on ratio-controlled nested contours. -/
theorem row_biorthogonal_hasSum_of_ratio {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) (hI0 : (0 : ℂ) ∈ I.inside) (hI : I.trace ⊆ C.inside)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (t : ℝ) (i j : ℕ) :
    Summable (fun x => ‖rowPhi a C t i x * rowPsi a I t j x‖) ∧
      HasSum (fun x => rowPhi a C t i x * rowPsi a I t j x) (delta i j : ℂ) := by
  have hf : DifferentiableOn ℂ (fun u : ℂ => u ^ i * birthSymbol t u) (halfPlane R) :=
    (differentiable_id.pow i).differentiableOn.mul (differentiable_birthSymbol t).differentiableOn
  have h := newton_integral_hasSum hC hf hI hr hr' hdist
    (fun u => birthSymbol (-t) u / u ^ (j + 1)) (rowPsi_weight_continuous I hI0 t j)
  simp_rw [rowPsi_weight_integral] at h
  have hprod (u : ℂ) : (u ^ i * birthSymbol t u) * (birthSymbol (-t) u / u ^ (j + 1)) =
      u ^ i / u ^ (j + 1) := by
    rw [show (u ^ i * birthSymbol t u) * (birthSymbol (-t) u / u ^ (j + 1)) =
      u ^ i * (birthSymbol t u * birthSymbol (-t) u) / u ^ (j + 1) by ring,
      birthSymbol_mul, add_neg_cancel]
    simp [birthSymbol]
  simp_rw [hprod] at h
  have hres : I.integral (fun u : ℂ => u ^ i / u ^ (j + 1)) = (delta i j : ℂ) := by
    have hpow : Differentiable ℂ (fun u : ℂ => u ^ i) := differentiable_id.pow i
    rw [I.integral_div_pow_eq_iteratedDeriv hI0 hpow, iteratedDeriv_fun_pow_zero]
    by_cases hij : i = j
    · subst j
      simp [delta, Nat.factorial_ne_zero]
    · simp [delta, hij, Ne.symm hij]
  rw [hres] at h
  exact h

/-- Backward endpoint propagation, with the series justified by a uniform
Newton remainder on the inner contour. -/
theorem rowPsi_backward_hasSum_of_ratio {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) (hI0 : (0 : ℂ) ∈ I.inside) (hI : I.trace ⊆ C.inside)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (s t : ℝ) (j x : ℕ) :
    Summable (fun y => ‖toeplitz a C (birthSymbol (t - s)) x y * rowPsi a I t j y‖) ∧
      HasSum (fun y => toeplitz a C (birthSymbol (t - s)) x y * rowPsi a I t j y)
        (rowPsi a I s j x) := by
  have hf : DifferentiableOn ℂ (fun u => p a x u * birthSymbol (t - s) u) (halfPlane R) :=
    (differentiable_p a x).differentiableOn.mul (differentiable_birthSymbol (t - s)).differentiableOn
  have h := newton_integral_hasSum hC hf hI hr hr' hdist
    (fun u => birthSymbol (-t) u / u ^ (j + 1)) (rowPsi_weight_continuous I hI0 t j)
  simp_rw [toeplitz_mul_p_left, rowPsi_weight_integral] at h
  have hprod (u : ℂ) : (p a x u * birthSymbol (t - s) u) * (birthSymbol (-t) u / u ^ (j + 1)) =
      p a x u * birthSymbol (-s) u / u ^ (j + 1) := by
    rw [show (p a x u * birthSymbol (t - s) u) * (birthSymbol (-t) u / u ^ (j + 1)) =
      p a x u * (birthSymbol (t - s) u * birthSymbol (-t) u) / u ^ (j + 1) by ring,
      birthSymbol_mul, show t - s + -t = -s by ring]
  simp_rw [hprod] at h
  exact h

private theorem exists_spectral_contours (a : Rates) :
    ∃ (C I : Contour) (r : ℝ), RateContour a (a.spread + 1) C ∧
      (0 : ℂ) ∈ I.inside ∧ I.trace ⊆ C.inside ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  obtain ⟨C, ε, r, hε, hC, hU, hr, hr', hdist⟩ :=
    exists_newtonContour_near_zero a (a.spread + 1) (by linarith [a.spread_nonneg])
  let I := circleContour 0 (ε / 2) (by positivity)
  have hI : I.trace ⊆ Metric.closedBall (0 : ℂ) ε := by
    intro u hu
    rw [circleContour_trace, Metric.mem_sphere] at hu
    exact Metric.mem_closedBall.mpr (by linarith)
  refine ⟨C, I, r, hC, ?_, hI.trans hU, hr, hr', ?_⟩
  · rw [circleContour_inside]
    exact Metric.mem_ball_self (by positivity)
  · intro u hu w hw k
    exact hdist u (hI hu) w hw k

/-- Forward propagation on arbitrary rate-enclosing contours. -/
theorem rowPhi_forward_hasSum_of_rates_inside (a : Rates) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (s t : ℝ) (i y : ℕ) :
    HasSum (fun x => rowPhi a C s i x * toeplitz a C (birthSymbol (t - s)) x y)
      (rowPhi a C t i y) := by
  obtain ⟨D, I, r, hD, hI0, hI, hr, hr', hdist⟩ := exists_spectral_contours a
  have htoe (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x y : ℕ) :
      toeplitz a C f x y = toeplitz a D f x y :=
    toeplitz_contour_eq_of_entire_rates a C D hC hD.2 hf x y
  have hphi (v : ℝ) (x : ℕ) : rowPhi a C v i x = rowPhi a D v i x :=
    htoe _ ((differentiable_id.pow i).mul (differentiable_birthSymbol v)) 0 x
  simpa only [hphi, htoe _ (differentiable_birthSymbol (t - s))] using
    rowPhi_forward_hasSum (by linarith : a.spread < a.spread + 1) hD s t i y

/-- The Section 7 biorthogonality series on arbitrary contours permitted by Figure 4.
Absolute convergence and the exact pairing are both part of the conclusion. -/
theorem row_biorthogonal_hasSum (a : Rates) (C I : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI0 : (0 : ℂ) ∈ I.inside)
    (t : ℝ) (i j : ℕ) :
    Summable (fun x => ‖rowPhi a C t i x * rowPsi a I t j x‖) ∧
      HasSum (fun x => rowPhi a C t i x * rowPsi a I t j x) (delta i j : ℂ) := by
  obtain ⟨D, J, r, hD, hJ0, hJ, hr, hr', hdist⟩ := exists_spectral_contours a
  have hphi (x : ℕ) : rowPhi a C t i x = rowPhi a D t i x :=
    toeplitz_contour_eq_of_entire_rates a C D hC hD.2
      ((differentiable_id.pow i).mul (differentiable_birthSymbol t)) 0 x
  have hpsi (x : ℕ) : rowPsi a I t j x = rowPsi a J t j x :=
    rowPsi_contour_eq a I J hI0 hJ0 t j x
  simpa only [hphi, hpsi] using row_biorthogonal_hasSum_of_ratio hD hJ0 hJ hr hr' hdist t i j

/-- Backward propagation on arbitrary rate-enclosing outer contours and
arbitrary zero-enclosing inner contours; no ordering restriction on real times is needed. -/
theorem rowPsi_backward_hasSum (a : Rates) (C I : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI0 : (0 : ℂ) ∈ I.inside)
    (s t : ℝ) (j x : ℕ) :
    Summable (fun y => ‖toeplitz a C (birthSymbol (t - s)) x y * rowPsi a I t j y‖) ∧
      HasSum (fun y => toeplitz a C (birthSymbol (t - s)) x y * rowPsi a I t j y)
        (rowPsi a I s j x) := by
  obtain ⟨D, J, r, hD, hJ0, hJ, hr, hr', hdist⟩ := exists_spectral_contours a
  have htoe (y : ℕ) : toeplitz a C (birthSymbol (t - s)) x y =
      toeplitz a D (birthSymbol (t - s)) x y :=
    toeplitz_contour_eq_of_entire_rates a C D hC hD.2 (differentiable_birthSymbol (t - s)) x y
  have hpsi (v : ℝ) (y : ℕ) : rowPsi a I v j y = rowPsi a J v j y :=
    rowPsi_contour_eq a I J hI0 hJ0 v j y
  simpa only [htoe, hpsi] using rowPsi_backward_hasSum_of_ratio hD hJ0 hJ hr hr' hdist s t j x

end InhomogeneousModels
