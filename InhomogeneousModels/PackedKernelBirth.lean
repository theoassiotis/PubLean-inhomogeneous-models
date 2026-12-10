module

public import InhomogeneousModels.ContinuousArrayProcess
public import InhomogeneousModels.MeromorphicContour
public import InhomogeneousModels.ScalarDeformation
public import InhomogeneousModels.ScalarDiscrete
public import InhomogeneousModels.ScalarBirthContour
public import InhomogeneousModels.ScalarCircle

@[expose] public section

open Set MeasureTheory Metric
open scoped BigOperators NNReal

noncomputable section

namespace InhomogeneousModels

private theorem inverseProduct_zero (k : ℕ) (z : ℂ) :
    inverseProduct (List.replicate k 0) z = (z ^ k)⁻¹ := by
  simp [inverseProduct, inv_pow]

theorem Contour.integral_div_pow_eq_of_entire (C D : Contour)
    (hC : (0 : ℂ) ∈ C.inside) (hD : (0 : ℂ) ∈ D.inside) (k : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => f z / z ^ k) = D.integral (fun z => f z / z ^ k) := by
  simp_rw [div_eq_mul_inv, ← inverseProduct_zero]
  exact C.integral_mul_inverseProduct_eq_of_entire D _ (fun z hz => by
    have hz' : z = 0 := (List.eq_of_mem_replicate hz)
    exact hz' ▸ ⟨hC.1, hD.1⟩) (fun z hz => by
    have hz' : z = 0 := (List.eq_of_mem_replicate hz)
    exact hz' ▸ hC.2.trans hD.2.symm) hf

theorem Contour.integral_div_rate_pow_eq_of_entire (C D : Contour) (a : Rates)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (h0C : (0 : ℂ) ∈ C.inside) (h0D : (0 : ℂ) ∈ D.inside) (n k : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => f z / (p a n z * z ^ k)) =
      D.integral (fun z => f z / (p a n z * z ^ k)) := by
  let c : ℂ := ∏ j ∈ Finset.range n, -(a.atSite j : ℂ)
  let nodes := ratePoles a n ++ List.replicate k 0
  have hp (z : ℂ) : f z / (p a n z * z ^ k) = c * (f z * inverseProduct nodes z) := by
    unfold c nodes
    rw [div_eq_mul_inv, mul_inv_rev, p_inv_eq_inverseProduct, inverseProduct_append,
      inverseProduct_zero]
    ring
  simp_rw [hp, Contour.integral_const_mul]
  congr 1
  have hinside (z : ℂ) (hz : z ∈ nodes) : z ∈ C.inside ∧ z ∈ D.inside := by
    rcases List.mem_append.mp hz with h | h
    · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
      exact ⟨hC j, hD j⟩
    · have he : z = 0 := List.eq_of_mem_replicate h
      subst z
      exact ⟨h0C, h0D⟩
  exact C.integral_mul_inverseProduct_eq_of_entire D nodes
    (fun z hz => ⟨(hinside z hz).1.1, (hinside z hz).2.1⟩)
    (fun z hz => (hinside z hz).1.2.trans (hinside z hz).2.2.symm) hf

private theorem Contour.integral_div_sub_eq_zero_of_entire (C : Contour) {w : ℂ}
    (hw : w ∈ C.outside) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    C.integral (fun u => g u / (w - u)) = 0 := by
  have hds := (Complex.differentiableOn_dslope (f := g) (s := Set.univ) (c := w)
    Filter.univ_mem).2 hg.differentiableOn
  have hsub : ContinuousOn (fun u => (u - w)⁻¹) C.trace := by
    have hc : ContinuousOn (fun u : ℂ => u - w) C.trace := continuousOn_id.sub continuousOn_const
    apply hc.inv₀
    intro u hu
    exact sub_ne_zero.mpr fun h => hw.1 (h ▸ hu)
  calc
    _ = C.integral (fun u => -dslope g w u + (-g w) * (u - w)⁻¹) := by
      apply C.integral_congr
      intro u hu
      have hne : u ≠ w := fun h => hw.1 (h ▸ hu)
      simp only [dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv,
        show w - u = -(u - w) by ring, inv_neg]
      ring
    _ = 0 := by
      rw [C.integral_add (f := fun u => -dslope g w u) (g := fun u => (-g w) * (u - w)⁻¹)
        ((hds.continuousOn.mono (subset_univ _)).neg)
        (continuousOn_const.mul hsub), C.integral_const_mul, C.integral_inv_sub, hw.2,
        mul_zero, add_zero]
      exact C.integral_eq_zero_of_differentiableOn convex_univ isOpen_univ (subset_univ _) hds.neg

theorem nested_outer_trace_outside {C I : Contour}
    (hnest : I.trace ∪ I.inside ⊆ C.inside) {w : ℂ} (hw : w ∈ C.trace) :
    w ∈ I.outside := by
  have ht : w ∉ I.trace := fun h => (hnest (Or.inl h)).1 hw
  refine ⟨ht, ?_⟩
  rcases I.positive w ht with h | h
  · exact h
  · exact ((hnest (Or.inr ⟨ht, h⟩)).1 hw).elim

/-- Finite geometric sum in the proof of Theorem 2.9. The term
with no pole at zero has zero inner integral. -/
theorem Contour.inner_integral_separate (C : Contour) {w : ℂ} (hw : w ∉ C.trace)
    (hw0 : w ≠ 0) (h0 : (0 : ℂ) ∈ C.inside) {g : ℂ → ℂ}
    (hgC : ContinuousOn g C.trace) (hbase : C.integral (fun u => g u / (w - u)) = 0)
    (m : ℕ) :
    C.integral (fun u => g u / u ^ m / (w - u)) =
      ∑ j ∈ Finset.range m, (w ^ (m - j))⁻¹ * C.integral (fun u => g u / u ^ (j + 1)) := by
  have hu0 (u : ℂ) (hu : u ∈ C.trace) : u ≠ 0 := fun h => h0.1 (h ▸ hu)
  have hwu (u : ℂ) (hu : u ∈ C.trace) : w - u ≠ 0 :=
    sub_ne_zero.mpr fun h => hw (h.symm ▸ hu)
  have hcont (k : ℕ) : ContinuousOn (fun u => g u / u ^ k) C.trace :=
    hgC.div (continuousOn_id.pow _) (fun u hu => pow_ne_zero _ (hu0 u hu))
  have hbound (k : ℕ) : ContinuousOn (fun u => g u / u ^ k / (w - u)) C.trace :=
    (hcont k).div (continuousOn_const.sub continuousOn_id) hwu
  induction m with
  | zero =>
    simp only [pow_zero, div_one, Finset.range_zero, Finset.sum_empty]
    exact hbase
  | succ m ih =>
    have hsplit : EqOn (fun u => g u / u ^ (m + 1) / (w - u))
        (fun u => w⁻¹ * (g u / u ^ m / (w - u)) + w⁻¹ * (g u / u ^ (m + 1))) C.trace := by
      intro u hu
      simp only
      rw [pow_succ]
      field_simp [hw0, hu0 u hu, hwu u hu, pow_ne_zero _ (hu0 u hu)]
      ring
    rw [C.integral_congr hsplit,
      C.integral_add ((hbound m).const_mul w⁻¹) ((hcont (m + 1)).const_mul w⁻¹),
      C.integral_const_mul, C.integral_const_mul, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [show m + 1 - j = (m - j) + 1 by have := Finset.mem_range.mp hj; omega,
        pow_succ, mul_inv_rev, mul_assoc]
    · simp

theorem Contour.nested_integral_separate (C I : Contour)
    (h0 : (0 : ℂ) ∈ C.inside) (h0I : (0 : ℂ) ∈ I.inside)
    (hCI : I.trace ∪ I.inside ⊆ C.inside) {f g : ℂ → ℂ}
    (hf : ContinuousOn f C.trace) (hg : ContinuousOn g I.trace)
    (hbase : ∀ w ∈ C.trace, I.integral (fun u => g u / (w - u)) = 0) (m : ℕ) :
    C.integral (fun w => f w * I.integral (fun u => g u / u ^ m / (w - u))) =
      ∑ j ∈ Finset.range m, I.integral (fun u => g u / u ^ (j + 1)) *
        C.integral (fun w => f w / w ^ (m - j)) := by
  let c : ℕ → ℂ := fun j => I.integral (fun u => g u / u ^ (j + 1))
  let F : ℕ → ℂ → ℂ := fun j w => f w / w ^ (m - j)
  have hcont (j : ℕ) : ContinuousOn (F j) C.trace :=
    hf.div (continuousOn_id.pow _) (fun _ hw => pow_ne_zero _ (fun he => h0.1 (he ▸ hw)))
  have hsep : EqOn (fun w => f w * I.integral (fun u => g u / u ^ m / (w - u)))
      (fun w => ∑ j ∈ Finset.range m, c j * F j w) C.trace := by
    intro w hw
    simp only
    rw [I.inner_integral_separate (nested_outer_trace_outside hCI hw).1
      (fun he => h0.1 (he ▸ hw)) h0I hg (hbase w hw), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F, c]
    rw [div_eq_mul_inv]
    ring
  rw [C.integral_congr hsep,
    C.integral_finset_sum _ _ (fun j _ => (hcont j).const_mul (c j))]
  simp_rw [C.integral_const_mul]
  rfl

private theorem nested_rate_integral_separate (a : Rates) (C I : Contour)
    (hrates : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (h0 : (0 : ℂ) ∈ C.inside)
    (h0I : (0 : ℂ) ∈ I.inside) (hCI : I.trace ∪ I.inside ⊆ C.inside)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n m : ℕ) :
    C.integral (fun w => (f w / p a n w) *
      I.integral (fun u => g u / u ^ m / (w - u))) =
      ∑ j ∈ Finset.range m, I.integral (fun u => g u / u ^ (j + 1)) *
        C.integral (fun w => f w / (p a n w * w ^ (m - j))) := by
  have hc : ContinuousOn (fun w => f w / p a n w) C.trace :=
    hf.continuous.continuousOn.div (differentiable_p a n).continuous.continuousOn
      (fun w hw => p_ne_zero_of_ne_rates a n (fun k _ he => (hrates k).1 (he ▸ hw)))
  rw [C.nested_integral_separate I h0 h0I hCI hc hg.continuous.continuousOn
    (fun w hw => I.integral_div_sub_eq_zero_of_entire (nested_outer_trace_outside hCI hw) hg) m]
  simp only [div_div]

private theorem birthSymbol_inv (t : ℝ) (u : ℂ) :
    (birthSymbol t u)⁻¹ = birthSymbol (-t) u := by
  simp only [birthSymbol, Complex.ofReal_neg, neg_neg, ← Complex.exp_neg]
  ring_nf

private theorem packedKernel_birth_double (a : Rates) (C I : Contour) (t : ℝ)
    (x y n m : ℕ) :
    C.integral (fun w => I.integral (fun u =>
      (p a y u * birthSymbol t w) / (p a (x + 1) w * birthSymbol t u) *
      (w ^ n / u ^ m) / (w - u))) =
    C.integral (fun w => (birthSymbol t w * w ^ n / p a (x + 1) w) *
      I.integral (fun u => (p a y u * birthSymbol (-t) u) / u ^ m / (w - u))) := by
  apply congrArg C.integral
  funext w
  rw [← I.integral_const_mul]
  congr 1
  funext u
  simp only [div_eq_mul_inv, mul_inv_rev, birthSymbol_inv]
  ring

/-- All Figure 4 contours give the same pure-birth specialization of
equation (10), by the finite geometric sum and pole winding numbers. -/
theorem packedKernel_birth_contour_eq {a : Rates} {C I D J : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (hDJ : CorrelationContours a D J ∅ ∅)
    (t : ℝ) (q r : ArraySite) :
    packedKernel a C I (birthSymbol t) q r = packedKernel a D J (birthSymbol t) q r := by
  obtain ⟨haC, h0C, h0I, hnCI, -, -⟩ := hCI
  obtain ⟨haD, h0D, h0J, hnDJ, -, -⟩ := hDJ
  unfold packedKernel
  dsimp
  have hprop := C.integral_div_rate_pow_eq_of_entire D a haC haD h0C h0D
    (q.2 + 1) (r.1.val - q.1.val) (differentiable_p a r.2)
  rw [hprop, packedKernel_birth_double, packedKernel_birth_double]
  have hF : Differentiable ℂ (fun w => birthSymbol t w * w ^ q.1.val) :=
    (differentiable_birthSymbol t).mul (differentiable_id.pow _)
  have hG : Differentiable ℂ (fun u => p a r.2 u * birthSymbol (-t) u) :=
    (differentiable_p a r.2).mul (differentiable_birthSymbol (-t))
  rw [nested_rate_integral_separate a C I haC h0C h0I hnCI hF hG,
    nested_rate_integral_separate a D J haD h0D h0J hnDJ hF hG]
  simp_rw [I.integral_div_pow_eq_of_entire J h0I h0J _ hG,
    C.integral_div_rate_pow_eq_of_entire D a haC haD h0C h0D _ _ hF]

/-- The order, levels and sites are the same on both sides of the adapter. -/
def packedDetPoint : ArraySite ≃ DetStructures.Point := Equiv.refl _

theorem detContour_eq_circle (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) :
    DetStructures.contour R f = (circleContour 0 R hR).integral f := by
  rw [circleContour_integral, DetStructures.contour, twoPiI, div_eq_mul_inv, mul_comm]

theorem detP_eq (a : Rates) (x : ℕ) (z : ℂ) :
    DetStructures.p a.toDetEnvironment x z = p a x z := by
  simp only [DetStructures.p, Rates.toDetEnvironment, p, sub_div]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [div_self (a.atSite_ne_zero j)]

theorem detPsi_eq (a : Rates) (x : ℕ) (z : ℂ) :
    DetStructures.psi a.toDetEnvironment x z = (p a (x + 1) z)⁻¹ := by
  rw [← detP_eq]
  simp [DetStructures.psi, DetStructures.p, inv_div]

theorem correlationContours_zero_circles (a : Rates) {R r : ℝ}
    (hR : a.upper < R) (hr : 0 < r) (hrR : r < R) :
    CorrelationContours a (circleContour 0 R ((a.atSite_pos 0).trans_le
      (a.le_upper 0) |>.trans hR)) (circleContour 0 r hr) ∅ ∅ := by
  have hR0 := ((a.atSite_pos 0).trans_le (a.le_upper 0)).trans hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [circleContour_inside, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (a.atSite_pos k)]
    exact (a.le_upper k).trans_lt hR
  · rw [circleContour_inside]
    exact mem_ball_self hR0
  · rw [circleContour_inside]
    exact mem_ball_self hr
  · intro z hz
    simp only [mem_union, circleContour_trace, circleContour_inside, mem_ball, mem_sphere] at hz ⊢
    rcases hz with h | h
    · exact h.trans_lt hrR
    · exact h.trans hrR
  · simp
  · simp

private theorem detKernel_birth_double (a : Rates) (t : ℝ) (C I : Contour)
    (h0C : (0 : ℂ) ∈ C.inside) (h0I : (0 : ℂ) ∈ I.inside)
    (hCI : I.trace ∪ I.inside ⊆ C.inside) (x y n m : ℕ) :
    C.integral (fun w => I.integral (fun u =>
      (p a (x + 1) w)⁻¹ * p a y u * Complex.exp (-(t : ℂ) * (w - u)) *
      w ^ ((n : ℤ) - (m : ℤ)) / u ^ m * (w ^ m - u ^ m) / (w - u))) =
    C.integral (fun w => (birthSymbol t w * w ^ n / p a (x + 1) w) *
      I.integral (fun u => (p a y u * birthSymbol (-t) u) / u ^ m / (w - u))) := by
  let G : ℂ → ℂ := fun u => p a y u * birthSymbol (-t) u
  have hG : Differentiable ℂ G := (differentiable_p a y).mul (differentiable_birthSymbol (-t))
  apply C.integral_congr
  intro w hw
  have hw0 : w ≠ 0 := fun h => h0C.1 (h ▸ hw)
  have hwi : w ∈ I.outside := nested_outer_trace_outside hCI hw
  let f₁ : ℂ → ℂ := fun u => G u / u ^ m / (w - u)
  let f₂ : ℂ → ℂ := fun u => G u / (w - u)
  let c₁ := birthSymbol t w * w ^ n / p a (x + 1) w
  let c₂ := c₁ / w ^ m
  have hn (u : ℂ) (hu : u ∈ I.trace) : u ≠ 0 := fun he => h0I.1 (he ▸ hu)
  have hwu (u : ℂ) (hu : u ∈ I.trace) : w - u ≠ 0 :=
    sub_ne_zero.mpr (fun he => hwi.1 (he.symm ▸ hu))
  have hcont₂ : ContinuousOn f₂ I.trace :=
    hG.continuous.continuousOn.div (continuousOn_const.sub continuousOn_id) hwu
  have hcont₁ : ContinuousOn f₁ I.trace :=
    (hG.continuous.continuousOn.div (continuousOn_id.pow _)
      (fun u hu => pow_ne_zero _ (hn u hu))).div
      (continuousOn_const.sub continuousOn_id) hwu
  have hEq : EqOn (fun u =>
      (p a (x + 1) w)⁻¹ * p a y u * Complex.exp (-(t : ℂ) * (w - u)) *
      w ^ ((n : ℤ) - (m : ℤ)) / u ^ m * (w ^ m - u ^ m) / (w - u))
      (fun u => c₁ * f₁ u - c₂ * f₂ u) I.trace := by
    intro u hu
    have hexp : Complex.exp (-(t : ℂ) * (w - u)) = birthSymbol t w * birthSymbol (-t) u := by
      rw [birthSymbol, birthSymbol, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_neg, neg_neg]
      ring
    dsimp [c₁, c₂, f₁, f₂, G]
    rw [hexp, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
    simp only [div_eq_mul_inv]
    have hwp : (w ^ m)⁻¹ * w ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ hw0)
    have hup : (u ^ m)⁻¹ * u ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ (hn u hu))
    calc
      _ = birthSymbol t w * w ^ n * (p a (x + 1) w)⁻¹ *
          (p a y u * birthSymbol (-t) u) * (w-u)⁻¹ *
          (((w ^ m)⁻¹ * w ^ m) * (u ^ m)⁻¹ - (w ^ m)⁻¹ * ((u ^ m)⁻¹ * u ^ m)) := by ring
      _ = _ := by rw [hwp, hup]; ring
  change I.integral (fun u =>
      (p a (x + 1) w)⁻¹ * p a y u * Complex.exp (-(t : ℂ) * (w - u)) *
      w ^ ((n : ℤ) - (m : ℤ)) / u ^ m * (w ^ m - u ^ m) / (w - u)) =
    c₁ * I.integral f₁
  rw [I.integral_congr hEq, I.integral_sub (hcont₁.const_mul c₁) (hcont₂.const_mul c₂),
    I.integral_const_mul, I.integral_const_mul, I.integral_div_sub_eq_zero_of_entire hwi hG,
    mul_zero, sub_zero]

/-- The pure-birth contour kernel uses a finite
geometric sum. Its holomorphic remainder is removed here, giving precisely
the corrected equation (10) on the original circles. -/
theorem packedKernel_birth_eq_detKernel_circles (a : Rates) (t R r : ℝ)
    (hR : a.upper < R) (hr : 0 < r) (hrR : r < R) (q s : ArraySite) :
    packedKernel a (circleContour 0 R ((a.atSite_pos 0).trans_le
      (a.le_upper 0) |>.trans hR)) (circleContour 0 r hr) (birthSymbol t) q s =
      DetStructures.kernel a.toDetEnvironment t R r (packedDetPoint q) (packedDetPoint s) := by
  let C := circleContour 0 R (((a.atSite_pos 0).trans_le (a.le_upper 0)).trans hR)
  let I := circleContour 0 r hr
  have ⟨_, h0C, h0I, hCI, _, _⟩ := correlationContours_zero_circles a hR hr hrR
  change packedKernel a C I (birthSymbol t) q s = _
  unfold packedKernel DetStructures.kernel
  simp only [packedDetPoint]
  have hC (f : ℂ → ℂ) : DetStructures.contour R f = C.integral f := detContour_eq_circle _ _ _
  have hI (f : ℂ → ℂ) : DetStructures.contour r f = I.integral f := detContour_eq_circle _ _ _
  simp_rw [hC, hI]
  change
    (if q.1.val < s.1.val then _ else _) - _ =
      (a.atSite q.2 : ℂ)⁻¹ * (if q.1.val < s.1.val then _ else _) - _
  simp_rw [detPsi_eq a, detP_eq a]
  rw [packedKernel_birth_double, detKernel_birth_double a t C I h0C h0I hCI]
  let b := (a.atSite q.2 : ℂ)⁻¹ * C.integral (fun w =>
    birthSymbol t w * w ^ q.1.val / p a (q.2 + 1) w *
      I.integral (fun u => p a s.2 u * birthSymbol (-t) u / u ^ s.1.val / (w - u)))
  change (if q.1.val < s.1.val then (a.atSite q.2 : ℂ)⁻¹ *
      C.integral (fun w => p a s.2 w / (p a (q.2 + 1) w * w ^ (s.1.val - q.1.val)))
      else 0) - b = (a.atSite q.2 : ℂ)⁻¹ * (if q.1.val < s.1.val then
      C.integral (fun w => (p a (q.2 + 1) w)⁻¹ * p a s.2 w / w ^ (s.1.val - q.1.val))
      else 0) - b
  have hprop : C.integral (fun w => p a s.2 w / (p a (q.2 + 1) w * w ^ (s.1.val - q.1.val))) =
      C.integral (fun w => (p a (q.2 + 1) w)⁻¹ * p a s.2 w / w ^ (s.1.val - q.1.val)) := by
    apply congrArg C.integral
    funext w
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  by_cases h : q.1.val < s.1.val <;> simp [h, hprop]

end InhomogeneousModels
