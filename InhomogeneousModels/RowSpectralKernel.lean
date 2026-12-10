module

public import InhomogeneousModels.RowSpectral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
namespace InhomogeneousModels

private theorem spectral_outer_trace_outside {C I : Contour}
    (hCI : I.trace ∪ I.inside ⊆ C.inside) {w : ℂ} (hw : w ∈ C.trace) : w ∈ I.outside := by
  have htrace : w ∉ I.trace := fun h => (hCI (Or.inl h)).1 hw
  refine ⟨htrace, ?_⟩
  rcases I.positive w htrace with h | h
  · exact h
  · exact ((hCI (Or.inr ⟨htrace, h⟩)).1 hw).elim

private theorem spectral_inner_base (I : Contour) (hI : (0 : ℂ) ∈ I.inside)
    {w : ℂ} (hw : w ∈ I.outside) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    I.integral (fun u => g u / (w - u)) = 0 := by
  have h := I.integral_mul_inverseProduct_eq_zero_of_outside hI [w]
    (fun b hb => by
      have he : b = w := List.mem_singleton.mp hb
      simpa only [he] using hw)
    hg.neg
  convert h using 1
  apply congrArg I.integral
  funext u
  simp only [inverseProduct_cons, inverseProduct_nil, mul_one, Pi.neg_apply,
    show w - u = -(u - w) by ring, div_eq_mul_inv, inv_neg]
  ring

private theorem birthSymbol_inv_eq (t : ℝ) (u : ℂ) : (birthSymbol t u)⁻¹ = birthSymbol (-t) u := by
  simp only [birthSymbol, Complex.ofReal_neg, neg_neg, ← Complex.exp_neg]
  congr 1
  ring

private theorem rowPhi_eq_integral (a : Rates) (C : Contour) (t : ℝ) (j y : ℕ) :
    rowPhi a C t j y = -(a.atSite y : ℂ)⁻¹ *
      C.integral (fun w => birthSymbol t w * w ^ j / p a (y + 1) w) := by
  unfold rowPhi toeplitz
  congr 1
  apply C.integral_congr
  intro w hw
  simp only [p_zero, div_eq_mul_inv, one_mul]
  ring

/-- The finite-rank form of the continuous correlation kernel (13), obtained
by the finite geometric identity in the proof of Theorem 2.14. -/
theorem rowKernel_continuous_eq_spectral {a : Rates} {C I : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (N : ℕ) (s t : ℝ≥0) (x y : ℕ) :
    rowKernel a C I continuousSymbol N (s, x) (t, y) =
      -(if s < t then toeplitz a C (birthSymbol ((t : ℝ) - s)) x y else 0) +
        ∑ j : Fin N, rowPsi a I s j.val x * rowPhi a C t j.val y := by
  obtain ⟨hrates, h0C, h0I, hnest, -, -⟩ := hCI
  let f (w : ℂ) := birthSymbol t w * w ^ N / p a (y + 1) w
  let g (u : ℂ) := p a x u * birthSymbol (-(s : ℝ)) u
  have hf : ContinuousOn f C.trace :=
    ((continuous_birthSymbol t).continuousOn.mul (continuousOn_id.pow N)).div
      (differentiable_p a (y + 1)).continuous.continuousOn
      (fun w hw => p_ne_zero_of_ne_rates a (y + 1) (fun k hk he => (hrates k).1 (he ▸ hw)))
  have hg : Differentiable ℂ g := (differentiable_p a x).mul (differentiable_birthSymbol (-(s : ℝ)))
  have hsep := C.nested_integral_separate I h0C h0I hnest hf hg.continuous.continuousOn
    (fun w hw => spectral_inner_base I h0I (spectral_outer_trace_outside hnest hw) hg) N
  have hdouble : C.integral (fun w => I.integral (fun u =>
      (p a x u * birthSymbol t w) / (p a (y + 1) w * birthSymbol s u) *
        (w ^ N / u ^ N) / (w - u))) =
      C.integral (fun w => f w * I.integral (fun u => g u / u ^ N / (w - u))) := by
    apply congrArg C.integral
    funext w
    rw [← I.integral_const_mul]
    apply congrArg I.integral
    funext u
    simp only [f, g, div_eq_mul_inv, mul_inv_rev, birthSymbol_inv_eq]
    ring
  have houter (j : ℕ) (hj : j < N) :
      C.integral (fun w => f w / w ^ (N - j)) =
        C.integral (fun w => birthSymbol t w * w ^ j / p a (y + 1) w) := by
    apply C.integral_congr
    intro w hw
    have hw0 : w ≠ 0 := fun h => h0C.1 (h ▸ hw)
    have hp : p a (y + 1) w ≠ 0 := p_ne_zero_of_ne_rates a (y + 1)
      (fun k hk he => (hrates k).1 (he ▸ hw))
    dsimp [f]
    have hpw : w ^ N = w ^ j * w ^ (N - j) := by rw [← pow_add]; congr 1; omega
    rw [hpw]
    field_simp
  have hfinite : -(a.atSite y : ℂ)⁻¹ * C.integral (fun w => I.integral (fun u =>
      (p a x u * birthSymbol t w) / (p a (y + 1) w * birthSymbol s u) *
        (w ^ N / u ^ N) / (w - u))) =
      ∑ j : Fin N, rowPsi a I s j.val x * rowPhi a C t j.val y := by
    rw [hdouble, hsep, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => rowPsi a I s j x * rowPhi a C t j y) N]
    apply Finset.sum_congr rfl
    intro j hj
    rw [houter j (Finset.mem_range.mp hj), rowPhi_eq_integral]
    change -(a.atSite y : ℂ)⁻¹ * (rowPsi a I s j x * _) = _
    ring
  simp only [rowKernel, continuousSymbol, NNReal.coe_zero, sub_zero]
  rw [show -(if s < t then toeplitz a C (birthSymbol ((t : ℝ) - s)) x y else 0) -
      (a.atSite y : ℂ)⁻¹ * C.integral (fun w => I.integral (fun u =>
        (p a x u * birthSymbol t w) / (p a (y + 1) w * birthSymbol s u) *
          (w ^ N / u ^ N) / (w - u))) =
      -(if s < t then toeplitz a C (birthSymbol ((t : ℝ) - s)) x y else 0) +
        (-(a.atSite y : ℂ)⁻¹ * C.integral (fun w => I.integral (fun u =>
          (p a x u * birthSymbol t w) / (p a (y + 1) w * birthSymbol s u) *
            (w ^ N / u ^ N) / (w - u)))) by ring, hfinite]

end InhomogeneousModels
