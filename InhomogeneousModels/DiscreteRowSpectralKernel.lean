module

public import InhomogeneousModels.DiscreteSymbolLists
public import InhomogeneousModels.PackedContourDeformation

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

/-- The forward endpoint in the discrete version of Proposition 7.11. -/
def discreteRowPhi (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep) (t i x : ℕ) : ℂ :=
  toeplitz a C (fun w => w ^ i * discreteSymbol steps 0 t w) 0 x

/-- The backward endpoint in the discrete version of Proposition 7.11. -/
def discreteRowPsi (a : Rates) (I : Contour) (steps : ℕ → DiscreteStep) (t i x : ℕ) : ℂ :=
  I.integral (fun u => p a x u / discreteSymbol steps 0 t u / u ^ (i + 1))

private theorem bernoulliParameters_sub (steps : ℕ → DiscreteStep) {s t h : ℕ}
    (ht : t ≤ h) : bernoulliParameters steps s t ⊆ bernoulliParameters steps 0 h := by
  rintro r ⟨i, _, hi, he⟩
  exact ⟨i, Nat.zero_le _, hi.trans_le ht, he⟩

private theorem geometricParameters_sub (steps : ℕ → DiscreteStep) {s t h : ℕ}
    (ht : t ≤ h) : geometricParameters steps s t ⊆ geometricParameters steps 0 h := by
  rintro r ⟨i, _, hi, he⟩
  exact ⟨i, Nat.zero_le _, hi.trans_le ht, he⟩

theorem correlationContours_window {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    {s t : ℕ} (ht : t ≤ h) : CorrelationContours a C I
      (bernoulliParameters steps s t) (geometricParameters steps s t) :=
  ⟨hCI.1, hCI.2.1, hCI.2.2.1, hCI.2.2.2.1,
    fun β hβ => hCI.2.2.2.2.1 β (geometricParameters_sub steps ht hβ),
    fun α hα => hCI.2.2.2.2.2 α (bernoulliParameters_sub steps ht hα)⟩

/-- The finite-rank form of (13) for mixed discrete time. The pair of
contours is prescribed by the entire finite observation horizon. -/
theorem rowKernel_discrete_eq_spectral {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) {s t : ℕ} (hs : s ≤ h) (ht : t ≤ h) (x y : ℕ) :
    rowKernel a C I (discreteSymbol steps) n (s, x) (t, y) =
      -(if s < t then toeplitz a C (discreteSymbol steps s t) x y else 0) +
        ∑ j : Fin n, discreteRowPsi a I steps s j.val x * discreteRowPhi a C steps t j.val y := by
  obtain ⟨αs, βs, hsSymbol, hsα, hsβ⟩ := exists_discreteSymbol_packedSymbol steps 0 s
  obtain ⟨αt, βt, htSymbol, htα, htβ⟩ := exists_discreteSymbol_packedSymbol steps 0 t
  have hCI_s : CorrelationContours a C I {r | r ∈ αs} {r | r ∈ βs} :=
    hsα.symm ▸ hsβ.symm ▸ correlationContours_window hCI hs
  have hCI_t : CorrelationContours a C I {r | r ∈ αt} {r | r ∈ βt} :=
    htα.symm ▸ htβ.symm ▸ correlationContours_window hCI ht
  obtain ⟨_, G, _, hG, _, hGfac⟩ := packedSymbol_finite_poles αs βs 0
  obtain ⟨F, _, hF, _, hFfac, _⟩ := packedSymbol_finite_poles αt βt 0
  let A (w : ℂ) := discreteSymbol steps 0 t w * w ^ n / p a (y + 1) w
  let B (u : ℂ) := p a x u / discreteSymbol steps 0 s u
  have hB (u : ℂ) : B u = (p a x u * G u) * inverseProduct (bernoulliPoles αs) u := by
    simp only [B, hsSymbol, div_eq_mul_inv, hGfac, mul_assoc]
  have hA (w : ℂ) : A w = (F w * w ^ n / p a (y + 1) w) *
      inverseProduct (geometricPoles βt) w := by
    simp only [A, htSymbol, hFfac]
    ring
  have hAcont : ContinuousOn A C.trace := by
    rw [show A = _ from funext hA]
    refine (((hF.mul (differentiable_id.pow n)).continuous.continuousOn.div
      (differentiable_p a (y + 1)).continuous.continuousOn ?_).mul
      (inverseProduct_continuousOn C _ (fun z hz => (geometricPoles_outside hCI_t z hz).1)))
    intro w hw
    exact p_ne_zero_of_ne_rates a (y + 1) (fun k _ he => (hCI.1 k).1 (he ▸ hw))
  have hBdiff : Differentiable ℂ (fun u => p a x u * G u) := (differentiable_p a x).mul hG
  have hBcont : ContinuousOn B I.trace := by
    rw [show B = _ from funext hB]
    exact hBdiff.continuous.continuousOn.mul
      (inverseProduct_continuousOn I _ (fun z hz => (bernoulliPoles_outside hCI_s z hz).1))
  have hbase (w : ℂ) (hw : w ∈ C.trace) : I.integral (fun u => B u / (w - u)) = 0 := by
    simp_rw [hB]
    exact I.integral_div_sub_mul_inverseProduct_zero hCI.2.2.1
      (nested_outer_trace_outside hCI.2.2.2.1 hw) _ (bernoulliPoles_outside hCI_s) hBdiff
  have hdouble : C.integral (fun w => I.integral (fun u =>
      (p a x u * discreteSymbol steps 0 t w) /
        (p a (y + 1) w * discreteSymbol steps 0 s u) * (w ^ n / u ^ n) / (w - u))) =
        C.integral (fun w => A w * I.integral (fun u => B u / u ^ n / (w - u))) := by
    apply congrArg C.integral
    funext w
    rw [← I.integral_const_mul]
    apply congrArg I.integral
    funext u
    simp only [A, B, div_eq_mul_inv, mul_inv_rev]
    ring
  have hPhi (j : ℕ) (hjn : j < n) : -(a.atSite y : ℂ)⁻¹ *
      C.integral (fun w => A w / w ^ (n - j)) = discreteRowPhi a C steps t j y := by
    unfold discreteRowPhi toeplitz
    congr 1
    apply C.integral_congr
    intro w hw
    have hw0 : w ≠ 0 := fun h => hCI.2.1.1 (h ▸ hw)
    have hpw : w ^ n = w ^ j * w ^ (n - j) := by rw [← pow_add]; congr 1; omega
    change (discreteSymbol steps 0 t w * w ^ n / p a (y + 1) w) / w ^ (n - j) =
      p a 0 w / p a (y + 1) w * (w ^ j * discreteSymbol steps 0 t w)
    rw [hpw, p_zero]
    have hp : p a (y + 1) w ≠ 0 := p_ne_zero_of_ne_rates a _
      (fun k _ he => (hCI.1 k).1 (he ▸ hw))
    field_simp [hw0, hp]
  unfold rowKernel
  dsimp only
  rw [sub_eq_add_neg]
  congr 1
  rw [hdouble, C.nested_integral_separate I hCI.2.1 hCI.2.2.1 hCI.2.2.2.1 hAcont hBcont hbase,
    Fin.sum_univ_eq_sum_range (fun j => discreteRowPsi a I steps s j x * discreteRowPhi a C steps t j y) n]
  rw [← neg_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hPhi j (Finset.mem_range.mp hj)]
  change _ = I.integral (fun u => B u / u ^ (j + 1)) * _
  ring

end InhomogeneousModels
