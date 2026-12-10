module

public import InhomogeneousModels.DiscreteRowSpectralKernel
public import InhomogeneousModels.DiscreteRows
public import InhomogeneousModels.RowSpectral

@[expose] public section

open Set
open scoped BigOperators Topology

noncomputable section

namespace InhomogeneousModels

theorem discreteSymbol_differentiable_of_prefix {a : Rates} {R : ℝ}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a)
    {h s t : ℕ} (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h) (ht : t ≤ h) :
    DifferentiableOn ℂ (discreteSymbol steps s t) (halfPlane R) := by
  apply DifferentiableOn.fun_finsetProd
  intro k hk
  exact KilledDiscrete.symbol_differentiable (steps k) (hsteps k) (hgeom k (Finset.mem_Ico.mpr
    ⟨Nat.zero_le k, by simpa only [zero_add] using (Finset.mem_Ico.mp hk).2.trans_le ht⟩))

/-- The scalar symbol is nonzero on the inner trace of a Figure 4 pair.
The Bernoulli zeros and geometric poles avoid the trace by separate clauses. -/
theorem discreteSymbol_ne_zero_on_inner_trace {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) {u : ℂ} (hu : u ∈ I.trace) : discreteSymbol steps s t u ≠ 0 := by
  unfold discreteSymbol
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hkh : k < h := (Finset.mem_Ico.mp hk).2.trans_le ht
  cases hstep : steps k with
  | bernoulli α =>
    rw [DiscreteStep.symbol, bernoulliSymbol]
    by_cases ha : α = 0
    · simp [ha]
    · have hc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      intro hzero
      have he : u = (α : ℂ)⁻¹ := by
        apply mul_left_cancel₀ hc
        rw [mul_inv_cancel₀ hc]
        exact (sub_eq_zero.mp hzero).symm
      exact (hCI.2.2.2.2.2 α ⟨k, Nat.zero_le k, hkh, hstep⟩ ha).1 (he ▸ hu)
  | geometric β =>
    rw [DiscreteStep.symbol, geometricSymbol]
    apply inv_ne_zero
    by_cases hb : β = 0
    · simp [hb]
    · have hc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      intro hzero
      have he : u = -(β : ℂ)⁻¹ := by
        apply mul_left_cancel₀ hc
        rw [mul_neg, mul_inv_cancel₀ hc]
        linear_combination hzero
      have hi := hCI.2.2.2.1 (Or.inl hu)
      have ho := hCI.2.2.2.2.1 β ⟨k, Nat.zero_le k, hkh, hstep⟩ hb
      exact zero_ne_one (ho.2.symm.trans (he ▸ hi.2))

/-- Forward propagation of the mixed-time endpoint by Lemma 3.4. -/
theorem discreteRowPhi_forward_hasSum {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {h s t : ℕ}
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h) (hst : s ≤ t) (ht : t ≤ h)
    (i y : ℕ) :
    HasSum (fun x => discreteRowPhi a C steps s i x * toeplitz a C (discreteSymbol steps s t) x y)
      (discreteRowPhi a C steps t i y) := by
  have hf : DifferentiableOn ℂ (fun u : ℂ => u ^ i * discreteSymbol steps 0 s u) (halfPlane R) :=
    (differentiable_id.pow i).differentiableOn.mul
    (discreteSymbol_differentiable_of_prefix hsteps hgeom (hst.trans ht))
  have hg := discreteSymbol_differentiable_of_prefix hsteps (s := s) hgeom ht
  have heq := lemma34 a R C hR hC _ _ hf hg 0 y
  have hprod : (fun z : ℂ => (z ^ i * discreteSymbol steps 0 s z) * discreteSymbol steps s t z) =
      (fun z => z ^ i * discreteSymbol steps 0 t z) := by
    funext z
    rw [mul_assoc, discreteSymbol_mul steps (Nat.zero_le s) hst]
  rw [hprod] at heq
  have hs : Summable (fun x => discreteRowPhi a C steps s i x *
      toeplitz a C (discreteSymbol steps s t) x y) := by
    apply summable_of_ne_finset_zero (s := Finset.range (y + 1))
    intro x hx
    have hyx : y < x := by have := Finset.mem_range.not.mp hx; omega
    rw [toeplitz_eq_zero_of_lt hC hg hyx, mul_zero]
  exact hs.hasSum_iff.mpr heq

private theorem discreteRowPsi_weight_continuous {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hsteps : ∀ i, (steps i).admissible a) (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h)) (ht : t ≤ h) (j : ℕ) :
    ContinuousOn (fun u => (discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1)) I.trace := by
  have hsub : I.trace ⊆ halfPlane R := fun u hu => hC.1 (Or.inr (hCI.2.2.2.1 (Or.inl hu)))
  have hcont := (discreteSymbol_differentiable_of_prefix hsteps (s := 0) hgeom ht).continuousOn.mono hsub
  exact (hcont.inv₀ (fun u hu => discreteSymbol_ne_zero_on_inner_trace (s := 0) hCI ht hu)).div
    (continuousOn_id.pow _) (fun u hu => pow_ne_zero _ (fun he => hCI.2.2.1.1 (he ▸ hu)))

private theorem discreteRowPsi_weight_integral (a : Rates) (I : Contour)
    (steps : ℕ → DiscreteStep) (t j x : ℕ) :
    I.integral (fun u => p a x u * ((discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1))) =
      discreteRowPsi a I steps t j x := by
  unfold discreteRowPsi
  apply congrArg I.integral
  funext u
  ring

/-- The mixed-time pairing on a nested contour pair with uniform Newton
remainder. Both absolute summability and the exact identity are checked. -/
theorem discrete_row_biorthogonal_hasSum_of_ratio {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hsteps : ∀ i, (steps i).admissible a) (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h)) (ht : t ≤ h)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (i j : ℕ) :
    Summable (fun x => ‖discreteRowPhi a C steps t i x * discreteRowPsi a I steps t j x‖) ∧
      HasSum (fun x => discreteRowPhi a C steps t i x * discreteRowPsi a I steps t j x)
        (delta i j : ℂ) := by
  have hf : DifferentiableOn ℂ (fun u : ℂ => u ^ i * discreteSymbol steps 0 t u) (halfPlane R) :=
    (differentiable_id.pow i).differentiableOn.mul
    (discreteSymbol_differentiable_of_prefix hsteps hgeom ht)
  have h := newton_integral_hasSum hC hf (fun _ hu => hCI.2.2.2.1 (Or.inl hu)) hr hr' hdist
    (fun u => (discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1))
    (discreteRowPsi_weight_continuous hC hsteps hgeom hCI ht j)
  simp_rw [discreteRowPsi_weight_integral] at h
  have hres : I.integral (fun u : ℂ => u ^ i / u ^ (j + 1)) = (delta i j : ℂ) := by
    have hpow : Differentiable ℂ (fun u : ℂ => u ^ i) := differentiable_id.pow i
    rw [I.integral_div_pow_eq_iteratedDeriv hCI.2.2.1 hpow, iteratedDeriv_fun_pow_zero]
    by_cases hij : i = j
    · subst j; simp [delta, Nat.factorial_ne_zero]
    · simp [delta, hij, Ne.symm hij]
  have he : I.integral (fun u => (u ^ i * discreteSymbol steps 0 t u) *
      ((discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1))) = (delta i j : ℂ) := by
    rw [← hres]
    apply I.integral_congr
    intro u hu
    have hne : discreteSymbol steps 0 t u ≠ 0 := discreteSymbol_ne_zero_on_inner_trace hCI ht hu
    field_simp
  rw [he] at h
  exact h

/-- Backward mixed-time propagation by the same absolute Newton expansion,
using cancellation of the actual symbol product on the inner trace. -/
theorem discreteRowPsi_backward_hasSum_of_ratio {a : Rates} {R : ℝ} {C I : Contour}
    (hC : RateContour a R C) {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hsteps : ∀ i, (steps i).admissible a) (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I
      (bernoulliParameters steps 0 h) (geometricParameters steps 0 h)) (hst : s ≤ t) (ht : t ≤ h)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (j x : ℕ) :
    Summable (fun y => ‖toeplitz a C (discreteSymbol steps s t) x y * discreteRowPsi a I steps t j y‖) ∧
      HasSum (fun y => toeplitz a C (discreteSymbol steps s t) x y * discreteRowPsi a I steps t j y)
        (discreteRowPsi a I steps s j x) := by
  have hf : DifferentiableOn ℂ (fun u => p a x u * discreteSymbol steps s t u) (halfPlane R) :=
    (differentiable_p a x).differentiableOn.mul
    (discreteSymbol_differentiable_of_prefix hsteps hgeom ht)
  have h := newton_integral_hasSum hC hf (fun _ hu => hCI.2.2.2.1 (Or.inl hu)) hr hr' hdist
    (fun u => (discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1))
    (discreteRowPsi_weight_continuous hC hsteps hgeom hCI ht j)
  simp_rw [toeplitz_mul_p_left, discreteRowPsi_weight_integral] at h
  have he : I.integral (fun u => (p a x u * discreteSymbol steps s t u) *
      ((discreteSymbol steps 0 t u)⁻¹ / u ^ (j + 1))) = discreteRowPsi a I steps s j x := by
    unfold discreteRowPsi
    apply I.integral_congr
    intro u hu
    have ht0 : discreteSymbol steps 0 t u ≠ 0 := discreteSymbol_ne_zero_on_inner_trace hCI ht hu
    have hs0 : discreteSymbol steps 0 s u ≠ 0 := discreteSymbol_ne_zero_on_inner_trace hCI (hst.trans ht) hu
    have hst0 : discreteSymbol steps s t u ≠ 0 := discreteSymbol_ne_zero_on_inner_trace hCI ht hu
    dsimp only
    rw [← discreteSymbol_mul steps (Nat.zero_le s) hst u]
    field_simp
  rw [he] at h
  exact h

end InhomogeneousModels
