module

public import InhomogeneousModels.DiscreteSpectralContours
public import InhomogeneousModels.RowHistory

@[expose] public section

open Set
open scoped BigOperators Polynomial

noncomputable section

namespace InhomogeneousModels

/-- The Taylor coefficients of the reciprocal symbol at the final observation. -/
def discreteInverseCoefficient (steps : ℕ → DiscreteStep) (t j : ℕ) : ℂ :=
  iteratedDeriv j (fun u => (discreteSymbol steps 0 t u)⁻¹) 0 / (j.factorial : ℂ)

@[simp] theorem discreteInverseCoefficient_zero (steps : ℕ → DiscreteStep) (t : ℕ) :
    discreteInverseCoefficient steps t 0 = 1 := by
  simp [discreteInverseCoefficient]

/-- The discrete inner endpoint is the same triangular Taylor change of
basis as in Proposition 7.11, with the reciprocal of the actual symbol. -/
theorem discreteRowPsi_eq_terminalCoefficient {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) (j x : ℕ) :
    discreteRowPsi a I steps t j x = terminalCoefficient a (discreteInverseCoefficient steps t) j x := by
  obtain ⟨α, β, hsymbol, hα, hβ⟩ := exists_discreteSymbol_packedSymbol steps 0 t
  have hc : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hCI ht
  obtain ⟨_, G, _, hG, _, hGfac⟩ := packedSymbol_finite_poles α β 0
  let g : ℂ → ℂ := fun u => (discreteSymbol steps 0 t u)⁻¹
  have hfac : g = fun u => G u * inverseProduct (bernoulliPoles α) u := by
    funext u
    exact (congrArg (fun f : ℂ → ℂ => (f u)⁻¹) hsymbol).trans (hGfac u)
  have hg : AnalyticAt ℂ g 0 := by
    rw [hfac]
    exact (I.taylor_coefficients_mul_inverseProduct hc.2.2.1 _ (bernoulliPoles_outside hc) hG).1
  have hintegral : discreteRowPsi a I steps t j x =
      iteratedDeriv j (fun u => p a x u * g u) 0 / (j.factorial : ℂ) := by
    have he : (fun u => p a x u * g u) =
        fun u => (p a x u * G u) * inverseProduct (bernoulliPoles α) u := by
      rw [hfac]
      funext u
      ring
    have hterm : (fun u => p a x u / discreteSymbol steps 0 t u / u ^ (j + 1)) =
        fun u => (p a x u * g u) / u ^ (j + 1) := by
      funext u
      simp only [g, div_eq_mul_inv]
    have htermFactor : (fun u => (p a x u * g u) / u ^ (j + 1)) =
        (fun u => ((p a x u * G u) * inverseProduct (bernoulliPoles α) u) / u ^ (j + 1)) :=
      funext (fun u => congrArg (fun z : ℂ => z / u ^ (j + 1)) (congrFun he u))
    rw [discreteRowPsi, hterm, htermFactor, he]
    exact (I.taylor_coefficients_mul_inverseProduct hc.2.2.1 _ (bernoulliPoles_outside hc)
      ((differentiable_p a x).mul hG)).2 j
  rw [hintegral, iteratedDeriv_fun_mul (differentiable_p a x).contDiff.contDiffAt hg.contDiffAt]
  simp_rw [iteratedDeriv_p_zero, Finset.sum_div, terminalCoefficient, discreteInverseCoefficient]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hchoose : (j.choose k : ℂ) * (k.factorial : ℂ) * ((j - k).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hjfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hkfac : ((j - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (j - k).factorial_ne_zero
  change _ = iteratedDeriv (j - k) g 0 / ((j - k).factorial : ℂ) * (ratePolynomial a x).coeff k
  field_simp
  linear_combination (ratePolynomial a x).coeff k * iteratedDeriv (j - k) g 0 * hchoose

private theorem discreteSymbol_continuousOn_outer_trace {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) : ContinuousOn (discreteSymbol steps 0 t) C.trace := by
  obtain ⟨α, β, hsymbol, hα, hβ⟩ := exists_discreteSymbol_packedSymbol steps 0 t
  have hc : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β} :=
    hα.symm ▸ hβ.symm ▸ correlationContours_window hCI ht
  obtain ⟨F, _, hF, _, hFfac, _⟩ := packedSymbol_finite_poles α β 0
  rw [hsymbol, show packedSymbol α β 0 = _ from funext hFfac]
  exact hF.continuous.continuousOn.mul
    (inverseProduct_continuousOn C _ (fun z hz => (geometricPoles_outside hc z hz).1))

/-- The discrete determinant chain in Proposition 7.11 is the source
row transition product with its two endpoint bases changed, with Z=1.
The actual array row law is a separate dynamical input. -/
theorem proposition711_discrete_history {a : Rates} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h n m : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (times : Fin (m + 1) → ℕ) (htimes : ∀ r, times r ≤ h) (states : Fin (m + 1) → W n) :
    finiteHistoryWeight (fun s t => rowTransition a C (discreteSymbol steps s t)) (packedRow n) times states =
      (Matrix.of (fun i j : Fin n => discreteRowPhi a C steps (times 0) i.val ((states 0).val j))).det *
        (∏ r : Fin m, rowMinor a C (discreteSymbol steps (times r.castSucc) (times r.succ))
          (states r.castSucc) (states r.succ)) *
        (Matrix.of (fun i j : Fin n => discreteRowPsi a I steps (times (Fin.last m)) i.val
          ((states (Fin.last m)).val j))).det := by
  simp only [discreteRowPsi_eq_terminalCoefficient hCI (htimes (Fin.last m))]
  exact proposition711_history_of_coefficients hCI.1 (discreteSymbol steps)
    (discreteInverseCoefficient_zero steps (times (Fin.last m))) times states
    (discreteSymbol_continuousOn_outer_trace hCI (htimes 0))

end InhomogeneousModels
