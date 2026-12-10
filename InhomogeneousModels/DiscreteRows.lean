module

public import InhomogeneousModels.RowKilledDiscrete
public import InhomogeneousModels.RowHarmonic
public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.MeromorphicContour
public import InhomogeneousModels.PackedContourDeformation
public import InhomogeneousModels.DiscreteSymbolLists

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

@[simp] theorem discreteSymbol_at_zero (steps : ℕ → DiscreteStep) (s t : ℕ) :
    discreteSymbol steps s t 0 = 1 := by
  unfold discreteSymbol
  apply Finset.prod_eq_one
  intro r _
  cases steps r <;> simp [DiscreteStep.symbol,bernoulliSymbol,geometricSymbol]

/-- The row kernel is the positive h transform of the independently
constructed killed mixed path probability, on a finite observation window. -/
theorem rowTransition_discrete_probability_window {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps r k) (x y : W n) :
    rowTransition a C (discreteSymbol steps r (r + k)) x y =
      ((rowH a n y / rowH a n x *
        (KilledDiscrete.evolution a steps hsteps r k (some x) (some y)).toReal : ℝ) : ℂ) := by
  rw [rowTransition_eq_rowHKernel,rowHKernel,
    KilledDiscrete.proposition45_discrete_probability_window hR hC steps hsteps r k hgeom]
  push_cast
  rfl

/-- Stochasticity for every admissible finite mixed window. Geometric
parameters outside the chosen window impose no analytic restriction. -/
theorem discrete_rowTransition_stochastic_window {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps r k) :
    Stochastic (rowTransition a C (discreteSymbol steps r (r + k)) (N := n)) := by
  intro x
  have hf := KilledDiscrete.discreteSymbol_differentiable_window a steps hsteps r k hgeom
  have hs := rowHKernel_hasSum_one (a.spread_nonneg.trans_lt hR) hC hf
    (discreteSymbol_at_zero steps r (r + k)) x
  refine ⟨?_,?_⟩
  · intro y
    rw [rowTransition_discrete_probability_window hR hC steps hsteps r k hgeom]
    refine ⟨rfl,?_⟩
    exact mul_nonneg (div_nonneg (rowH_pos a y).le (rowH_pos a x).le) ENNReal.toReal_nonneg
  · have hre := Complex.reCLM.hasSum hs
    simpa only [Complex.reCLM_apply,Complex.one_re,← rowTransition_eq_rowHKernel] using hre

/-- The source spread bounds provide an admissible half-plane contour for
any finite mixed window, including zero-spread fields and zero parameters. -/
theorem exists_discrete_stochastic_window (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) (r k : ℕ) :
    ∃ (R : ℝ) (C : Contour), a.spread < R ∧ RateContour a R C ∧
      KilledDiscrete.HolomorphicWindow R steps r k ∧
      ∀ n, Stochastic (rowTransition a C (discreteSymbol steps r (r + k)) (N := n)) := by
  obtain ⟨R,hR,hgeom⟩ := KilledDiscrete.exists_holomorphicWindow a steps r k (fun t _ => hsteps t)
  obtain ⟨C,ρ,hC,_,_,_,_⟩ := exists_newtonContour_at_zero a R (a.spread_nonneg.trans_lt hR)
  exact ⟨R,C,hR,hC,hgeom,fun _ => discrete_rowTransition_stochastic_window hR hC steps hsteps r k hgeom⟩

private theorem rateContour_outside_of_re_le {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {z : ℂ} (hz : z.re ≤ -R) : z ∈ C.outside := by
  have hhalf : z ∉ halfPlane R := not_lt.mpr hz
  have htrace : z ∉ C.trace := fun h => hhalf (hC.1 (Or.inl h))
  refine ⟨htrace,?_⟩
  rcases C.positive z htrace with hzero | hone
  · exact hzero
  · exact (hhalf (hC.1 (Or.inr ⟨htrace,hone⟩))).elim

theorem geometricPole_outside_rateContour {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {β : ℝ} (hβ : 0 < β) (hβR : β * R ≤ 1) :
    -(β : ℂ)⁻¹ ∈ C.outside := by
  apply rateContour_outside_of_re_le hC
  rw [← Complex.ofReal_inv,← Complex.ofReal_neg,Complex.ofReal_re]
  have hle : R ≤ β⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hβ).mpr
    simpa only [mul_comm] using hβR
  exact neg_le_neg hle

/-- A finite mixed symbol transfers between rate-enclosing contours which
exclude all its geometric poles, preserving the actual one-row operator. -/
theorem toeplitz_packedSymbol_contour_eq (a : Rates) (C D : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (h0C : (0 : ℂ) ∈ C.inside) (h0D : (0 : ℂ) ∈ D.inside)
    (α β : List ℝ) (t : ℝ)
    (hpoles : ∀ z ∈ geometricPoles β, z ∈ C.outside ∧ z ∈ D.outside) (x y : ℕ) :
    toeplitz a C (packedSymbol α β t) x y = toeplitz a D (packedSymbol α β t) x y := by
  obtain ⟨F,G,hF,hG,hfactor,_⟩ := packedSymbol_finite_poles α β t
  have heq (z : ℂ) : p a x z / p a (y + 1) z * packedSymbol α β t z =
      ((p a x z * F z) / (p a (y + 1) z * z ^ 0)) * inverseProduct (geometricPoles β) z := by
    rw [hfactor,pow_zero,mul_one]
    ring
  unfold toeplitz
  simp_rw [heq]
  congr 1
  exact Contour.integral_div_rate_pow_mul_inverseProduct_eq C D a hC hD h0C h0D
    (y + 1) 0 _ hpoles (f := fun z => p a x z * F z) ((differentiable_p a x).mul hF)

/-- Stochasticity on every outer contour prescribed by Figure 4 for the
chosen finite horizon. The finite window alone selects its analytic margin. -/
theorem discrete_rowTransition_stochastic (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) (horizon : ℕ) (C I : Contour)
    (hcontours : CorrelationContours a C I
      (bernoulliParameters steps 0 horizon) (geometricParameters steps 0 horizon))
    {s t : ℕ} (hst : s ≤ t) (hth : t ≤ horizon) (n : ℕ) :
    Stochastic (rowTransition a C (discreteSymbol steps s t) (N := n)) := by
  obtain ⟨R,hR,hgeom⟩ := KilledDiscrete.exists_holomorphicWindow a steps s (t-s) (fun r _ => hsteps r)
  obtain ⟨D,ρ,hD,h0D,_,_,_⟩ := exists_newtonContour_at_zero a R (a.spread_nonneg.trans_lt hR)
  obtain ⟨α,β,hsymbol,hα,hβ⟩ := exists_discreteSymbol_packedSymbol steps s t
  have hout (z : ℂ) (hz : z ∈ geometricPoles β) : z ∈ C.outside ∧ z ∈ D.outside := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have hb' : b ∈ β ∧ b ≠ 0 := by
      simpa only [List.mem_filter,decide_eq_true_eq] using hb
    have hparam : b ∈ geometricParameters steps s t := by rw [← hβ]; exact hb'.1
    obtain ⟨r,hsr,hrt,hrstep⟩ := hparam
    have hbound : GeometricBound a b := by simpa only [hrstep,DiscreteStep.admissible] using hsteps r
    refine ⟨hcontours.2.2.2.2.1 b ⟨r,Nat.zero_le _,hrt.trans_le hth,hrstep⟩ hb'.2,?_⟩
    apply geometricPole_outside_rateContour hD (lt_of_le_of_ne hbound.1 (Ne.symm hb'.2))
    exact hgeom r (Finset.mem_Ico.mpr ⟨hsr,by simpa [Nat.add_sub_of_le hst] using hrt⟩) b hrstep
  have hkernel : rowTransition a C (discreteSymbol steps s t) =
      rowTransition a D (discreteSymbol steps s t) (N := n) := by
    funext x y
    unfold rowTransition rowMinor
    congr 1
    congr 1
    ext i j
    rw [hsymbol]
    exact toeplitz_packedSymbol_contour_eq a C D hcontours.1 hD.2 hcontours.2.1 h0D α β 0 hout _ _
  rw [hkernel]
  simpa only [Nat.add_sub_of_le hst] using
    discrete_rowTransition_stochastic_window hR hD steps hsteps s (t-s) hgeom (n := n)

end InhomogeneousModels
