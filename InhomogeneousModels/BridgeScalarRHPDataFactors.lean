module

public import InhomogeneousModels.BridgeScalarProbabilitySourceAnalytic
public import InhomogeneousModels.BridgeRHPTransformSections

/-! Proposition 13.17 for the literal ordered schedule of Definition 2.49.
One common annulus also supplies a half-plane for the continued finite
Riemann–Hilbert solution after the change of variables z ↦ 1-z. -/
@[expose] public section

noncomputable section

open Set Bornology Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Operator

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge BridgeRHP

variable {A B : ℕ} {a : Rates} {c : ℝ} {α : Fin A → ℝ} {β : Fin B → ℝ}
    {H : Finset (Fin A)}

private theorem plusFactor_holomorphic_nonzero {b η : ℝ} (hb : 0 < b) (hb3 : b < 1/3)
    (hη : 0 < η) (h : Bounds b α β (Fin.elim0 : Fin 0 → ℝ) H)
    (hlow : ∀ i ∉ H, α i/(1-α i) < η)
    (hgeom : ∀ i, β i/(1+β i) < η) :
    (∀ z : ℂ, ‖z‖ < η⁻¹ → DifferentiableAt ℂ (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) z) ∧
    (∀ z : ℂ, ‖z‖ < η⁻¹ → plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H z ≠ 0) := by
  let U : Set ℂ := {z | ‖z‖ < η⁻¹}
  have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hden (i : Fin B) (z : ℂ) (hz : z ∈ U) :
      1+(β i : ℂ)-(β i : ℂ)*z ≠ 0 :=
    geometricDenom_ne_zero (β i) η (h.2.1 i) hη (hgeom i) z hz
  have hdg (i : Fin B) : DifferentiableOn ℂ (geometricFactor (β i)) U := by
    unfold geometricFactor
    exact (show DifferentiableOn ℂ (fun z : ℂ => 1+(β i : ℂ)-(β i : ℂ)*z) U by fun_prop).inv
      (hden i)
  have hd : DifferentiableOn ℂ (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) U := by
    unfold plusFactor
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · exact (differentiableOn_const (c := ∏ i ∈ H, (α i : ℂ)) :
          DifferentiableOn ℂ (fun _ : ℂ => ∏ i ∈ H, (α i : ℂ)) U).mul
            (differentiableOn_finset_prod _ _ U
              (fun i _ => (differentiable_linearFactor _).differentiableOn))
      · exact differentiableOn_finset_prod _ _ U (fun i _ => hdg i)
    · simp
  refine ⟨fun z hz => hd.differentiableAt (ho.mem_nhds hz),?_⟩
  intro z hz
  unfold plusFactor
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact Finset.prod_ne_zero_iff.mpr (fun i hi => by
          exact_mod_cast (high_positive hb hb3 h i hi).ne')
      · exact Finset.prod_ne_zero_iff.mpr (fun i hi =>
          lowFactor_ne_zero (α i) η (h.1 i) (alpha_lt_one hb hb3 h i) hη
            (hlow i (by simpa only [Finset.mem_compl] using hi)) z hz)
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hden i z hz))
  · simp

private theorem minusFactor_holomorphic_nonzero {b η : ℝ} (hb : 0 < b) (hb3 : b < 1/3)
    (h : Bounds b α β (Fin.elim0 : Fin 0 → ℝ) H)
    (hhigh : ∀ i ∈ H, (1-α i)/α i < η) :
    (∀ z : ℂ, η < ‖z‖ → DifferentiableAt ℂ (minusFactor α H) z) ∧
    (∀ z : ℂ, η < ‖z‖ → minusFactor α H z ≠ 0) := by
  let U : Set ℂ := {z | η < ‖z‖}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hd : DifferentiableOn ℂ (minusFactor α H) U :=
    differentiableOn_finset_prod _ _ U (fun i _ => (differentiable_highFactor _).differentiableOn)
  refine ⟨fun z hz => hd.differentiableAt (ho.mem_nhds hz),?_⟩
  intro z hz
  exact Finset.prod_ne_zero_iff.mpr (fun i hi =>
    highFactor_ne_zero (α i) η (high_positive hb hb3 h i hi)
      (alpha_lt_one hb hb3 h i) (hhigh i hi) z hz)

/-- The chronological source symbol, its scalar factors, and a common domain
for the rate contour and finite Riemann–Hilbert analytic continuations. -/
theorem source_factorization_data (hc : 0≤c) (hc3 : c<1/3) (ha : CoreBounds a c)
    (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (m : ℕ) (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    ∃ R η : ℝ, a.spread<R ∧ RateContour a R sourceContour ∧
      c<η ∧ η<1-2*c ∧ (∀ z : ℂ, ‖z‖ < η⁻¹ → 1-z ∈ halfPlane R) ∧
      Factorization (fun z => discreteSymbol (sourceSteps α β order) 0 (m+2) (1-z))
        (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) (minusFactor α H) η H.card ∧
      HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
      ∀ N, Positivity a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
        IsProbabilityMeasure
          (law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m) := by
  obtain ⟨b,hcb,hb,hb3,hab,hp⟩ := exists_positive_source_bounds hc hc3 ha h
  obtain ⟨η,hbη,hη,hhigh,hlow,hgeom⟩ := exists_annulus_radius hb hb3 hp
  have hcη := hcb.trans_lt hbη
  have hηp := hb.trans hbη
  have hηc : η<1-2*c := hη.trans_le (by linarith)
  let R := η⁻¹-1
  have hR : a.spread < R := by
    have h₁ : 0<1+2*c := by linarith
    have h₂ := mul_lt_mul_of_pos_right hηc h₁
    have h₃ : η*(1+2*c)<1 := by nlinarith [sq_nonneg c]
    have h₄ : 1+2*c < 1/η := (lt_div_iff₀ hηp).2 (by nlinarith)
    rw [one_div] at h₄
    have : 2*c < R := by dsimp only [R]; linarith
    exact (spread_le_two_mul ha).trans_lt this
  have hβR (i : Fin B) : β i*R < 1 := by
    have h₁ : 0 < 1+β i := by linarith [hp.2.1 i]
    have h₂ : β i < η * (1+β i) := (div_lt_iff₀ h₁).mp (hgeom i)
    have h₃ : β i/η<1+β i := (div_lt_iff₀ hηp).2 (by nlinarith)
    calc
      β i*R = β i/η-β i := by simp only [R,div_eq_mul_inv]; ring
      _ < 1 := by linarith
  have hC := sourceContour_rate (a.spread_nonneg.trans_lt hR) hc3 ha
  have hZ (z : ℂ) (hz : ‖z‖<η⁻¹) : 1-z∈halfPlane R := by
    unfold halfPlane
    simp only [Set.mem_ofPred_eq,Complex.sub_re,Complex.one_re,R]
    linarith [(le_abs_self (z.re)).trans (Complex.abs_re_le_norm z)]
  obtain ⟨hdp,hnp⟩ := plusFactor_holomorphic_nonzero hb hb3 hηp hp hlow hgeom
  obtain ⟨hdm,hnm⟩ := minusFactor_holomorphic_nonzero hb hb3 hp hhigh
  have hFac : Factorization (fun z => discreteSymbol (sourceSteps α β order) 0 (m+2) (1-z))
      (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) (minusFactor α H) η H.card :=
    ⟨source_total_factorization hc hc3 ha h order,hdp,hdm,hnp,hnm,minusFactor_tendsto α H⟩
  have hP := fun N => source_bridge_probability_at hb hb3 hab hp hR hβR hC m N order
  exact ⟨R,η,hR,hC,hcη,hηc,hZ,hFac,(hP 0).1,fun N => ⟨(hP N).2.1,(hP N).2.2.2⟩⟩

end InhomogeneousModels.BridgeScalar
