module

public import InhomogeneousModels.AztecGeometryRenewal

/-! The explicit global gauge in Lemma12.15. Equal pointwise ratios
produce proportional west/south weights. Products along the spatial
diagonals give a single positive vertex factor on the full finite graph. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecGeometry

def columnGauge (r : ℕ → ℝ) (N : ℕ) : Vertex N → ℝ
  | .inl (i,_) => (∏ k ∈ Finset.range i.val, r k)⁻¹
  | .inr (x,_) => ∏ k ∈ Finset.range (x.val+1), r k

theorem columnGauge_positive (r : ℕ → ℝ) (hr : ∀ x, 0 < r x) (N : ℕ) :
    ∀ v, 0 < columnGauge r N v := by
  intro v
  cases v with
  | inl v => exact inv_pos.mpr (Finset.prod_pos (fun k _ => hr k))
  | inr v => exact Finset.prod_pos (fun k _ => hr k)

theorem columnGauge_separable (r z₁ z₂ : ℕ → ℝ) (hr : ∀ x, 0 < r x) (N : ℕ) :
    vertexGauge (columnGauge r N) (separableWeight z₁ z₂ N) =
      separableWeight (fun x => r x*z₁ x) (fun x => r x*z₂ x) N := by
  funext e
  rcases e with ⟨s,x,j⟩
  have hp : (∏ k ∈ Finset.range x.val, r k) ≠ 0 :=
    (Finset.prod_pos (fun k _ => hr k)).ne'
  have hp' : (∏ k ∈ Finset.range (x.val+1), r k) ≠ 0 :=
    (Finset.prod_pos (fun k _ => hr k)).ne'
  cases s <;> simp [vertexGauge,columnGauge,separableWeight,left,right,hp,hp',
    Finset.prod_range_succ,mul_assoc,(hr x.val).ne']

/-- Lemma12.15 with its exact positivity and ratio hypotheses. -/
theorem separable_gaugeEquivalent_of_ratio
    (z₁ z₂ u₁ u₂ : ℕ → ℝ)
    (hz₁ : ∀ x, 0 < z₁ x) (hz₂ : ∀ x, 0 < z₂ x)
    (hu₁ : ∀ x, 0 < u₁ x) (hu₂ : ∀ x, 0 < u₂ x)
    (hratio : ∀ x, z₁ x/(z₁ x+z₂ x)=u₁ x/(u₁ x+u₂ x)) (N : ℕ) :
    GaugeEquivalent (separableWeight z₁ z₂ N) (separableWeight u₁ u₂ N) := by
  let r (x : ℕ) := u₁ x / z₁ x
  have hr (x : ℕ) : 0 < r x := div_pos (hu₁ x) (hz₁ x)
  refine ⟨columnGauge r N,columnGauge_positive r hr N,?_⟩
  rw [columnGauge_separable r z₁ z₂ hr N]
  have h₁ : (fun x => r x*z₁ x) = u₁ := by
    funext x
    exact div_mul_cancel₀ _ (hz₁ x).ne'
  have h₂ : (fun x => r x*z₂ x) = u₂ := by
    funext x
    have hc := (div_eq_div_iff (add_pos (hz₁ x) (hz₂ x)).ne'
      (add_pos (hu₁ x) (hu₂ x)).ne').mp (hratio x)
    change u₁ x / z₁ x * z₂ x = u₂ x
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (hz₁ x).ne').2
    nlinarith
  rw [h₁,h₂]

theorem normalizedMass_eq_of_ratio
    (z₁ z₂ u₁ u₂ : ℕ → ℝ)
    (hz₁ : ∀ x, 0 < z₁ x) (hz₂ : ∀ x, 0 < z₂ x)
    (hu₁ : ∀ x, 0 < u₁ x) (hu₂ : ∀ x, 0 < u₂ x)
    (hratio : ∀ x, z₁ x/(z₁ x+z₂ x)=u₁ x/(u₁ x+u₂ x))
    {N : ℕ} (d : DimerCover N) :
    normalizedMass (separableWeight z₁ z₂ N) d =
      normalizedMass (separableWeight u₁ u₂ N) d := by
  obtain ⟨g,hg,hEq⟩ := separable_gaugeEquivalent_of_ratio z₁ z₂ u₁ u₂
    hz₁ hz₂ hu₁ hu₂ hratio N
  rw [hEq,normalizedMass_vertexGauge g hg]

end InhomogeneousModels.AztecGeometry
