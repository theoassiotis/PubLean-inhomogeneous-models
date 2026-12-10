module

public import InhomogeneousModels.BridgeScalarParametersAnalytic
public import InhomogeneousModels.ScalarBirth

/-! Scalar admissibility and a common half-plane holomorphy window from
the exact core and parameter bounds in Proposition13.17. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology BigOperators
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ} {a : Rates} {c : ℝ} {α : Fin A → ℝ} {β : Fin B → ℝ}
    {t : Fin T → ℝ} {H : Finset (Fin A)}

theorem spread_le_two_mul (ha : CoreBounds a c) : a.spread ≤ 2*c := by
  dsimp [CoreBounds,Rates.spread] at ha ⊢
  linarith [ha.1,ha.2]

theorem bernoulli_admissible (hc : 0 < c) (hc3 : c < 1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H) (i : Fin A) : BernoulliBound a (α i) := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hal : α i*(1+c)<1 := by
    by_cases hi : i∈H
    · exact (hp.2.2.2.1 i hi).2
    · have hh := hp.2.2.2.2.1 i hi
      have hlt : α i < 1/2 := by
        have ha1 := alpha_lt_one hc hc3 h i
        nlinarith
      have hn := h.1 i
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/3-c) hn]
  refine ⟨h.1 i,?_⟩
  rw [inv_eq_one_div]
  apply (le_div_iff₀ a.upper_pos).2
  have hm := mul_le_mul_of_nonneg_left ha.2 (h.1 i)
  nlinarith

theorem geometric_admissible (hc : 0 < c) (hc3 : c < 1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H) (i : Fin B) : GeometricBound a (β i) := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hb := h.2.1 i
  have hm := mul_le_mul_of_nonneg_left (spread_le_two_mul ha) hb
  have hh := hp.2.2.2.2.2 i
  refine ⟨hb,?_⟩
  nlinarith

theorem exists_halfPlane (hc : 0 < c) (hc3 : c < 1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H) :
    ∃ R : ℝ, a.spread < R ∧ ∀ i, β i*R < 1 := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have he : ∀ᶠ R : ℝ in 𝓝 (2*c), ∀ i : Fin B, β i*R<1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hh := hp.2.2.2.2.2 i
    exact (show ContinuousAt (fun R : ℝ => β i*R) (2*c) by fun_prop).eventually_lt
      (by fun_prop) (by nlinarith)
  obtain ⟨δ,hδ,heδ⟩ := Metric.eventually_nhds_iff.mp he
  let R := 2*c+δ/2
  have hR : 2*c<R := by dsimp [R]; linarith
  refine ⟨R,(spread_le_two_mul ha).trans_lt hR,heδ ?_⟩
  rw [Real.dist_eq]
  dsimp [R]
  rw [show 2*c+δ/2-2*c=δ/2 by ring,abs_of_pos (by linarith : 0<δ/2)]
  linarith

def unshiftedSymbol (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ) (z : ℂ) : ℂ :=
  (∏ i,bernoulliSymbol (α i) z)*(∏ i,geometricSymbol (β i) z)*(∏ i,birthSymbol (t i) z)

theorem unshiftedSymbol_one_sub (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ) (z : ℂ) :
    unshiftedSymbol α β t (1-z) = shiftedSymbol α β t z := by
  have hα (i : Fin A) : bernoulliSymbol (α i) (1-z)=linearFactor (α i) z := by
    unfold bernoulliSymbol linearFactor; ring
  have hβ (i : Fin B) : geometricSymbol (β i) (1-z)=geometricFactor (β i) z := by
    unfold geometricSymbol geometricFactor; congr 1; ring
  have ht (i : Fin T) : birthSymbol (t i) (1-z)=exponentialFactor (t i) z := by
    unfold birthSymbol exponentialFactor; congr 1; ring
  simp only [unshiftedSymbol,shiftedSymbol,hα,hβ,ht]

theorem unshiftedSymbol_holomorphic (hc : 0 < c) (hc3 : c < 1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H) :
    ∃ R : ℝ, a.spread<R ∧ DifferentiableOn ℂ (unshiftedSymbol α β t) (halfPlane R) := by
  obtain ⟨R,hR,hβR⟩ := exists_halfPlane hc hc3 ha h
  refine ⟨R,hR,?_⟩
  unfold unshiftedSymbol
  apply DifferentiableOn.mul
  · apply DifferentiableOn.mul
    · exact differentiableOn_finset_prod _ _ _
        (fun i _ => (differentiable_bernoulliSymbol (α i)).differentiableOn)
    · exact differentiableOn_finset_prod _ _ _
        (fun i _ => differentiableOn_geometricSymbol (h.2.1 i) (hβR i).le)
  · exact differentiableOn_finset_prod _ _ _
      (fun i _ => by unfold birthSymbol; fun_prop)

end InhomogeneousModels.BridgeScalar
