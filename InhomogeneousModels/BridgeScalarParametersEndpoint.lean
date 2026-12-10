module

public import InhomogeneousModels.BridgeScalarParametersBounds

/-! A separate endpoint equivalence result. This file does not define the
source inverse expression at c=0. It proves that the natural strict finite
half-threshold conditions admit arbitrarily small POSITIVE-c witnesses. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ}

def EndpointBounds (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ)
    (H : Finset (Fin A)) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, 0 ≤ t i) ∧
  (∀ i ∈ H, 1/2 < α i ∧ α i < 1) ∧ (∀ i ∉ H, α i < 1/2)

theorem endpoint_iff_polynomial_zero (α : Fin A → ℝ) (β : Fin B → ℝ)
    (t : Fin T → ℝ) (H : Finset (Fin A)) :
    EndpointBounds α β t H ↔ PolynomialBounds 0 α β t H := by
  have hhigh (a : ℝ) : (1/2 < a ∧ a < 1) ↔ (1 < a*2 ∧ a < 1) := by
    constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]
  have hlow (a : ℝ) : a < 1/2 ↔ a*2 < 1 := by constructor <;> intro h <;> nlinarith
  simp only [EndpointBounds,PolynomialBounds,mul_zero,sub_zero,add_zero,mul_one,
    zero_mul,zero_lt_one,implies_true,forall_const,and_true]
  simp_rw [← hhigh,← hlow]

theorem endpoint_of_bounds {c : ℝ} (hc : 0 < c) (hc3 : c < 1/3)
    {α : Fin A → ℝ} {β : Fin B → ℝ} {t : Fin T → ℝ} {H : Finset (Fin A)}
    (h : Bounds c α β t H) : EndpointBounds α β t H := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩
  · intro i hi
    have hh := hp.2.2.2.1 i hi
    have ha := h.1 i
    constructor <;> nlinarith [mul_nonneg hc.le ha]
  · intro i hi
    have hh := hp.2.2.2.2.1 i hi
    have ha := h.1 i
    have hal := alpha_lt_one hc hc3 h i
    nlinarith

theorem polynomialBounds_eventually {α : Fin A → ℝ} {β : Fin B → ℝ}
    {t : Fin T → ℝ} {H : Finset (Fin A)} (h : PolynomialBounds 0 α β t H) :
    ∀ᶠ c : ℝ in 𝓝 0, PolynomialBounds c α β t H := by
  have ea : ∀ᶠ c : ℝ in 𝓝 0, ∀ i : Fin A,
      if i ∈ H then 1 < α i*(2-2*c) ∧ α i*(1+c) < 1
      else α i*(2-2*c) < 1-2*c := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ H
    · simp only [if_pos hi]
      have hh := h.2.2.2.1 i hi
      have e1 : ∀ᶠ c : ℝ in 𝓝 0, 1 < α i*(2-2*c) :=
        (show ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 by fun_prop).eventually_lt
          (by fun_prop) hh.1
      have e2 : ∀ᶠ c : ℝ in 𝓝 0, α i*(1+c) < 1 :=
        (show ContinuousAt (fun c : ℝ => α i*(1+c)) 0 by fun_prop).eventually_lt
          (by fun_prop) hh.2
      exact e1.and e2
    · simp only [if_neg hi]
      exact (show ContinuousAt (fun c : ℝ => α i*(2-2*c)) 0 by fun_prop).eventually_lt
        (by fun_prop) (h.2.2.2.2.1 i hi)
  have eb : ∀ᶠ c : ℝ in 𝓝 0, ∀ i : Fin B, 2*c*(β i+1) < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (show ContinuousAt (fun c : ℝ => 2*c*(β i+1)) 0 by fun_prop).eventually_lt
      (by fun_prop) (h.2.2.2.2.2 i)
  filter_upwards [ea,eb] with c ha hb
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,hb⟩
  · intro i hi; simpa only [if_pos hi] using ha i
  · intro i hi; simpa only [if_neg hi] using ha i

/-- Pure equivalence, with no endpoint interpretation imposed: the
natural finite strict bounds are exactly the data admitting arbitrarily
small positive-c source witnesses. -/
theorem endpoint_iff_arbitrarily_small_positive (α : Fin A → ℝ) (β : Fin B → ℝ)
    (t : Fin T → ℝ) (H : Finset (Fin A)) :
    EndpointBounds α β t H ↔ ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1/3 ∧ Bounds c α β t H := by
  constructor
  · intro he ε hε
    have hp := polynomialBounds_eventually ((endpoint_iff_polynomial_zero α β t H).mp he)
    obtain ⟨δ,hδ,hpδ⟩ := Metric.eventually_nhds_iff.mp hp
    let c := min (δ/2) (min (ε/2) (1/6 : ℝ))
    have hc : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    have hcδ : c < δ := (min_le_left _ _).trans_lt (by linarith)
    have hcε : c < ε := (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
    have hc3 : c < 1/3 := (min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt (by norm_num))
    refine ⟨c,hc,hcε,hc3,(bounds_iff_polynomial hc hc3 α β t H).mpr ?_⟩
    apply hpδ
    simpa only [Real.dist_eq,sub_zero,abs_of_pos hc] using hcδ
  · intro h
    obtain ⟨c,hc,_,hc3,hb⟩ := h 1 zero_lt_one
    exact endpoint_of_bounds hc hc3 hb

end InhomogeneousModels.BridgeScalar
